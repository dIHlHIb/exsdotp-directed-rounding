#pragma once
// Second specification. An exact signed integer counts units of 2^-270.
// Even two BF16 products of magnitude <2^256 fit with room for the addend.
namespace direct {
using I = _BitInt(576);
using dot::U;
constexpr int radix=270;
struct Atom {
    bool negative, infinity, quiet, signaling;
    U coefficient;
    int power;
    bool zero() const { return coefficient==0 && !infinity && !quiet && !signaling; }
};
template<int E, int F> Atom read(U v) {
    constexpr U last=(1u<<E)-1, one=1u<<F;
    U exp=(v>>F)&last, m=v&(one-1);
    bool s=v>>(E+F), special=exp==last;
    return {s,special&&!m,special&&m>=one/2,special&&m&&m<one/2,
            special ? 0 : m+(exp?one:0),int(exp?exp:1)-(1<<(E-1))+1-F};
}
inline int highest(I x) {
    for(int shift=512;shift>=0;shift-=64) {
        uint64_t limb=uint64_t(x>>shift);
        if(limb) return shift+63-std::countl_zero(limb);
    }
    std::abort();
}
inline dot::Result evaluate(dot::Input w, U flip, U mode) {
    auto a=read<SEB,SFB>(w.a), b=read<SEB,SFB>(w.b);
    auto c=read<SEB,SFB>(w.c), d=read<SEB,SFB>(w.d), e=read<DEB,DFB>(w.e);
    constexpr int bias=(1<<(DEB-1))-1, low=1-bias;
    constexpr U sign=1u<<(DEB+DFB), unit=1u<<DFB, inf=sign-unit, nan=inf+unit/2;
    bool invalid=(a.infinity&&b.zero())||(b.infinity&&a.zero())||
                 (c.infinity&&d.zero())||(d.infinity&&c.zero());
    bool q=false;
    for(auto x:{a,b,c,d,e}) { invalid|=x.signaling; q|=x.quiet; }
    if(invalid||q) return {nan,invalid?16u:0u};
    const bool i=a.negative^b.negative^flip, j=c.negative^d.negative^flip, k=e.negative;
    int mask=((a.infinity||b.infinity)<<i)|((c.infinity||d.infinity)<<j)|(e.infinity<<k);
    if(mask==3) return {nan,16};
    if(mask) return {inf+(mask==2?sign:0),0};
    I x=I(a.coefficient*b.coefficient)<<(radix+a.power+b.power);
    I y=I(c.coefficient*d.coefficient)<<(radix+c.power+d.power);
    I z=I(e.coefficient)<<(radix+e.power);
    I total=(i?-x:x)+(j?-y:y)+(k?-z:z);
    if(!total) return {(i==j&&j==k?i:mode==2)?sign:0u,0};
    bool neg=total<0;
    I mag=neg?-total:total;
    U s=neg?sign:0;
    int top=highest(mag)-radix;
    // Round once on each grid from the original integer, never double round.
    auto at=[&](int binade) {
        int shift=radix+binade-DFB;
        U trunc=U(mag>>shift);
        I rest=mag-(I(trunc)<<shift), half=I(1)<<(shift-1);
        bool inc=false;
        if(rest) switch(mode) {
            case 0: inc=rest>half || (rest==half && (trunc&1)); break;
            case 1: break;
            case 2: inc=neg; break;
            case 3: inc=!neg; break;
            case 4: inc=rest>=half; break;
            case 5: inc=!(trunc&1); break;
            default: std::abort();
        }
        return dot::Result{trunc+inc,U(rest!=0)};
    };
    auto unbounded=at(top);
    int final_top=top+(unbounded.bits==2*unit);
    if(final_top>bias) {
        bool infinite=mode==0 || mode==4 || (mode==2&&neg) || (mode==3&&!neg);
        return {s+(infinite?inf:inf-1),5};
    }
    auto stored=top<low ? at(low) : unbounded;
    U payload=stored.bits+(U(std::max(top,low)-low)<<DFB);
    return {s+payload,stored.flags*(final_top<low?3u:1u)};
}
}
