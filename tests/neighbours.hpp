#pragma once
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>

namespace dot {
using U = std::uint32_t;
struct Format {
    int eb, fb;
    constexpr int p() const { return fb + 1; }
    constexpr int bias() const { return (1 << (eb - 1)) - 1; }
    constexpr int emin() const { return 1 - bias(); }
    constexpr U sign() const { return U{1} << (eb + fb); }
    constexpr U inf() const { return ((U{1} << eb) - 1) << fb; }
    constexpr U nan() const { return inf() | (U{1} << (fb - 1)); }
};
constexpr Format e5{5,2}, e4{4,3}, half{5,10}, bf{8,7}, single{8,23};
enum Mode { RNE, RTZ, RDN, RUP, RMM, ROD };
struct Result { U bits, flags; bool operator==(const Result&) const = default; };
struct Input { U a,b,c,d,e; };
}

// Independent oracle. Work in units of a fixed power of two. Search the ordered
// destination encodings and compare distances to neighbours, including the
// virtual finite successor of max-finite. No host floating point or DUT helpers.
namespace oracle {
using dot::U; using dot::Format; using dot::Mode; using dot::Result; using dot::Input;
using Wide = unsigned _BitInt(576);
using Fast = unsigned __int128;
struct Fields { bool sign; U mant; int scale; bool inf, nan, snan; };
inline Fields fields(U raw, Format f) {
    const U hidden = U{1} << f.fb;
    U fraction = raw % hidden;
    U exponent = (raw / hidden) % (1u << f.eb);
    bool neg = (raw / hidden) >= (1u << f.eb);
    bool special = exponent+1 == (1u << f.eb);
    return {neg, exponent ? hidden+fraction : fraction,
            (exponent ? int(exponent) : 1)-f.bias()-f.fb,
            special && !fraction, special && fraction,
            special && fraction && fraction < hidden/2};
}
template<class Int> Int value(U mag, Format f, int base) {
    // Evaluating the infinity encoding here gives 2^(emax+1), the
    // unbounded-exponent neighbour. Used exclusively for finite rounding.
    auto x = fields(mag,f);
    assert(x.scale>=base);
    return Int(x.mant) << (x.scale-base);
}
template<class Int> Result round(Int x, int base, bool neg, Format f, Mode rm) {
    assert(x);
    bool up = rm == (neg ? dot::RDN : dot::RUP);
    bool near = rm==dot::RNE || rm==dot::RMM;
    U sign = neg ? f.sign() : 0;
    U last = f.inf()-1;
    Int maximum = value<Int>(last,f,base), next = value<Int>(last+1,f,base);
    if (x > maximum) {
        bool overflow = up || x >= next || (near && x-maximum >= (next-maximum)/2);
        return {sign | (last+U(overflow && (near || up))),overflow ? 5u : 1u};
    }
    U lo=0, hi=last;
    while (lo < hi) {
        U mid = lo+(hi-lo+1)/2;
        if (value<Int>(mid,f,base) <= x) lo=mid;
        else hi=mid-1;
    }
    Int a=value<Int>(lo,f,base);
    if (x==a) return {sign | lo,0};
    Int b=value<Int>(lo+1,f,base);
    bool inc = (rm==dot::ROD && !(lo&1)) || up || (near && (x-a > b-x ||
                              (x-a==b-x && (rm==dot::RMM || (lo&1)))));
    Int normal = value<Int>(1u << f.fb,f,base);
    Int quantum = value<Int>(1,f,base);
    // Predecessor of min-normal in unbounded precision-p grid is N-q/2.
    bool tiny = up ? x <= normal-quantum/2 :
                near ? x < normal-quantum/4 : x < normal;
    return {sign | (lo+U(inc)),tiny ? 3u : 1u};
}
template<class Int> Result evaluate(Input v, Format f, Format dst, Mode rm) {
    auto a=fields(v.a,f), b=fields(v.b,f), c=fields(v.c,f), d=fields(v.d,f), e=fields(v.e,dst);
    bool ps=a.sign!=b.sign, qs=c.sign!=d.sign;
    if ((a.inf && !b.mant) || (b.inf && !a.mant) ||
        (c.inf && !d.mant) || (d.inf && !c.mant) ||
        a.snan || b.snan || c.snan || d.snan || e.snan) return {dst.nan(),16};
    if (a.nan || b.nan || c.nan || d.nan || e.nan) return {dst.nan(),0};
    bool pi=a.inf || b.inf, qi=c.inf || d.inf;
    if ((pi && qi && ps!=qs) || (pi && e.inf && ps!=e.sign) ||
        (qi && e.inf && qs!=e.sign)) return {dst.nan(),16};
    if (pi || qi || e.inf) return {dst.inf() | ((pi ? ps : qi ? qs : e.sign) ? dst.sign() : 0u),0};
    int base = std::min(2*(f.emin()-f.fb),dst.emin()-dst.fb-2);
    Int p=Int(a.mant*b.mant) << (a.scale+b.scale-base);
    Int q=Int(c.mant*d.mant) << (c.scale+d.scale-base);
    Int z=Int(e.mant) << (e.scale-base);
    Int pos=(ps ? 0 : p)+(qs ? 0 : q)+(e.sign ? 0 : z);
    Int neg=(ps ? p : 0)+(qs ? q : 0)+(e.sign ? z : 0);
    if (pos==neg) {
        bool minus=(p==0 && q==0 && z==0 && ps==qs && qs==e.sign) ? ps : rm==dot::RDN;
        return {minus ? dst.sign() : 0u,0};
    }
    return round<Int>(pos>neg ? pos-neg : neg-pos,base,neg>pos,dst,rm);
}
} // namespace oracle
