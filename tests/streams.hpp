#include <utility>
std::array<U,12> representatives(dot::Format f) {
    std::array<U,12> x={0,1,U(f.bias())<<f.fb,f.inf(),f.inf()+1,f.nan()};
    for(int i=0;i<6;i++) x[i+6]=x[i]|f.sign();
    return x;
}
constexpr uint64_t seed=0x2d673ac5b10e4981ULL;
std::mt19937_64 g(seed+(SEB<<24)+(SFB<<16)+(DEB<<8)+DFB);
U draw(U mask){ return U(g())&mask; }
U power(dot::Format f, int p) {
    if(p>f.bias()) return f.inf()-1;
    if(p>=f.emin()) return U(p+f.bias())<<f.fb;
    if(p>=f.emin()-f.fb) return 1u<<(p-f.emin()+f.fb);
    return 0;
}
void hard(){
    U sub=(1u<<SFB)-1;
    for(unsigned i=0;i<200000;i++){
        // Small factor and a large partner, half a destination ulp, signed perturbation.
        U a=1u<<(g()%SFB), b=U(g()%(src.inf()-sub-1))+sub+1;
        int top=src.emin()-SFB+std::countr_zero(a)+int(b>>SFB)-src.bias();
        int guard=std::max(dst.emin(),top)-DFB-1;
        int move=int(g()%5)-2;
        int small=guard-int(g()%(DFB+6))-1;
        int hi=std::clamp(small/2,src.emin(),src.bias());
        U c=power(src,hi), d=power(src,small-hi), e=power(dst,guard);
        if(i%4==1) { // close leading pair and a tiny accumulator
            c=a; d=b+(b>sub+1?-1:1); e=power(dst,small);
        } else if(i%4==2) { // lower pair straddles a cancellation
            c=1+(U(g())%sub); d=power(src,hi);
            e=power(dst,src.emin()-SFB+hi+std::bit_width(c)-1);
            e=U(std::clamp(int64_t(e)+move,int64_t(0),int64_t(dst.inf()-1)));
        } else if(i%4==3) { // very small products and a subnormal or boundary addend
            a=1+(U(g())%sub); b=1+draw(sub); c=1+draw(sub); d=1+draw(sub);
            e=draw((2u<<DFB)-1);
        }
        a|=draw(sx); c|=draw(sx); e|=draw(dx);
        if(g()&1){ std::swap(a,c); std::swap(b,d); }
        all({a,b,c,d,e});
    }
    if(pair=="e4_h") for(U k=1;k<=7;k++) for(U e=0;e<1024;e++) all({0xd0,0xd5,0x80+k,1,e});
}
void sweep(){
    if constexpr(SEB+SFB==7) {
        for(U a=0;a<256;a++) for(U b=0;b<256;b++){
            all({a,b,one,1,dx|1});
            all({one,1,a,b,1});
            all({a,b,a^sx,b,0});
        }
        for(U e=0;e<65536;e++){
            all({1,src.inf()-1,one,sx|1,e});
            all({one,one,one,one|sx,e});
        }
    } else {
        for(U x=0;x<65536;x++) {
            all({x,one,1,sx|one,1});
            all({1,sx|one,one,x,dx|1});
        }
    }
}
// Locality around the four normal witnesses. Vary a complete 16-bit field.
void near() {
    bool shown=false;
    for(U i=0;i<65536;i++) {
        Input v;
        if(pair=="e5_h") v={0xf5,1,i>>8,i&255,0x07ff};
        else if(pair=="e5_b") v={0x81,0xd8,i>>8,i&255,0xb67a};
        else if(pair=="e4_b") v={0x81,0x70,i>>8,i&255,0x3abf};
        else if(pair=="b_s") v={i,0x23e2,0x8002,0x52b1,0x84800004};
        else fail("no pinned midpoint");
        for(U mod=0;mod<2;mod++) for(U mode=0;mode<6;mode++){
            auto t=check(v,mod,mode);
            if(!shown && mode==0 && t.correct.bits!=t.base.bits &&
               t.correct.bits%dx>=(1u<<DFB) && t.correct.bits%dx<dst.inf()){
                std::printf("first normal %s %x %x %x %x %x mod=%u want=%x/%x base=%x/%x\n",
                    pair.c_str(),v.a,v.b,v.c,v.d,v.e,mod,t.correct.bits,t.correct.flags,t.base.bits,t.base.flags);
                shown=true;
            }
        }
    }
    if(!shown) fail("missing normal counterexample");
}
void streams(int argc,char** argv) {
    if(suite=="classes") {
        auto s=representatives(src), t=representatives(dst);
        for(U a:s)for(U b:s)for(U c:s)for(U d:s)for(U e:t)all({a,b,c,d,e});
    } else if(suite=="random") {
        for(int i=0;i<500000;i++)
            all({draw(2*sx-1),draw(2*sx-1),draw(2*sx-1),draw(2*sx-1),draw(dx|(dx-1))});
    } else if(suite=="hard") hard();
    else if(suite=="sweep") sweep();
    else if(suite=="near") near();
    else if(suite=="vec" && argc==10) {
        auto arg=[&](int i){return U(std::stoul(argv[i],nullptr,16));};
        Input v{arg(3),arg(4),arg(5),arg(6),arg(7)};
        if((v.a|v.b|v.c|v.d)>=2*sx || v.e>(dx|(dx-1))||arg(8)>1||arg(9)>5) fail("out of bounds");
        check(v,arg(8),arg(9),true);
    } else fail("unknown suite");
}

// Keep this draw separate from the older unrestricted raw-word population.
constexpr uint64_t normal_seed=0x83e19c740b62fad5ULL;
// Exact direction of the two products together, relative to the sign of e.
int direction(Input v) {
    auto product=[](U a,U b) {
        auto x=direct::read<SEB,SFB>(a), y=direct::read<SEB,SFB>(b);
        direct::I n=direct::I(x.coefficient*y.coefficient)<<(direct::radix+x.power+y.power);
        return x.negative==y.negative?n:-n;
    };
    auto r=product(v.a,v.b)+product(v.c,v.d);
    return !r?6:((r<0)==bool(v.e&dx)?5:7);
}
void normal_draw() {
    std::mt19937_64 rng(normal_seed+(SEB<<24)+(SFB<<16)+(DEB<<8)+DFB);
    auto sample=[&](dot::Format f) {
        U x;
        do { x=U(rng()) & (f.sign()|(f.sign()-1)); }
        while(x%f.sign()<(1u<<f.fb) || x%f.sign()>=f.inf());
        return x;
    };
    // One row per path and mode. The first two buckets isolate controls.
    constexpr const char* names[]={"no_loss","same_sign","partial","middle_lost","both_lost",
                                   "e_grow","e_cancel","e_shrink"};
    constexpr const char* modes[]={"RNE","RTZ","RDN","RUP","RMM","ROD"};
    struct Bin { U n=0,words=0,flags=0,eleads=0,sub=0,local=0; };
    Bin rows[8][6]={}, totals[6]={};
    for(U i=0;i<1000000;i++){
        Input v{sample(src),sample(src),sample(src),sample(src),sample(dst)};
        for(U m=0;m<6;m++){
            auto t=check(v,0,m);
            int path=!sim.p_jam1.get<U>()?0:!sim.p_opposed.get<U>()?1:
                      sim.p_kept1.get<uint64_t>()?2:sim.p_kept2.get<uint64_t>()?3:4;
            auto record=[&](Bin* b) {
                ++b->n;
                if(t.base.bits!=t.correct.bits){
                    ++b->words;
                    b->eleads+=sim.p_emax.get<U>();
                    b->sub+=sim.p_sub1.get<U>();
                } else b->flags+=t.base.flags!=t.correct.flags;
                b->local+=t.patch.bits!=t.correct.bits;
            };
            record(&rows[path][m]);
            record(&totals[m]);
            if(path==4 && sim.p_emax.get<U>()){
                int group=direction(v);
                record(&rows[group][m]);
                if(m==1 && (t.base.bits!=t.correct.bits)!=(group!=7))
                    fail("RTZ sign test on two discarded products");
            }
        }
    }
    if(count.n!=6000000) fail("incomplete normal draw");
    for(int p=-1;p<8;p++) for(int m=0;m<6;m++){
        auto b=p<0?totals[m]:rows[p][m];
        std::printf("%s\t%s\t%s\t%u\t%u\t%u\t%u\t%u\t%u\tPASS\n",pair.c_str(),
            p<0?"all":names[p],modes[m],b.n,b.words,b.flags,b.eleads,b.sub,b.local);
    }
}

void trace(){
    if(pair!="e5_b") fail("trace pair");
    Input v{0xf0,0x5f,0x68,0x7a,0x613f};
    auto t=check(v,0,1,true);
    if(t.correct!=Result{0x613f,1}||t.base!=Result{0x613e,1}) fail("directed replay");
    std::printf("biased max/middle/min = %u %u %u, significands = %x %x %x (hex)\n",
        sim.p_hi.get<U>(),sim.p_mid.get<U>(),sim.p_lo.get<U>(),sim.p_highsig.get<U>(),
        sim.p_midsig.get<U>(),sim.p_lowsig.get<U>());
    std::printf("first gap=%u shift=%u keep=%llx tail=%x sticky=%u sub=%u cin=%u sum=%llx\n",
        sim.p_gap1.get<U>(),sim.p_shift1.get<U>(),sim.p_kept1.get<unsigned long long>(),
        sim.p_tail1.get<U>(),sim.p_jam1.get<U>(),sim.p_sub1.get<U>(),sim.p_cin1.get<U>(),
        sim.p_first.get<unsigned long long>());
    std::printf("second gap=%u shift=%u keep=%llx tail=%x sticky=%u sub=%u cin=%u padded=%llx sum=%llx\n",
        sim.p_gap2.get<U>(),sim.p_shift2.get<U>(),sim.p_kept2.get<unsigned long long>(),
        sim.p_tail2.get<U>(),sim.p_jam2.get<U>(),sim.p_sub2.get<U>(),sim.p_cin2.get<U>(),
        sim.p_padded.get<unsigned long long>(),sim.p_second.get<unsigned long long>());
    std::printf("final mantissa incl guard=%x magnitude=%x guard=%u sticky=%u\n",
        sim.p_mant.get<U>(),sim.p_prior.get<U>(),sim.p_rs.get<U>()>>1,sim.p_sticky.get<U>());
    if(sim.p_hi.get<U>()!=194 || sim.p_mid.get<U>()!=154 || sim.p_lo.get<U>()!=149 ||
       sim.p_shift1.get<U>()!=19 || sim.p_shift2.get<U>()!=23 || sim.p_tail1.get<U>()!=0x60 ||
       sim.p_tail2.get<U>()!=0x70 || sim.p_kept1.get<uint64_t>() || sim.p_kept2.get<uint64_t>() ||
       sim.p_cin2.get<U>() || sim.p_first.get<uint64_t>()!=0x5f800 ||
       sim.p_padded.get<uint64_t>()!=0x2fc000 || sim.p_second.get<uint64_t>()!=0x2fbfff ||
       sim.p_prior.get<U>()!=0x613e || sim.p_rs.get<U>()!=3) fail("alignment trace");
    for(U mode:{0u,2u,3u,4u,5u}) check(v,0,mode,true);
    for(Input control:{Input{0x70,0x5f,0x68,0x7a,0x613f},Input{0xf0,0x5f,0x68,0x7a,0x513f}}){
        auto u=check(control,0,1,true);
        if(u.base!=u.correct || u.base!=Result{control.e,1}) fail("RTZ control");
    }
}
