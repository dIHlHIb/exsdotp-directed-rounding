#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include "neighbours.hpp"
#include "integer.hpp"
#include "rtl.cpp"

using dot::U;
using dot::Input;
using dot::Result;
constexpr dot::Format src{SEB,SFB}, dst{DEB,DFB};
constexpr U one=U(src.bias())<<SFB, acc=U(dst.bias())<<DFB;
constexpr U sx=src.sign(), dx=dst.sign();
using Brain=std::conditional_t<(SEB<=5 && DEB==5),oracle::Fast,oracle::Wide>;
cxxrtl_design::p_probe sim;
std::string pair, suite;
struct Counts {
    uint64_t n=0, wrong=0, rne=0, rmm=0, local=0, broken=0, value=0;
    uint64_t zero=0, normal=0, trial_nearest=0, status_only=0;
} count;
[[noreturn]] void fail(const char* reason) {
    std::cerr<<reason<<" in "<<pair<<" "<<suite<<"\n"; std::exit(1);
}

struct Trial {Result correct, base, patch;};
Trial check(Input v,U mod,U mode,bool show=false) {
    auto want=direct::evaluate(v,mod,mode);
    Input w=v; if(mod){ w.a^=sx; w.c^=sx; }
    auto ref=oracle::evaluate<Brain>(w,src,dst,dot::Mode(mode));
    sim.p_a.set(v.a); sim.p_b.set(v.b); sim.p_c.set(v.c);
    sim.p_d.set(v.d); sim.p_e.set(v.e); sim.p_mod.set(mod); sim.p_rm.set(mode);
    sim.step();
    Result n{sim.p_n.get<U>(),sim.p_nf.get<U>()}, z{sim.p_z.get<U>(),sim.p_zf.get<U>()};
    Result o{sim.p_orig.get<U>(),sim.p_oflag.get<U>()}, p{sim.p_patch.get<U>(),sim.p_pf.get<U>()};
    bool finite=(v.a%(sx)<src.inf() && v.b%sx<src.inf() && v.c%sx<src.inf() &&
                 v.d%sx<src.inf() && v.e%dx<dst.inf());
    bool error=ref!=want||n!=want||z!=want||(finite&&sim.p_bad.get<U>());
    if(show||error)
        std::printf("%s %x %x %x %x %x mod=%u rm=%u int=%x/%02x ref=%x/%02x narrow=%x/%02x zone=%x/%02x base=%x/%02x rs=%u trial=%x/%02x lost=%x pre=%u:%x:%u dbg=%u\n",
            pair.c_str(),v.a,v.b,v.c,v.d,v.e,mod,mode,want.bits,want.flags,ref.bits,ref.flags,
            n.bits,n.flags,z.bits,z.flags,o.bits,o.flags,sim.p_rs.get<U>(),p.bits,p.flags,
            sim.p_lost.get<U>(),sim.p_psign.get<U>(),sim.p_pre.get<U>(),sim.p_prs.get<U>(),sim.p_bad.get<U>());
    if(error) fail("reference, candidate or invariant mismatch");
    ++count.n;
    count.wrong+=o!=want; count.local+=p!=want;
    count.broken+=o==want&&p!=want; count.value+=o==want&&p.bits!=want.bits;
    count.rne+=mode==0&&o.bits!=want.bits; count.rmm+=mode==4&&o.bits!=want.bits;
    count.status_only+=o.bits==want.bits&&o.flags!=want.flags;
    if(mode==0 && o.bits!=want.bits) {
        U mag=want.bits%dx;
        count.zero+=mag==0 && o.bits%dx==0;
        count.normal+=mag>=(1u<<DFB)&&mag<dst.inf();
    }
    count.trial_nearest+=(mode==0||mode==4)&&p.bits!=want.bits;
    return {want,o,p};
}
void all(Input v) {
    for(U mod:{0u,1u}) for(U rm=0;rm<6;rm++) check(v,mod,rm);
}
void rows(bool regression) {
    std::ifstream file(regression?"tests/regressions.txt":"tests/witnesses.txt");
    std::string name;
    U mod,mode; Input w; Result exact,record;
    unsigned n=0;
    while(file>>name) {
        if(!(file>>std::hex>>w.a>>w.b>>w.c>>w.d>>w.e>>mod>>mode
                >>exact.bits>>exact.flags>>record.bits>>record.flags)) fail("bad record");
        if(name!=pair) continue;
        n++;
        auto t=check(w,mod,mode,!regression);
        if(t.correct!=exact || (regression?t.patch:t.base)!=record) fail("pinned expectation");
        if(regression && (t.base!=exact||t.patch==exact)) fail("regression missing");
        if(!regression && mode==0) {
            auto other=check(w,mod,4);
            if(t.patch!=exact||other.correct!=exact||other.patch!=exact||other.base!=record) fail("nearest witness");
        }
        if(!regression && pair=="e4_h" && w.c==0x85 &&
           (sim.p_pre.get<U>()!=0x567f||sim.p_prs.get<U>()!=3||sim.p_psign.get<U>()||
            sim.p_lost.get<U>()!=(w.e-256)*16||t.patch!=Result{0x5680,1})) fail("tail collision");
    }
    unsigned expected=regression?(pair=="e5_h"?8:pair=="e4_h"?588:pair=="e5_b"?17:pair=="e4_b"?11:0)
                                :(pair=="e5_h"||pair=="b_s"?3:pair=="e4_h"||pair=="e5_b"?4:pair=="e4_b"?2:1);
    if(!file.eof()||n!=expected) fail("missing records");
}
void smoke() {
    rows(false); rows(true);
    // Both products are normal powers of two with opposite signs.
    // Their exact cancellation must leave the accumulator and clear flags.
    constexpr bool fp8=SEB+SFB==7;
    constexpr U x=U(src.bias()-(fp8?6:0))<<SFB;
    constexpr U e0=U(dst.bias()+(fp8?15:65))<<DFB;
    for(U mode:{0u,2u}){
        auto t=check({x,x,x,sx|x,e0},0,mode,true);
        if(t.correct!=Result{e0,0} || t.base!=Result{e0-(mode==2),1} ||
           t.patch!=t.base) fail("normal product cancellation");
    }
    all({one,one,sx|one,one,0}); all({1,1,sx|1,1,dx});
    all({src.inf(),0,src.nan(),0,0}); all({one,one,one,one,dst.inf()+1});
    all({src.inf(),one,sx|src.inf(),one,dst.nan()});
    all({sx,0,sx,0,dx});
    for(U i=0;i<512;i++) all({i%sx,one,i%sx,one,i});
    if(pair=="h_s") {
        for(U k=1;k<=1023;k++) {
            U h=std::bit_width(k)-1;
            U e=dx|((127-23+h)<<23)|((k-(1u<<h))<<(23-h));
            for(U mode=0;mode<6;mode++){
                auto t=check({one,one,one,k,e},0,mode,k==1&&mode==3);
                if(t.base!=Result{0x3f800000-k,0}||t.correct!=t.base) fail("published example");
            }
        }
        check({one,one,one,1,0xb3800000},0,0,true);
    }
    if(pair=="b_s") {
        auto zero=check({1,1,1,0x8001,dx},0,0,true);
        if(zero.correct!=Result{0,0} || zero.base!=Result{dx,3} || zero.patch!=zero.base) fail("cancellation");
        check({0x9a00,0x1a00,0,0,0x800000},0,0,true);
        check({0x9a00,0x1980,0,0,0x800000},0,0,true);
    }
}
#include "streams.hpp"
int main(int argc, char** argv) {
    if(argc<3) fail("arguments");
    pair=argv[1]; suite=argv[2];
    if(suite=="normal"){normal_draw(); return 0;}
    if(suite=="trace"){trace(); return 0;}
    if(suite=="smoke") smoke(); else streams(argc,argv);
    std::cout<<pair<<" "<<suite<<" "<<count.n<<" "<<count.wrong<<" "<<count.rne<<" "<<count.rmm<<" "
             <<count.local<<" "<<count.broken<<" "<<count.value<<" "
             <<count.zero<<" "<<count.normal<<" "<<count.trial_nearest<<" "<<count.status_only<<" PASS\n";
}
