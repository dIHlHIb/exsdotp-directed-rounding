// Supplemental reduced instance, including every special encoding.
#include <cstdio>
#include <cstdlib>
#include "neighbours.hpp"
#include "integer.hpp"
#include "rtl.cpp"
using dot::U;
int main(int argc,char** argv){
    if(argc!=2) return 2;
    U first=std::atoi(argv[1]);
    if(first>=16||first%4) return 2;
    cxxrtl_design::p_exdot__opt__top dut;
    constexpr dot::Format src{2,1},dst{2,3};
    U tested=0;
    for(U a=first;a<first+4;a++) for(U b=0;b<16;b++)
    for(U c=0;c<16;c++) for(U d=0;d<16;d++) for(U e=0;e<64;e++)
    for(U mod=0;mod<2;mod++) for(U mode=0;mode<6;mode++) {
        dut.p_a.set(a);dut.p_b.set(b);dut.p_c.set(c);dut.p_d.set(d);dut.p_e.set(e);
        dut.p_op__mod.set(mod);dut.p_rm.set(mode);dut.step();
        dot::Result y{dut.p_r.get<U>(),dut.p_f.get<U>()};
        auto x=direct::evaluate({a,b,c,d,e},mod,mode);
        auto z=oracle::evaluate<oracle::Fast>({a^(mod<<3),b,c^(mod<<3),d,e},src,dst,dot::Mode(mode));
        if(x!=z||x!=y){
            std::printf("a..e %u %u %u %u %u mod %u mode %u int %x/%x ref %x/%x RTL %x/%x\n",
                a,b,c,d,e,mod,mode,x.bits,x.flags,z.bits,z.flags,y.bits,y.flags);
            return 1;
        }
        tested++;
    }
    std::printf("tiny a=%u..%u %u PASS\n",first,first+3,tested);
}
