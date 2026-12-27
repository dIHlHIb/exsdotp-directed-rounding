// SPDX-License-Identifier: SHL-0.51
module probe #(parameter int SE=5,SM=2,DE=5,DM=10,SRC=3,DST=2) (
  input logic [SE+SM:0] a,b,c,d, input logic [DE+DM:0] e,
  input logic mod, input logic [2:0] rm,
  output logic [DE+DM:0] n,z,orig,patch,
  output logic [4:0] nf,zf,oflag,pf,
  output logic bad, output logic [1:0] rs, prs,
  output logic [31:0] lost, pre, output logic psign,
  output logic [31:0] highsig,midsig,lowsig,hi,mid,lo,gap1,gap2,shift1,shift2,
                     tail1,tail2,prior,mant,
  output logic [63:0] kept1,kept2,first,padded,second,
  output logic jam1,jam2,cin1,cin2,sub1,sub2,opposed,emax,sticky
);
  exdot_opt #(SE,SM,DE,DM) narrow(a,b,c,d,e,mod,rm,n,nf,bad);
  exact_top #(SE,SM,DE,DM,1,0) zone(a,b,c,d,e,mod,rm,z,zf);
  base_top #(SRC,DST) base(a,b,c,d,e,mod,rm,orig,oflag);
  patched_top #(SRC,DST) trial(a,b,c,d,e,mod,rm,patch,pf);
  assign rs=base.u.round_sticky_bits;
  assign prs=trial.u.round_sticky_bits;
  assign lost=trial.u.addend_sticky_bits;
  assign pre=trial.u.pre_round_abs;
  assign psign=trial.u.pre_round_sign;
  // Read-only baseline observations. Widths cover all six configurations.
  assign highsig=base.u.addend_max;
  assign midsig=base.u.addend_int;
  assign lowsig=base.u.addend_min;
  assign hi=$signed(base.u.exponent_max);
  assign mid=$signed(base.u.exponent_int);
  assign lo=$signed(base.u.exponent_min);
  assign gap1=$signed(base.u.exponent_difference);
  assign gap2=$signed(base.u.exponent_difference_z);
  assign shift1=base.u.addend_shamt_q;
  assign shift2=base.u.addend_shamt_z;
  assign tail1=base.u.addend_sticky_bits;
  assign tail2=base.u.addend_sticky_bits_z;
  assign kept1=base.u.addend_int_after_shift;
  assign kept2=base.u.addend_min_after_shift;
  assign first=base.u.sum;
  assign padded=base.u.mantissa_w_shifted;
  assign second=base.u.sum_z;
  assign jam1=base.u.sticky_before_add;
  assign jam2=base.u.sticky_before_add_z;
  assign cin1=base.u.inject_carry_in;
  assign cin2=base.u.inject_carry_in_z;
  assign sub1=base.u.effective_subtraction_first_q;
  assign sub2=base.u.effective_subtraction_z;
  assign opposed=base.u.addend_int_sign ^ base.u.addend_min_sign;
  assign emax=(base.u.exponent_cmp==0 || base.u.exponent_cmp==4);
  assign prior=base.u.pre_round_abs;
  assign mant=base.u.final_mantissa;
  assign sticky=base.u.sticky_after_norm;
endmodule
