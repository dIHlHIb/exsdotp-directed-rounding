// SPDX-License-Identifier: SHL-0.51
// The study supports ZONES=1, FRONT=0 only. Other branches are experiments. FRONT=2 is unsafe.
module exact_top #(parameter int SE=5, SM=2, DE=5, DM=10, ZONES=1, FRONT=0) (
  input logic [SE+SM:0] a,b,c,d, input logic [DE+DM:0] e,
  input logic op_mod, input logic [2:0] rm, output logic [DE+DM:0] r, output logic [4:0] f
);
  localparam int SB=(1<<(SE-1))-1, DB=(1<<(DE-1))-1, P=DM+1, SP=SM+1;
  localparam int COMMON=(2*SP>P+1)?2*SP:P+1;
  localparam int RAW_W=P+((2*(1-SB)+1<=2-DB) ? SP : 2*SP-1);
  localparam int W=(FRONT>=2)?RAW_W:COMMON, EW=((SE+1>DE)?SE+1:DE)+3;
  typedef logic signed [EW-1:0] exp_t;
  wire [SE+SM:0] factors[4]='{a,b,c,d};
  wire [SP-1:0] coeff[4];
  wire [3:0] inf, zero, nanop, snan;
  wire signed [EW-1:0] unit_s[4];
  for (genvar i=0;i<4;i++) begin
    wire [SE-1:0] ef=factors[i][SM+:SE];
    wire [SM-1:0] fr=factors[i][SM-1:0];
    assign coeff[i]={|ef,fr};
    assign unit_s[i]=exp_t'((|ef)?ef:SE'(1))-exp_t'(SB+SM);
    assign inf[i]=(&ef) && !(|fr);
    assign zero[i]=!(|coeff[i]);
    assign nanop[i]=(&ef) && (|fr);
    assign snan[i]=nanop[i] && !fr[SM-1];
  end
  wire [DE-1:0] ef=e[DM+:DE];
  wire [DM-1:0] fr=e[DM-1:0];
  wire enan=(&ef) && (|fr);
  wire [2:0] isinf={(&ef) && !(|fr),inf[3] || inf[2],inf[1] || inf[0]};
  wire invalid=(|snan) || (enan && !fr[DM-1]) || (inf[0] && zero[1]) || (zero[0] && inf[1])
               || (inf[2] && zero[3]) || (zero[2] && inf[3]);
  wire anynan=(|nanop) || enan;
  wire [2:0] neg={e[DE+DM],c[SE+SM]^d[SE+SM]^op_mod,a[SE+SM]^b[SE+SM]^op_mod};
  wire [W-1:0] n[3];
  wire signed [EW-1:0] u[3];
  assign n[0]=coeff[0]*coeff[1]; assign n[1]=coeff[2]*coeff[3]; assign n[2]={|ef,fr};
  assign u[0]=unit_s[0]+unit_s[1]; assign u[1]=unit_s[2]+unit_s[3];
  assign u[2]=exp_t'((|ef)?ef:DE'(1))-exp_t'(DB+DM);

  localparam int BPROD=2*(1-SB-SM), BACC=1-DB-DM, BASE=(BPROD<BACC)?BPROD:BACC;
  localparam int HIGH=(2*SB+1>DB)?2*SB+1:DB;
  // Three normalized zones with two, one and zero carry-protection columns.
  localparam int EXTRA=(FRONT==1 || FRONT==3)?1:0;
  localparam int D1=W+3+EXTRA, D2=D1+W+2+EXTRA, D3=D2+W+1;
  localparam int MW=ZONES?D3:HIGH+3-BASE;
  localparam int CW=$clog2(MW);
  wire signed [MW:0] terms[3];
  wire [CW-1:0] lz;
  exp_t msb;

  if (ZONES==0) begin : full
    for (genvar i=0;i<3;i++) begin
      localparam int SIZE=(i==2)?P:2*SP;
      wire signed [SIZE:0] positive=$signed({1'b0,n[i][SIZE-1:0]});
      wire signed [SIZE:0] signed_n=neg[i] ? -positive : positive;
      // Only the physical span of this particular input requires a shifter.
      localparam int BASEI=(i==2)?BACC:BPROD;
      localparam int TOPI=(i==2)?DB:2*SB+1;
      localparam int WIDTH=TOPI-BASEI+2;
      wire signed [WIDTH-1:0] shifted=WIDTH'(signed_n) <<< $unsigned(u[i]-exp_t'(BASEI));
      assign terms[i]=(MW+1)'(shifted) <<< (BASEI-BASE);
    end
    assign msb=exp_t'(BASE+MW-1)-exp_t'(lz);
  end else begin : zones
    // Normalize before exponent sorting so even a minimum subnormal occupies
    // the high end of its own zone. Zero is sorted below all physical exponents.
    typedef struct packed { exp_t e; logic [W-1:0] m; logic s; } item_t;
    item_t t[3],first,mid,last;
    if (FRONT==0) begin : normalized_terms
      for (genvar i=0;i<3;i++) begin
        wire [$clog2(W)-1:0] leading;
        lead_count #(W) norm(n[i],leading);
        assign t[i].e=(|n[i]) ? u[i]+exp_t'(W-1)-exp_t'(leading) : exp_t'(BASE-1);
        assign t[i].m=n[i]<<leading;
        assign t[i].s=neg[i];
      end
    end else if (FRONT==1) begin : parallel_exponents
      // Factor normalization lets exponent sorting start before multiplication.
      // A nonzero product has at most one leading zero in its nominal slot.
      wire [SP-1:0] factor_m[4];
      wire signed [EW-1:0] factor_e[4];
      for (genvar i=0;i<4;i++) begin
        wire [$clog2(SP)-1:0] leading;
        lead_count #(SP) norm(coeff[i],leading);
        assign factor_m[i]=coeff[i]<<leading;
        assign factor_e[i]=unit_s[i]+exp_t'(SM)-exp_t'(leading);
      end
      for (genvar i=0;i<2;i++) begin
        wire [2*SP-1:0] prod=factor_m[2*i]*factor_m[2*i+1];
        assign t[i].m=W'(prod)<<(W-2*SP);
        assign t[i].e=(zero[2*i] || zero[2*i+1]) ? exp_t'(BASE-1) :
                      factor_e[2*i]+factor_e[2*i+1]+exp_t'(1);
        assign t[i].s=neg[i];
      end
      wire [$clog2(P)-1:0] leading_e;
      lead_count #(P) norm_e(n[2][P-1:0],leading_e);
      wire [P-1:0] aligned_e=n[2][P-1:0]<<leading_e;
      assign t[2].m=W'(aligned_e)<<(W-P-1);
      assign t[2].e=(|n[2]) ? u[2]+exp_t'(P)-exp_t'(leading_e) : exp_t'(BASE-1);
      assign t[2].s=neg[2];
    end else begin : raw_exponents
      // No input leading-zero hardware. Products have two integer positions,
      // the accumulator has a spare top zero, and zero uses a low sentinel.
      for (genvar i=0;i<3;i++) begin
        localparam int SIZE=i==2?P+1:2*SP;
        wire nz=i==2?(|n[2]):((|coeff[2*(i%2)]) && (|coeff[2*(i%2)+1]));
        assign t[i].e=nz ? u[i]+exp_t'(SIZE-1) : exp_t'(BASE-1);
        assign t[i].m=n[i]<<(W-SIZE);
        assign t[i].s=neg[i];
      end
    end
    wire ab=$signed(t[0].e)>=$signed(t[1].e);
    wire ac=$signed(t[0].e)>=$signed(t[2].e);
    wire bc=$signed(t[1].e)>=$signed(t[2].e);
    assign first=(ab && ac)?t[0]:(!ab && bc)?t[1]:t[2];
    assign mid=(ab!=ac)?t[0]:(ab==bc)?t[1]:t[2];
    assign last=(!ab && !ac)?t[0]:(ab && !bc)?t[1]:t[2];

    localparam int K0=2, K1=D1+1, K2=D2;
    wire signed [EW-1:0] x0=$signed(first.e)+exp_t'(K0);
    wire signed [EW-1:0] x1=$signed(mid.e)+exp_t'(K1);
    wire signed [EW-1:0] x2=$signed(last.e)+exp_t'(K2);
    wire cut1=x1<x0;
    wire signed [EW-1:0] min01=cut1?x1:x0;
    wire cut2=x2<min01;
    wire signed [EW-1:0] min012=cut2?x2:min01;
    wire [CW-1:0] pos[3];
    assign pos[0]=CW'(MW-W-K0);
    assign pos[1]=CW'(exp_t'(MW-W)-min01+$signed(mid.e));
    assign pos[2]=CW'(exp_t'(MW-W)-min012+$signed(last.e));
    wire [W-1:0] m[3]='{first.m,mid.m,last.m};
    wire [2:0] signs={last.s,mid.s,first.s};
    for (genvar i=0;i<3;i++) begin
      wire signed [W:0] positive=$signed({1'b0,m[i]});
      wire signed [W:0] signed_m=signs[i] ? -positive : positive;
      assign terms[i]=(MW+1)'(signed_m) <<< pos[i];
    end
    // Recover the physical exponent of the zone containing the leading bit.
    wire signed [EW-1:0] anchor=(lz>=D2)?min012:(lz>=D1)?min01:x0;
    assign msb=anchor-exp_t'(lz);
  end

  wire signed [MW:0] sum=terms[0]+terms[1]+terms[2];
  wire signbit=sum[MW];
  wire [MW-1:0] mag=signbit ? -sum : sum;
  lead_count #(MW) norm_sum(mag,lz);
  wire [MW-1:0] normalized=mag<<lz;
  wire [DE+DM:0] finite_r;
  wire [4:0] finite_f;
  round_norm #(DE,DM,EW) round_sum(normalized[MW-1-:P+1],|normalized[MW-P-2:0],signbit,msb,rm,finite_r,finite_f);
  localparam logic [DE+DM:0] QNAN={1'b0,{DE{1'b1}},1'b1,{(DM-1){1'b0}}};
  wire pinf=|(isinf & ~neg), ninf=|(isinf & neg);
  wire allzero=(zero[0] || zero[1]) && (zero[2] || zero[3]) && !(|n[2]);
  always_comb begin
    r=finite_r; f=finite_f;
    if (invalid || anynan || (pinf && ninf)) begin
      r=QNAN; f={invalid || (!anynan && pinf && ninf),4'b0};
    end else if (pinf || ninf) begin
      r={ninf,{DE{1'b1}},{DM{1'b0}}}; f='0;
    end else if (!(|mag)) begin
      r={(allzero && ((&neg) || !(|neg))) ? neg[0] : (rm==2),{(DE+DM){1'b0}}}; f='0;
    end
  end
endmodule
