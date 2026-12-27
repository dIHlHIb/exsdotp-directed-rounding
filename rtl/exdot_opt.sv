// SPDX-License-Identifier: SHL-0.51
// Single shared first-stage aligner; normalized operands and right-only jam shifters.
module exdot_opt #(
  parameter int SE = 5, parameter int SM = 2,   // source exponent / mantissa bits
  parameter int DE = 5, parameter int DM = 10   // destination exponent / mantissa bits
) (
  input  logic [SE+SM:0] a, b, c, d,
  input  logic [DE+DM:0] e,
  input  logic           op_mod,
  input  logic [2:0]     rm,
  output logic [DE+DM:0] r,
  output logic [4:0]     f,
  output logic           dbg_ovf
);
  localparam int SB = (1 << (SE - 1)) - 1, DB = (1 << (DE - 1)) - 1;
  localparam int P = DM + 1, NW = P + 2;
  localparam int EW = ((SE + 1 > DE) ? SE + 1 : DE) + 2;
  localparam logic [2:0] RNE = 3'd0, RTZ = 3'd1, RDN = 3'd2, RUP = 3'd3, RMM = 3'd4;
  typedef logic signed [EW-1:0] ex_t;
  typedef logic [NW-1:0] sig_t;

  // ---- decode ----------------------------------------------------------------------------------------------------
  typedef enum logic [1:0] {FIN, INF, QNAN, SNAN} kind_e;
  function automatic logic [SM+1+EW+2:0] unpack_s(input logic [SE+SM:0] x);  // {kind, unit, m}
    logic [SE-1:0] fld; logic [SM-1:0] fr; kind_e k; ex_t u; logic [SM:0] m;
    fld = x[SE+SM-1:SM]; fr = x[SM-1:0];
    k = (&fld) ? ((fr == '0) ? INF : (fr[SM-1] ? QNAN : SNAN)) : FIN;
    m = {(fld != '0), fr};
    u = ((fld == '0) ? ex_t'(1) : ex_t'(fld)) - ex_t'(SB) - ex_t'(SM);
    return {k, u, m};
  endfunction

  logic [SM+1+EW+2:0] ua, ub, uc, ud;
  assign ua = unpack_s(a); assign ub = unpack_s(b); assign uc = unpack_s(c); assign ud = unpack_s(d);
  kind_e ka, kb, kc, kd, ke, k0, k1, k2;
  logic [SM:0] ma, mb, mc, md; ex_t xa, xb, xc, xd;
  assign {ka, xa, ma} = ua; assign {kb, xb, mb} = ub; assign {kc, xc, mc} = uc; assign {kd, xd, md} = ud;

  // products and accumulator as terms (n, unit, neg)
  sig_t n0, n1, n2; ex_t u0, u1, u2; logic s0, s1, s2;
  assign s0 = a[SE+SM] ^ b[SE+SM] ^ op_mod;
  assign s1 = c[SE+SM] ^ d[SE+SM] ^ op_mod;
  assign n0 = sig_t'(ma) * sig_t'(mb); assign u0 = xa + xb;
  assign n1 = sig_t'(mc) * sig_t'(md); assign u1 = xc + xd;
  logic [DE-1:0] efld; logic [DM-1:0] efr;
  assign efld = e[DE+DM-1:DM]; assign efr = e[DM-1:0]; assign s2 = e[DE+DM];
  assign ke = (&efld) ? ((efr == '0) ? INF : (efr[DM-1] ? QNAN : SNAN)) : FIN;
  assign n2 = sig_t'({(efld != '0), efr});
  assign u2 = ((efld == '0) ? ex_t'(1) : ex_t'(efld)) - ex_t'(DB) - ex_t'(DM);

  function automatic kind_e pkind(input kind_e x, input kind_e y, input logic xz, input logic yz);
    if (x == SNAN || y == SNAN || (x == INF && y == FIN && yz) || (y == INF && x == FIN && xz)) return SNAN;
    if (x == QNAN || y == QNAN) return QNAN;
    if (x == INF || y == INF) return INF;
    return FIN;
  endfunction
  assign k0 = pkind(ka, kb, ma == '0, mb == '0);
  assign k1 = pkind(kc, kd, mc == '0, md == '0);
  assign k2 = ke;


  localparam int BPROD=2*(1-SB-SM), BACC=1-DB-DM;
  localparam ex_t ZERO_TOP=ex_t'(((BPROD<BACC)?BPROD:BACC)-2);
  localparam int L=$clog2(NW);
  typedef struct packed { ex_t t; sig_t m; logic s; } term_t;
  wire [NW-1:0] raw[3]='{n0,n1,n2};
  wire signed [EW-1:0] unit_in[3]='{u0,u1,u2};
  wire [2:0] signs={s2,s1,s0};
  term_t term[3], h, m, l;
  for (genvar i=0;i<3;i++) begin
    wire [L-1:0] left;
    lead_count #(NW) norm(raw[i],left);
    assign term[i].m=raw[i]<<left;
    assign term[i].t=(|raw[i]) ? unit_in[i]+ex_t'(NW-1)-ex_t'(left) : ZERO_TOP;
    assign term[i].s=signs[i];
  end

  function automatic logic ge(input term_t a, b);
    return ($signed(a.t)>$signed(b.t)) || (a.t==b.t && a.m>=b.m);
  endfunction
  wire ab=ge(term[0],term[1]), ac=ge(term[0],term[2]), bc=ge(term[1],term[2]);
  assign h=(ab && ac)?term[0]:(!ab && bc)?term[1]:term[2];
  assign m=(ab!=ac)?term[0]:(ab==bc)?term[1]:term[2];
  assign l=(!ab && !ac)?term[0]:(ab && !bc)?term[1]:term[2];

  // Move only to a coarser grid. Each stage also reduces the chunk it discards.
  function automatic logic [NW:0] shr_jam(input sig_t n, input ex_t distance, input logic sticky);
    logic j; sig_t v;
    v=n; j=sticky;
    for (int i=0;i<L;i++) if (distance[i]) begin
      j |= |(v & sig_t'((1<<(1<<i))-1)); v >>= (1<<i);
    end
    if (|distance[EW-1:L]) return {sticky || (|n),{NW{1'b0}}};
    return {j,v};
  endfunction

  // Output carry/borrow in the extra bit. Combining complement and carry-in
  // implements a-b-1 when an unlike-signed tail is nonzero.
  function automatic logic [NW:0] add_heads(input sig_t a,b, input logic diff,sticky);
    return {1'b0,a}+({1'b0,b}^{(NW+1){diff}})+(NW+1)'(diff && !sticky);
  endfunction

  wire [EW-1:0] gap=$signed(h.t)-$signed(m.t);
  wire bypass=!(|l.m);
  wire lead=!bypass && ((gap<=1) || (gap==2 && h.s!=m.s));
  term_t fa,fb;
  assign fa=lead?h:m;
  assign fb=lead?m:l;
  // slack is the difference between the register width and the selected grid width.
  wire [1:0] slack1=lead?((gap==2)?0:1):2;
  wire signed [EW-1:0] anchor1=$signed(fa.t)+ex_t'(slack1);
  wire signed [EW-1:0] sh1=anchor1-$signed(fb.t);
  wire [NW:0] aligned1=shr_jam(fb.m,sh1,1'b0);
  wire [NW:0] partial=add_heads(fa.m>>slack1,aligned1[NW-1:0],fa.s!=fb.s,aligned1[NW]);

  // Only a leading-pair partial needs to be normalized for the post-add comparison.
  // A lower-pair partial carries its existing grid and sticky into stage two.
  wire [L-1:0] plz;
  lead_count #(NW) partial_lz(partial[NW-1:0],plz);
  term_t exact_partial;
  assign exact_partial.m=partial[NW-1:0]<<plz;
  assign exact_partial.t=(|partial[NW-1:0]) ? anchor1-ex_t'(plz) : ZERO_TOP;
  assign exact_partial.s=fa.s;
  wire partial_first=ge(exact_partial,l);
  term_t big,small_term;
  logic small_tail;
  always_comb begin
    big=h; small_term=m; small_tail=0;
    if (lead) begin
      big=partial_first?exact_partial:l;
      small_term=partial_first?l:exact_partial;
    end else if (!bypass) begin
      small_term={anchor1,partial[NW-1:0],fa.s}; small_tail=aligned1[NW];
    end
  end
  wire empty=!(|small_term.m) && !small_tail;
  wire slack2=(big.s==small_term.s) && !big.m[0];
  wire signed [EW-1:0] anchor2=$signed(big.t)+ex_t'(slack2);
  wire signed [EW-1:0] sh2=anchor2-$signed(small_term.t);
  wire [NW:0] aligned2=shr_jam(small_term.m,sh2,small_tail);
  wire [NW:0] final_add=add_heads(big.m>>slack2,aligned2[NW-1:0],big.s!=small_term.s,aligned2[NW]);

  wire [NW-1:0] head=empty?big.m:final_add[NW-1:0];
  wire tail=!empty && aligned2[NW];
  wire [L-1:0] hlz;
  lead_count #(NW) final_lz(head,hlz);
  wire [NW-1:0] norm=head<<hlz;
  wire signed [EW-1:0] phys_top=(empty?$signed(big.t):anchor2)-ex_t'(hlz);
  wire [DE+DM:0] rounded;
  wire [4:0] flags;
  round_norm #(DE,DM,EW) pack(norm[NW-1:1],tail||norm[0],big.s,phys_top,rm,rounded,flags);

  wire unanimous=!(|n0) && !(|n1) && !(|n2) && s0==s1 && s1==s2;
  wire [DE+DM:0] rf=(|head)?rounded:{unanimous?s0:(rm==RDN),{(DE+DM){1'b0}}};
  wire [4:0] ff=(|head)?flags:5'b0;
  assign dbg_ovf=(!bypass && (partial[NW] || (lead && aligned1[NW]))) ||
                 (!empty && (final_add[NW] || sh2[EW-1])) || (!(|head) && tail);

  localparam logic [DE+DM:0] DINF={1'b0,{DE{1'b1}},{DM{1'b0}}};
  localparam logic [DE+DM:0] DNAN={1'b0,{DE{1'b1}},1'b1,{(DM-1){1'b0}}};
  // ---- special values -----------------------------------------------------------------------------------------
  logic inv, anynan, pinf, ninf;
  always_comb begin
    inv = (k0 == SNAN) || (k1 == SNAN) || (k2 == SNAN);
    anynan = inv || (k0 == QNAN) || (k1 == QNAN) || (k2 == QNAN);
    pinf = (k0 == INF && !s0) || (k1 == INF && !s1) || (k2 == INF && !s2);
    ninf = (k0 == INF && s0) || (k1 == INF && s1) || (k2 == INF && s2);
    if (k0 == FIN && k1 == FIN && k2 == FIN) begin r = rf; f = ff; end
    else if (anynan || (pinf && ninf)) begin r = DNAN; f = (inv || (!anynan && pinf && ninf)) ? 5'b10000 : 5'b0; end
    else begin r = DINF | {ninf, {(DE+DM){1'b0}}}; f = 5'b0; end
  end
endmodule
