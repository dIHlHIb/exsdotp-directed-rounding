// SPDX-License-Identifier: SHL-0.51
// Executable window recurrence for combinational equivalence.
// Independent of DUT functions. Same mathematical algorithm as the Lean model.
// A term is (-1)^neg * (integer mag + omitted fraction) * 2^(top-W+1).
// top is an anchor, the leading exponent when normalized and nonzero.
module window_spec #(parameter int SE=5, SM=2, DE=5, DM=10) (
  input logic [SE+SM:0] a,b,c,d, input logic [DE+DM:0] e,
  input logic op_mod, input logic [2:0] rm,
  output logic [DE+DM:0] r, output logic [4:0] f);
  localparam int SB=(1<<(SE-1))-1, DB=(1<<(DE-1))-1;
  localparam int P=DM+1, W=P+2, MIN=1-DB;
  localparam int Z=(2*(1-SB-SM)<MIN-DM?2*(1-SB-SM):MIN-DM)-2;
  typedef logic signed [15:0] exponent;
  typedef struct packed { exponent top; logic [31:0] mag; logic neg; logic rem; } term;

  function automatic term normalize(input logic [31:0] n,input exponent unit,input logic sign);
    int high;
    high=0;
    for(int k=0;k<32;k++) if(n[k]) high=k;
    normalize.top=(n==0)?Z:unit+high;
    normalize.mag=n<<(W-1-high);
    normalize.neg=sign;
    normalize.rem=0;
  endfunction
  function automatic exponent power(input logic [SE+SM:0] v);
    return (v[SM+:SE]==0?1:int'(v[SM+:SE]))-SB-SM;
  endfunction
  function automatic logic [SM:0] sig(input logic [SE+SM:0] v);
    return {v[SM+:SE]!=0,v[SM-1:0]};
  endfunction
  function automatic logic smaller(input term u,v);
    if(u.top==v.top) return u.mag<v.mag;
    return $signed(u.top)<$signed(v.top);
  endfunction
  // Form the quotient and check exactness by reconstructing the dividend.
  // A negative fraction requires rounding the magnitude difference down.
  function automatic term join_at(input term x,y,input int slack);
    int delta;
    logic [31:0] a0,b0;
    logic inexact;
    delta=$signed(x.top)+slack-$signed(y.top);
    a0=x.mag>>slack;
    b0=y.mag>>delta;
    inexact=y.rem || (b0<<delta)!=y.mag;
    join_at.mag=(x.neg==y.neg)?a0+b0:a0-b0-inexact;
    join_at.rem=inexact;
    join_at.neg=x.neg;
    join_at.top=$signed(x.top)+slack;
  endfunction

  wire [DE-1:0] ef=e[DM+:DE];
  wire [P-1:0] em={ef!=0,e[DM-1:0]};
  wire s=a[SE+SM]^b[SE+SM]^op_mod, t=c[SE+SM]^d[SE+SM]^op_mod, u=e[DE+DM];
  term x,y,z,h,m,l,q,v,big,little,ans;
  integer gap;
  always_comb begin
    x=normalize(sig(a)*sig(b),power(a)+power(b),s);
    y=normalize(sig(c)*sig(d),power(c)+power(d),t);
    z=normalize(em,((ef==0)?1:int'(ef))-DB-DM,u);
    h=x; m=y; l=z;
    if(smaller(h,m)) {h,m}={m,h};
    if(smaller(m,l)) {m,l}={l,m};
    if(smaller(h,m)) {h,m}={m,h};
    gap=$signed(h.top)-$signed(m.top);
    big=h; little=m; q='0; v='0;
    if(l.mag!=0) begin
      if(gap<2 || (gap==2 && h.neg!=m.neg)) begin
        q=join_at(h,m,gap==2?0:1);
        v=normalize(q.mag,$signed(q.top)-W+1,q.neg);
        if(smaller(v,l)) begin big=l; little=v; end
        else begin big=v; little=l; end
      end else little=join_at(m,l,2);
    end
    if(little.mag==0 && !little.rem) ans=big;
    else ans=join_at(big,little,(big.neg==little.neg && big.mag%2==0)?1:0);
  end

  // Round the normalized window independently on two grids.
  function automatic logic [W:0] quant(input logic [W-1:0] n,input logic tail,neg,input int shift);
    logic [W-1:0] lower;
    logic guard,more,advance,nx;
    lower=n>>shift;
    guard=(n>>(shift-1))&1;
    more=tail||(((n>>(shift-1))<<(shift-1))!=n);
    nx=more||guard;
    case(rm)
      0: advance=guard&&(more||lower[0]);
      2: advance=neg&&nx;
      3: advance=!neg&&nx;
      4: advance=guard;
      5: advance=nx&&!lower[0];
      default: advance=0;
    endcase
    return {nx,lower+W'(advance)};
  endfunction
  term normalized;
  integer top,shift,unlimited,field;
  logic [W:0] full,stored;
  logic outwards;
  localparam logic [DE+DM-1:0] INF={ {DE{1'b1}}, {DM{1'b0}} };
  localparam logic [SE+SM-1:0] SI={ {SE{1'b1}}, {SM{1'b0}} };
  wire [SE+SM-1:0] A=a,B=b,C=c,D=d;
  wire [DE+DM-1:0] E=e;
  wire invalid=(A==SI && B==0)||(B==SI && A==0)||(C==SI && D==0)||(D==SI && C==0)
       || (A>SI&&!A[SM-1]) || (B>SI&&!B[SM-1]) || (C>SI&&!C[SM-1]) || (D>SI&&!D[SM-1]) || (E>INF&&!E[DM-1]);
  wire nan=A>SI||B>SI||C>SI||D>SI||E>INF;
  wire i=A==SI||B==SI, j=C==SI||D==SI, k=E==INF;
  wire conflict=(i&&j&&s!=t)||(j&&k&&t!=u)||(k&&i&&u!=s);
  always_comb begin
    normalized=normalize(ans.mag,$signed(ans.top)-W+1,ans.neg);
    top=$signed(normalized.top);
    shift=top<MIN?2+MIN-top:2;
    full=quant(normalized.mag,ans.rem,ans.neg,2);
    stored=quant(normalized.mag,ans.rem,ans.neg,shift);
    unlimited=top+int'(full[P]);
    outwards=rm==0||rm==4||(rm==2&&ans.neg)||(rm==3&&!ans.neg);
    field=top<MIN?0:top-MIN;
    r={ans.neg,(DE+DM)'((field<<DM)+stored[W-1:0])};
    f=stored[W]?((unlimited<MIN)?3:1):0;
    if(invalid||nan||conflict) begin
      r=INF+(1<<(DM-1)); f=(invalid||(!nan&&conflict))?16:0;
    end else if(i||j||k) begin
      r={i?s:(j?t:u),INF}; f=0;
    end else if(ans.mag==0) begin
      r={(x.mag==0&&y.mag==0&&z.mag==0&&s==t&&t==u)?s:(rm==2),{(DE+DM){1'b0}}}; f=0;
    end else if(unlimited>DB) begin
      r={ans.neg,outwards?INF:INF-1'b1}; f=5;
    end
  end
endmodule
