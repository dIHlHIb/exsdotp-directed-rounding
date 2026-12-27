// SPDX-License-Identifier: SHL-0.51
// Balanced priority encoder. For zero the count is immaterial to either client.
module lead_count #(parameter int W=13, L=$clog2(W)) (
  input logic [W-1:0] x, output logic [L-1:0] count
);
  localparam int M=1<<L;
  wire [M-1:0] pad={x,{(M-W){1'b0}}};
  wire [2*M-1:1] anybit;
  wire [L-1:0] distbit [2*M-1:1];
  for (genvar j=0;j<M;j++) begin
    assign anybit[M+j]=pad[M-1-j];
    assign distbit[M+j]='0;
  end
  for (genvar j=1;j<M;j++) begin
    localparam int STEP=M/(2*(1<<($clog2(j+1)-1)));
    assign anybit[j]=anybit[2*j] | anybit[2*j+1];
    assign distbit[j]=anybit[2*j] ? distbit[2*j] : (L'(STEP) | distbit[2*j+1]);
  end
  assign count=distbit[1];
endmodule

// g contains a normalized p-bit significand followed by one guard bit.
// Any nonzero bits below it are summarized in tail. top is the physical MSB.
module round_norm #(parameter int DE=5, DM=10, EW=12, P=DM+1) (
  input logic [P:0] g, input logic tail, neg,
  input logic signed [EW-1:0] top,
  input logic [2:0] rm, output logic [DE+DM:0] r, output logic [4:0] f
);
  localparam int B=(1<<(DE-1))-1, EMIN=1-B;
  typedef logic signed [EW-1:0] exp_t;
  function automatic logic increment(input logic odd, guardbit, sticky);
    return (rm==5 && !odd && (guardbit || sticky)) || (rm==0 && guardbit && (sticky || odd)) || (rm==4 && guardbit) ||
           (((rm==2 && neg) || (rm==3 && !neg)) && (guardbit || sticky));
  endfunction
  wire sub = top<exp_t'(EMIN);
  wire [EW-1:0] delta = sub ? exp_t'(EMIN)-top : '0;
  // Shift g together with a jammed low bit. Each layer has a constant cut.
  localparam int L=$clog2(P+1);
  wire [P:0] a [L:0];
  wire jam [L:0];
  assign a[0]=g; assign jam[0]=tail;
  for (genvar i=0;i<L;i++) begin
    localparam int D=1<<i;
    assign a[i+1]=delta[i] ? a[i]>>D : a[i];
    assign jam[i+1]=jam[i] || (delta[i] && (|a[i][D-1:0]));
  end
  wire farshift=|delta[EW-1:L];
  wire [P:0] h=farshift ? '0 : a[L];
  wire st=jam[L] || (farshift && (|a[L]));
  wire nx=h[0] || st;
  wire [P:0] rounded={1'b0,h[P:1]}+increment(h[1],h[0],st);
  wire unbounded_carry=(&g[P:1]) && increment(g[1],g[0],tail);
  wire of=(top>exp_t'(B)) || ((top==exp_t'(B)) && unbounded_carry);
  wire outward=(rm==2 && neg) || (rm==3 && !neg);
  wire [DE+DM-1:0] inf={{DE{1'b1}},{DM{1'b0}}};
  always_comb begin
    f={4'b0,nx};
    if (of) begin
      r={neg,((rm==0 || rm==4 || outward) ? inf : inf-1'b1)}; f=5'b00101;
    end else if (sub) begin
      r={neg,(DE+DM)'(rounded)};
      f[1]=nx && !(top==exp_t'(EMIN-1) && unbounded_carry);
    end else r={neg,DE'(top+exp_t'(B)+exp_t'(rounded[P])),rounded[DM-1:0]};
  end
endmodule
