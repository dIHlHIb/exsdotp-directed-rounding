// SPDX-License-Identifier: SHL-0.51
// Only the MODE=1, WIDTH>1 combinational interface used in SDOTP.
// The count on an empty input is ignored by the lane.
module lzc #(parameter int WIDTH=2, MODE=1)(
    input logic [WIDTH-1:0] in_i,
    output logic [$clog2(WIDTH)-1:0] cnt_o,
    output logic empty_o);
  if (MODE != 1 || WIDTH < 2) $error("unsupported lzc");
  lead_count #(WIDTH) calc(in_i,cnt_o);
  assign empty_o = ~|in_i;
endmodule
