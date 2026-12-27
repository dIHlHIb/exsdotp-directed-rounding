// SPDX-License-Identifier: SHL-0.51
// One combinational SDOTP lane with a single source and destination format.
// SDOTP only, combinational (NumPipeRegs=0). Same port contract as the new datapath top.
module base_top #(parameter int SRC = 3, parameter int DST = 2) (
  input  logic [fpnew_pkg::fp_width(fpnew_pkg::fp_format_e'(SRC))-1:0] a, b, c, d,
  input  logic [fpnew_pkg::fp_width(fpnew_pkg::fp_format_e'(DST))-1:0] e,
  input  logic        op_mod,
  input  logic [2:0]  rm,
  output logic [fpnew_pkg::fp_width(fpnew_pkg::fp_format_e'(DST))-1:0] r,
  output logic [4:0]  f
);
  localparam int SW = fpnew_pkg::fp_width(fpnew_pkg::fp_format_e'(SRC)), DW = fpnew_pkg::fp_width(fpnew_pkg::fp_format_e'(DST));
  function automatic fpnew_pkg::fmt_logic_t onehot(int k); fpnew_pkg::fmt_logic_t x; x = '0; x[k] = 1'b1; return x; endfunction
  fpnew_pkg::status_t st; logic rdy, ext, tg, mk, ax, busy, vld;
  fpnew_sdotp_multi #(.SrcDotpFpFmtConfig(onehot(SRC)), .DstDotpFpFmtConfig(onehot(DST)), .NumPipeRegs(0)) u (
    .clk_i(1'b0), .rst_ni(1'b1), .sdotp_hart_id_i('0),
    .operand_a_i({{(DW-SW){1'b1}}, a}), .operand_b_i(b), .operand_c_i({{(DW-SW){1'b1}}, c}), .operand_d_i(d),
    .dst_operands_i(e), .is_boxed_i('1), .rnd_mode_i(fpnew_pkg::roundmode_e'(rm)), .op_i(fpnew_pkg::SDOTP),
    .op_mod_i(op_mod), .src_fmt_i(fpnew_pkg::fp_format_e'(SRC)), .dst_fmt_i(fpnew_pkg::fp_format_e'(DST)),
    .tag_i(1'b0), .mask_i(1'b1), .aux_i(1'b0), .in_valid_i(1'b1), .in_ready_o(rdy), .flush_i(1'b0),
    .result_o(r), .status_o(st), .extension_bit_o(ext), .tag_o(tg), .mask_o(mk), .aux_o(ax),
    .out_valid_o(vld), .out_ready_i(1'b1), .busy_o(busy));
  assign f = {st.NV, st.DZ, st.OF, st.UF, st.NX};
endmodule
