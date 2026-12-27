// SPDX-License-Identifier: SHL-0.51
// Synthesis top for exdot (debug output left unconnected so it is removed).
module exdot_opt_top #(parameter int SE = 5, parameter int SM = 2, parameter int DE = 5, parameter int DM = 10) (
  input  logic [SE+SM:0] a, b, c, d, input logic [DE+DM:0] e, input logic op_mod, input logic [2:0] rm,
  output logic [DE+DM:0] r, output logic [4:0] f);
  logic unused;
  exdot_opt #(.SE(SE), .SM(SM), .DE(DE), .DM(DM)) u (.a, .b, .c, .d, .e, .op_mod, .rm, .r, .f, .dbg_ovf(unused));
endmodule
