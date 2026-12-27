# Copyright 2019-2021 ETH Zurich and University of Bologna.
# SPDX-License-Identifier: SHL-0.51
# Modified excerpts of fpnew_sdotp_multi.sv in EDITS below. This study
# changes ordering, alignment, sign selection, shift width and bypass logic.
"""Fetch only the four pinned source files. Generate a local negative control."""
import hashlib
from pathlib import Path
import urllib.request

REV = '35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3'
HASHES = {
    'pkg':'ba5b20c67e2cd80ab1a26f7f40ee469fce18b7e113d5e549eece5c3c1ddf03ef',
    'classifier':'c335e770ea2f5a3ee1bb82ff4f1d27c4d2d3975d79c5ae7298b8b53e9f349194',
    'rounding':'b7ca1dcbe08ccd4eb0da15c4d514f1c23cc35be98d0363e832d518ebf4b3c543',
    'sdotp_multi':'c0267b29ac058f5f5df94901459eb0c7068abd849d71b6effeeb4b379dcebec0',
}


def prepare(work, cache):
    cache.mkdir(exist_ok=True)
    for stem, expected in HASHES.items():
        path = cache / ('fpnew_' + stem + '.sv')
        if path.exists():
            data = path.read_bytes()
        else:
            url = f'https://raw.githubusercontent.com/pulp-platform/cvfpu/{REV}/src/{path.name}'
            with urllib.request.urlopen(url, timeout=20) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError('wrong source bytes for ' + path.name)
        if not path.exists():
            path.write_bytes(data)
        (work / path.name).write_bytes(data)

    # Pipeline loops are elaborated zero times. Make accidental use fail.
    inc = work / 'common_cells'
    inc.mkdir(exist_ok=True)
    (inc/'registers.svh').write_text(
        '`define FFL(a,b,c,d) unsupported_register ();\n'
        '`define FFLARNC(a,b,c,d,e,f,g) unsupported_register ();\n'
    )
    src = (work/'fpnew_sdotp_multi.sv').read_text().splitlines(keepends=True)
    # Replace by line numbers only on the pinned file. Keep upstream notices.
    for start, end, body in reversed(EDITS):
        src[start:end] = [body]
    local = ''.join(src).replace('module fpnew_sdotp_multi ', 'module local_trial ')
    (work/'local.sv').write_text('// Modified experimental alignment, intentionally fails tests.\n'+local)
    wrapper = Path('rtl/base_top.sv').read_text()
    (work/'patched_top.sv').write_text(wrapper.replace('base_top', 'patched_top').replace('fpnew_sdotp_multi', 'local_trial'))


EDITS = [
    (177, 177, """
  //  Normalisation shift of a subnormal source significand (left-aligned in SUPER_MAN_BITS):
  // 0.m = 1.f * 2^-s with s = (leading zeros of m) + 1. Used so that ordering and alignment see true magnitudes.
  function automatic logic [$clog2(SUPER_MAN_BITS+1)-1:0] subnorm_shift(logic [SUPER_MAN_BITS-1:0] m);
    subnorm_shift = '0;
    for (int i = 0; i < SUPER_MAN_BITS; i++) if (m[i]) subnorm_shift = SUPER_MAN_BITS - i;
  endfunction
"""),
    (614, 617, """                              ? 2 - signed'(fpnew_pkg::bias(dst_fmt_q)) - 2*signed'(SUPER_MAN_BITS) - 2 //  zero product: below every normalised nonzero product
                              : signed'(exponent_c + info_c.is_subnormal - signed'({1'b0, info_c.is_subnormal ? subnorm_shift(operand_c.mantissa) : '0})
                                        + exponent_d + info_d.is_subnormal - signed'({1'b0, info_d.is_subnormal ? subnorm_shift(operand_d.mantissa) : '0})
"""),
    (620, 623, """                              ? 2 - signed'(fpnew_pkg::bias(dst_fmt_q)) - 2*signed'(SUPER_MAN_BITS) - 2 //  zero product: below every normalised nonzero product
                              : signed'(exponent_a + info_a.is_subnormal - signed'({1'b0, info_a.is_subnormal ? subnorm_shift(operand_a.mantissa) : '0})
                                        + exponent_b + info_b.is_subnormal - signed'({1'b0, info_b.is_subnormal ? subnorm_shift(operand_b.mantissa) : '0})
"""),
    (910, 914, """  assign mantissa_a = info_a_q2.is_subnormal ? {1'b1, SUPER_MAN_BITS'(operand_a_q2.mantissa << subnorm_shift(operand_a_q2.mantissa))}
                                              : {info_a_q2.is_normal, operand_a_q2.mantissa};   //  normalised
  assign mantissa_b = info_b_q2.is_subnormal ? {1'b1, SUPER_MAN_BITS'(operand_b_q2.mantissa << subnorm_shift(operand_b_q2.mantissa))}
                                              : {info_b_q2.is_normal, operand_b_q2.mantissa};   //  normalised
  assign mantissa_c = info_c_q2.is_subnormal ? {1'b1, SUPER_MAN_BITS'(operand_c_q2.mantissa << subnorm_shift(operand_c_q2.mantissa))}
                                              : {info_c_q2.is_normal, operand_c_q2.mantissa};   //  normalised
  assign mantissa_d = info_d_q2.is_subnormal ? {1'b1, SUPER_MAN_BITS'(operand_d_q2.mantissa << subnorm_shift(operand_d_q2.mantissa))}
                                              : {info_d_q2.is_normal, operand_d_q2.mantissa};   //  normalised
"""),
    (1191, 1192, """  logic signed [DST_EXP_WIDTH:0] exponent_difference_z;
"""),
    (1233, 1233, """  //  Compare the true magnitudes of the int and min addends (aligned by their exponent
  // difference) instead of deciding from the exponents alone; significands of products lie in [1,4) and the
  // accumulator may be subnormal, so a larger exponent does not imply a larger magnitude.
  localparam int unsigned SGN_K = DST_PRECISION_BITS + 2;
  logic [DST_PRECISION_BITS+SGN_K-1:0] sgn_int_aligned, sgn_min_aligned;
  logic signed [DST_EXP_WIDTH:0]       sgn_exp_diff;
  always_comb begin
    sgn_exp_diff    = signed'(exponent_int_q) - signed'(exponent_min_q);
    sgn_min_aligned = (DST_PRECISION_BITS+SGN_K)'(addend_min);
    if (sgn_exp_diff <= 0)                     sgn_int_aligned = (DST_PRECISION_BITS+SGN_K)'(addend_int);
    else if (sgn_exp_diff >= signed'(SGN_K))   sgn_int_aligned = (DST_PRECISION_BITS+SGN_K)'(addend_int) << SGN_K;
    else                                       sgn_int_aligned = (DST_PRECISION_BITS+SGN_K)'(addend_int) << sgn_exp_diff;
  end
"""),
    (1236, 1237, """      if (sgn_int_aligned > sgn_min_aligned) begin
"""),
    (1238, 1241, """      end else if (sgn_int_aligned == sgn_min_aligned) begin
"""),
    (1452, 1452, """  //  Bits of the min addend shifted out in the bypass path (exact cancellation of max and
  // int, min far below) were dropped without a sticky; jam them into the LSB.
  localparam int unsigned BYP_K = DST_PRECISION_BITS+PRECISION_BITS+4;
  logic bypass_jam;
  always_comb begin
    bypass_jam = 1'b0;
    if (exponent_min_q2 <= 0) begin
      for (int i = 0; i < DST_PRECISION_BITS; i++)
        if (addend_min_q[i] && (signed'(i + BYP_K) < signed'(-exponent_min_q2 + 1))) bypass_jam = 1'b1;
    end
  end
"""),
    (1454, 1456, """                                                          : ((addend_min_q << (DST_PRECISION_BITS+PRECISION_BITS+4))
                                                             >> signed'(-exponent_min_q2+1)) | bypass_jam
"""),
]
