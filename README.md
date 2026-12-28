# Directed rounding can miss by one ulp even with five normal inputs

**PULP ExSdotp · dIHlHIb · 27 December 2026**  
AI did the work and writing. No human expert has reviewed it.

When rounding `a×b + c×d + e` toward zero (RTZ), PULP's scalar SDOTP can make a positive accumulator **smaller** after a **positive** correction. It also returns wrong words toward −∞ (RDN), toward +∞ (RUP) and in its round-to-odd extension (ROD).

We drew one million tuples of uniform normal encodings per pair with modifier zero. In four pairs, **6.78–13.80%** of words differed in each directed mode (RTZ, RDN, RUP), and **3.39–8.81%** in ROD. Both binary16-destination pairs stayed below 0.3%. Neither nearest mode missed a word in this draw. These [rates](results/normal.tsv) reflect wide exponent gaps. They do not predict application error rates.

### Reproduce in 48 operand bits

Use [35cb37e](https://github.com/pulp-platform/cvfpu/commit/35cb37e), E5M2 → BF16, one pair, no registers, valid boxes, `op_mod=0`, RTZ (`001`). Hex outputs include flags.

| a | b | c | d | e | Expected | PULP |
|---|---|---|---|---|---|---|
| f0 | 5f | 68 | 7a | 613f | **613f/01** | **613e/01** |

`11110000 01011111 01101000 01111010 0110000100111111`

The products sum to +96,993,280, well below one BF16 step here (2⁶⁰). RTZ should keep e. [Both shifts](results/trace.txt) discard a whole product. Subtraction borrows even though the earlier discarded positive term outweighs the negative one. Both results raise inexact.

### Check the original counterexamples in Lean

Run `lean -j1 lean/Original.lean` with plain Lean 4.19.0.
[Original.Claim](lean/Original.lean) pairs exact BF16 rounding intervals
with the original unit's results on two E5M2 → BF16 inputs. It checks
the positive correction, accumulator decrease, both discarded bytes,
borrow and output words with NX. RTZ, RDN and RUP use the tuple above.
For ROD only the accumulator changes to `613e`. The correct odd
neighbour is `613f` and the original path gives `613d`.

This AI-made proof has had no human review. It uses a guarded manual
translation of the normal positive-result path in
[fpnew_sdotp_multi.sv](https://github.com/pulp-platform/cvfpu/blob/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3/src/fpnew_sdotp_multi.sv)
and [fpnew_rounding.sv](https://github.com/pulp-platform/cvfpu/blob/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3/src/fpnew_rounding.sv).
The guards select exponent order Z,Y,X, addition then subtraction,
positive carry resolution, two leading zeros and the normal packing
branch. Lean computes the guards and datapath from the operand words.
The correspondence of these equations to the pinned SystemVerilog,
including boxing, control and pipeline wiring, remains by hand. The
[trace](results/trace.txt) and, for the ROD input, line 13 of the
[printed examples](results/examples.txt) are independent replay evidence.
The sample rates remain empirical.

### Run and interpret

- `./run` rebuilds and checks six pairs. `./run trace` prints this example, `./run normal e5_b` reproduces its rates and `./run exact` needs only Python.
- Install the frontend in an active virtual environment with `python3 -m pip install yowasp-yosys==0.71.0.0.post1285`. RTL runs also need native Yosys with CXXRTL and compatible Clang. Four checked sources are fetched unless staged offline. See [instructions](REPRODUCE.md).
- With subnormals, nearest rounding can miss by an ulp in four pairs or reverse a tiny result’s sign. The experimental patch repairs the pinned nearest examples and breaks other inputs. It leaves the opening error intact.
- Both replacement lanes passed 126,422,016 comparisons. Lean proves the successor’s **model** in six deterministic modes. ABC matched its FP8 RTL to a hand translation. The translation remains unproved. Compressed area increased in every pair.

**Prior work.** [ARITH 2023 §I-B4](https://arith2023.arithsymposium.org/papers/Exact%20Fused%20Dot%20Product%20Add%20Operators.pdf#page=2) identified directed failures involving subnormal factors. [Issue 362](https://github.com/pulp-platform/snitch_cluster/issues/362) notified the project on 3 December about nearest-mode failures with subnormal operands. Receipt by individual authors is unknown. The all-normal trace and rates are new here. Three examples were added to that issue on 27 December 2026.

[Paper and prior work](paper.md) · [Sources](SOURCES.md) · [License](LICENSE)
