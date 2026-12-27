# Directed rounding failures with five normal inputs in PULP ExSdotp

**dIHlHIb · 27 December 2026**  
AI performed the research, implementation, verification and writing. No human expert has reviewed the work.

**Summary.** Rounding a two-product dot sum toward zero, down or up gave a wrong word on **6.78–13.80%** of uniformly drawn normal tuples in four expanding format pairs. The two binary16 destinations stayed below 0.3%. Round-to-odd also failed in all six pairs. A positive correction can decrease a positive accumulator. The hardware reduces the two small terms to separate sticky bits and can lose which term wins. Neither nearest mode missed a word in this draw. With subnormal operands, nearest-mode value failures reproduce in four pairs. A local fix leaves the first problem intact and breaks other cases. We test two replacements and prove the arithmetic model of one in Lean.

## 1 · A positive increment makes the answer smaller

Run `./run trace` for [this replay](results/trace.txt) on [PULP CVFPU 35cb37e, 6 November 2026](https://github.com/pulp-platform/cvfpu/commit/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3). The [wrapper](rtl/base_top.sv) selects one scalar SDOTP pair, valid boxes, ready and valid high, no registers and stochastic rounding disabled. Unless noted, the modifier is zero. Our test criterion is one rounding of the exact sum ab + cd + e. Output words and five flags (NV, DZ, OF, UF, NX) are hexadecimal.

Take E5M2 → BF16, `f0 5f 68 7a 613f`. The products are −1.75 × 2²¹ and +1.5 × 2²⁶. Their sum is **+96,993,280**. The accumulator is 191 × 2⁶⁰, with spacing 2⁶⁰ on either side. The exact result lies just **above** e. Toward zero (RTZ), e must survive unchanged. The unit returns the preceding BF16 word and correctly reports inexact.

| Mode | Expected | PULP |
|---|---|---|
| RTZ, RDN | 613f/01 | 613e/01 |
| RUP | 6140/01 | 613f/01 |
| RNE, RMM, ROD | 613f/01 | 613f/01 |

### Where the bits go

The [probe](tests/probe.sv) reads these internal signals. All significands and sums below are hex. Shifts and exponent keys are decimal. The source precision is 3 bits and destination precision is 8.

1. [Sort](https://github.com/pulp-platform/cvfpu/blob/35cb37e/src/fpnew_sdotp_multi.sv#L614-L656). The biased keys for e, cd and ab are 194, 154 and 149. The sorted magnitudes are `bf`, `60`, `70`. The product keys include one extra shift. The order is correct.
2. [First alignment](https://github.com/pulp-platform/cvfpu/blob/35cb37e/src/fpnew_sdotp_multi.sv#L1145-L1178). The gap 40 is [capped at 19](https://github.com/pulp-platform/cvfpu/blob/35cb37e/src/fpnew_sdotp_multi.sv#L744-L753). No bit of +cd reaches the adder. The low byte `01100000` (bits 6 and 5 set) becomes `sticky_before_add=1`. The sum stays `bf << 11 = 5f800`. The first remainder no longer has a magnitude.
3. [Second alignment](https://github.com/pulp-platform/cvfpu/blob/35cb37e/src/fpnew_sdotp_multi.sv#L1196-L1229). The first sum’s exponent advances by one. The gap 46 is capped at 23. The retained magnitude of ab is zero. Its discarded byte `01110000` (bits 6, 5 and 4 set) becomes `sticky_before_add_z=1`.
4. [Borrow](https://github.com/pulp-platform/cvfpu/blob/35cb37e/src/fpnew_sdotp_multi.sv#L1420-L1458). Three padding bits give `2fc000`. For subtraction the unit complements the retained zero and suppresses carry-in because the second sticky is set. The result is `2fbfff`, one internal unit below e. The earlier positive remainder cannot offset this borrow.
5. [Normalize and round](https://github.com/pulp-platform/cvfpu/blob/35cb37e/src/fpnew_sdotp_multi.sv#L1752-L1789). The low 14 bits are now all ones. The mantissa including guard is `17d`. Magnitude `613e` with guard/sticky `11₂` describes a value just **below** e. RTZ keeps it. Nearest rounding recovers e. ROD happens to recover this odd e too. Changing only e to even `613e` gives `613d/01` under ROD where `613f/01` is required.

Two controls isolate the loss. Change a to `70` and both products are positive. Keep a negative but replace e by `513f` and the first shift retains cd exactly. Each control returns its accumulator with NX under RTZ.

### Which inputs fail?

The [new draw](results/normal.tsv) samples each port uniformly from normal **bit patterns**, including both signs. Each row uses one million tuples, repeated in six modes at modifier zero. H, B and S denote binary16, BF16 and binary32. E5M2 and E4M3 have IEEE-style specials. Cells count **wrong output words**. A flag difference alone is excluded.

| Pair | RTZ | RDN | RUP | ROD | RNE | RMM |
|---|---:|---:|---:|---:|---:|---:|
| E5M2 → H | 2,706 | 2,693 | 2,667 | 1,936 | 0 | 0 |
| E4M3 → H | 70 | 66 | 62 | 52 | 0 | 0 |
| E5M2 → B | 137,980 | 137,706 | 137,729 | 88,081 | 0 | 0 |
| E4M3 → B | 105,968 | 105,762 | 105,798 | 54,170 | 0 | 0 |
| H → S | 67,773 | 67,773 | 67,773 | 33,856 | 0 | 0 |
| B → S | 101,752 | 101,752 | 101,752 | 80,312 | 0 | 0 |

Every observed word or flag discrepancy in this draw had two features. The first shift discarded nonzero bits, and the middle and last terms had **opposite signs**. These conditions alone do not predict an error. Here “lost” means the retained magnitude is zero and a sticky bit remains.

| Disjoint paths, in order | Tuples | RTZ wrong words |
|---|---:|---:|
| First shift exact | 3,654,389 | 0 |
| First shift inexact, smaller terms same sign | 1,172,005 | 0 |
| Opposing, middle partly retained | 219,820 | 421 |
| Opposing, middle lost, last partly or fully retained | 11,076 | 4,841 |
| Opposing, both lost | 942,710 | 410,987 |

In the last row, when **e leads**, the datapath moves inward whichever product is subtracted. Subtract first and the borrow is padded with three or more zeros. Subtract last and the borrow is one final internal unit. The other product contributes no retained bits. RTZ therefore misses when the true combined correction increases |e| (309,700 of 309,700) or vanishes (849 of 849). When it decreases |e| there were **0** misses in 308,667. The [driver](tests/streams.hpp) checks that prediction per tuple with integer products.

A product can lead too. It led in 101,413 of 416,249 RTZ failures overall. The frequency depends strongly on exponent spread. Both smaller terms were lost with opposing signs in 273,511 E5M2 → B tuples but just three E4M3 → H tuples. Uniform encodings sample large exponent gaps much more readily than a narrow range around one. These are generator-specific observations, with no estimate of application incidence or universal safety guarantee.

## 2 · What was promised and what was known

**Documentation.** The [tested repository README](https://github.com/pulp-platform/cvfpu/blob/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3/README.md#rounding-modes) says “All IEEE 754-2008 rounding modes are supported” and lists rounding toward zero, negative and positive infinity. That statement is about FPnew generally. The [interface manual](https://github.com/pulp-platform/cvfpu/blob/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3/docs/README.md#roundmode_e---fp-rounding-mode) lists RTZ, RDN, RUP and also ROD (“To odd”), an extension. It describes SDOTP as “Sum of dot product” and gives no nearest-only restriction. [The lane](https://github.com/pulp-platform/cvfpu/blob/35cb37e/src/fpnew_sdotp_multi.sv#L1866-L1889) passes the mode to [the rounder](https://github.com/pulp-platform/cvfpu/blob/35cb37e/src/fpnew_rounding.sv#L81-L95). We found support for selecting these modes, with no explicit SDOTP-specific guarantee of exact-sum rounding for every input.

[MiniFloat-NN and ExSdotp, ARITH 2022, §III-B](https://arxiv.org/pdf/2207.03192#page=4) describes one final normalization and rounding and discusses preserving precision through cancellation. The distinction matters because even a single rounder can receive an inaccurate sum. These are unit tests of a custom operation. They establish no claim about which modes particular processors or applications use.

**Known from ARITH 2023.** [Exact Fused Dot Product Add Operators, §I-B4](https://arith2023.arithsymposium.org/papers/Exact%20Fused%20Dot%20Product%20Add%20Operators.pdf#page=2) identifies exponent sorting with subnormal multiplicands, directed errors and a nearest inexact-flag hazard. §§II–III describe full and compressed sums. [The three-term analysis](https://arith2023.arithsymposium.org/papers/Exact%20Fused%20Dot%20Product%20Add%20Operators.pdf#page=4) warns that cancellation of the two largest terms can expose every bit of the smallest. In our opening example the largest term survives and the two smaller terms compete. [§IV-C](https://arith2023.arithsymposium.org/papers/Exact%20Fused%20Dot%20Product%20Add%20Operators.pdf#page=7) also discusses testing cancellation and multiple sticky bits in the authors’ operators. We claim neither those ideas nor the general risk of discarding small terms.

There is a subtlety in the §I-B4 illustration. For any positive binary16 subnormal y = k·2⁻²⁴, the stated terms sum to 1 + y − 2y = 1 − k·2⁻²⁴. The binary32 spacing **below** one is 2⁻²⁴. Thus rounding upward returns that exact value. The [literal replay](tests/check.cpp) returned `3f800000 − k` with clear flags on the baseline for k = 1 through 1023 in each of six modes. The diagnosis deserves credit independently of that illustration.

**Already disclosed.** On 3 December 2026, dIHlHIb filed [Snitch issue 362](https://github.com/pulp-platform/snitch_cluster/issues/362). Its six RNE rows cover four pairs with subnormal inputs, including a wrong sign. It reports RMM for rows 1–5, gives scaled controls, traces the BF16 case and offers an exact reference lane. The first five rows were reported at three revisions, including the Snitch pin. The sixth was tested only at `35cb37e`. Receipt by individual unit authors is unknown.

**New in this study relative to those disclosures.** Section 1 isolates an all-normal loss of direction even when exponent ordering is correct, traces the two remainders and measures the effect by mode and input class. Three all-normal examples were added to the issue on 27 December 2026. The local repair collision, alignment proof and implementation comparison below also go beyond the issue. We claim no worldwide priority.

**Related verification.** [OddDot, 8 December 2026](https://arxiv.org/abs/2612.14038) verifies vector dot products and sums in Lean using round-to-odd arithmetic and bit extraction. Our theorem concerns a fixed two-product sum plus an accumulator. ROD is one possible final rounding decision.

### Public record checked 26–27 December 2026

- The [13 September](https://github.com/pulp-platform/cvfpu/commit/854a798) and [14 September 2021](https://github.com/pulp-platform/cvfpu/commit/3674e99) changes include sign handling at exact zero. Our smallest sign example has nonzero exact and rounded values.
- The [open issues list](https://github.com/pulp-platform/snitch_cluster/issues) still contained #362 with no linked fix visible. The [main lockfile](https://github.com/pulp-platform/snitch_cluster/blob/main/Bender.lock) still names `1c20ab0`.
- [PULP v0.4.0](https://github.com/pulp-platform/cvfpu/releases/tag/pulp-v0.4.0), 23 December, includes [PR 40](https://github.com/pulp-platform/cvfpu/pull/40) for directed and odd rounding in the separate **MXDOTP** accumulator bypass and [conversion changes](https://github.com/pulp-platform/cvfpu/pull/39). The [release SDOTP](https://github.com/pulp-platform/cvfpu/blob/fa27d31a05268174dd02418dbce8e62ddd7d5efd/src/fpnew_sdotp_multi.sv), classifier, package and rounder matched the four tested files after whitespace removal. So did the available [pulp branch view](https://github.com/pulp-platform/cvfpu/blob/pulp/src/fpnew_sdotp_multi.sv). Public views can lag. We did not rebuild an independently fetched branch tip.
- No matching fix appeared in the [PULP](https://github.com/pulp-platform/cvfpu/pulls) or [Snitch](https://github.com/pulp-platform/snitch_cluster/pulls) open pull lists. The related [OpenHW issue 218](https://github.com/openhwfoundation/cvfpu/issues/218) and [PR 220](https://github.com/openhwfoundation/cvfpu/pull/220), 13–14 December, concern a single FMA in another tree.

## 3 · Subnormal inputs can change nearest-mode values

Both nearest-even (RNE) and nearest with ties away (RMM) give these discrepancies. All rows use modifier zero.

| Pair | a b c d | e | Exact rounded | Baseline |
|---|---|---|---|---|
| E5M2 → H | 07 16 20 81 | 0000 | 0001/03 | 8001/03 |
| E5M2 → H | f5 01 15 01 | 07ff | b500/01 | b4ff/01 |
| E5M2 → B | 81 d8 9d 01 | b67a | 3b00/01 | 3aff/01 |
| E4M3 → B | 81 70 01 01 | 3abf | be7f/01 | be7e/01 |
| B → S | 0754 23e2 8002 52b1 | 84800004 | 90b10001/01 | 90b10000/01 |

In row one the smaller product wins the exponent comparison, 8 + 1 versus 1 + 5. The exact sum is +5/8 of a minimum subnormal. In row two the exact sum is −5/16 + 32757·2⁻²⁸. The halfway point toward the next less negative H number is −5/16 + 32768·2⁻²⁸. The 11-tick margin decides the answer without a tie rule.

The baseline [orders by adjusted exponent fields](https://github.com/pulp-platform/cvfpu/blob/35cb37e/src/fpnew_sdotp_multi.sv#L614-L637). A subnormal can leave leading zeros in the winning slot. The first alignment [reduces a discarded field to one bit](https://github.com/pulp-platform/cvfpu/blob/35cb37e/src/fpnew_sdotp_multi.sv#L1155-L1162). The second subtraction [controls a borrow from its own discarded bits](https://github.com/pulp-platform/cvfpu/blob/35cb37e/src/fpnew_sdotp_multi.sv#L1442-L1443). If the first cut was too high, the borrow can affect the guard position. In row two, multiplying b, d and e by 16 gives `f5 0c 15 0c 17ff`. The observed guard/sticky pair changes from 01 to 11 and the result becomes the correctly scaled `c500/01`. [Traces](results/examples.txt) include analogous controls. These cases leave E4M3 → H and H → S undecided for nearest-mode value errors.

## 4 · Why the experimental repair fails

The [local edit](tests/prepare.py) normalizes subnormal factors, adjusts ordering and zero keys, compares aligned magnitudes for sign, retains a bypass remainder and widens the second shift difference. It repairs the nearest examples in §3. It still returns `613e/01` in the opening RTZ example. On [624 previously selected inputs](tests/regressions.txt) the original matches the exact answer and the edit fails. In 146 cases the word changes (65 downward, 81 upward). The other 478 lose status information only. This is a replay of known failures, separate from fresh trials.

For E4M3 → H, upward rounding, `d0 d5 86 01 01cd` yields 104 + 77·2⁻²⁴. The baseline returns `5681/01`, the trial `5680/00`. To see why a better final rounder alone cannot suffice, set the factors to `d0 d5 85 01`. The products are 104 and −320·2⁻²⁴. Let e run over three consecutive subnormals.

| e | Offset from 104 in 2⁻²⁴ units | Required upward | First discarded field | Trial output |
|---|---:|---|---|---|
| 013f | −1 | 5680/01 | 3f0 | 5680/01 |
| 0140 | 0 | 5680/00 | 400 | 5680/01 |
| 0141 | +1 | 5681/01 | 410 | 5680/01 |

The trial’s final sign, magnitude and guard/sticky inputs are identical, `0, 567f, 11₂`. The distinct first remainders have been reduced to the same nonzero indication. A deterministic function of those final inputs and the mode must give one answer for all three.

### A control using only normal operands

Subnormal normalization also leaves a separate problem untouched. Set the operands to **x, x, x, −x, e**. The products cancel, so the result must be e with no flags, in every rounding mode. Use x = 2⁻⁶ and e = 2¹⁵ for all four FP8 pairs, or x = 1 and e = 2⁶⁵ for the two larger pairs. All five inputs are normal.

On [all six replays](results/examples.txt), both the baseline and the trial present guard and sticky bits of 11₂ for a magnitude one code below e. Nearest-even restores e but raises inexact. Downward rounding returns its predecessor with inexact. For H → S the words are `3c00 3c00 3c00 bc00 60000000` and the downward result is `5fffffff/01` instead of `60000000/00`. Both candidates return the exact answer. This control distinguishes the known risk of compressing small terms from the subnormal ordering issue in §3.

## 5 · A different alignment

Let p be destination precision including the hidden bit. Normalize the two exact products and the accumulator, then sort by true absolute magnitude h ≥ m ≥ l, keeping signs. Each input needs at most p significant bits in these pairs. For three nonzero terms, write H and M for the leading exponents of h and m.

- When H − M ≤ 1, or the gap is two with opposite signs, add the leading pair exactly on a p+1 or p+2 column grid, respectively. Compare its magnitude with l again. Full cancellation can expose l.
- Otherwise combine the lower pair at p columns relative to m. Keep a floor magnitude and a nonzero-remainder bit. On subtraction, any positive discarded fraction requires borrowing a unit. The last step only coarsens an inexact partial.

A window at cut u represents the absolute sum divided by 2ᵘ, rounded down, with its remainder reduced to a Boolean and its sign retained separately. [Alignment.lean](lean/Alignment.lean) proves that the final head fits p+2 bits. If its remainder is nonzero, the head is at least 2ᵖ, so the guard is present. An exact short head can instead be shifted left. This bounds the retained magnitude. The implementation also uses carry and diagnostic bits.

[The top theorem](lean/SpecialChecks.lean), `six_all_formats`, covers every in-range five-word input in six pairs and all six deterministic modes. It compares the abstract lane with [raw classification and dispatch](lean/SpecialDispatch.lean), [exact signed summation](lean/FiniteInputs.lean) and [decoded neighbour selection](lean/Neighbours.lean). The specification and lane share format constants and conventions. This edition extends the proof to jamming an inexact result to an odd low bit. The modifier can be modeled by toggling both first-factor signs. Its physical wiring is outside Lean.

[ABC](results/equivalence.tsv) found the successor equivalent on **all** FP8 input bits, modifier and mode bits to a [wider recurrence](tests/window_spec.sv) using adjacent swaps, 32-bit heads, 16-bit exponents and reconstructed shift remainders. It checks both result and flags. The recurrence shares the algorithm. Its correspondence to Lean is a manual translation, leaving a gap in any end-to-end proof. The larger pairs and compressed lane have simulation evidence only.

## 6 · Simulation evidence

An [integer oracle](tests/integer.hpp) sums three signed terms in units of 2⁻²⁷⁰ and rounds by quotient and remainder. A [separate oracle](tests/neighbours.hpp) searches destination encodings and compares distances. Both include the overflow neighbour. We use after-rounding tininess at unrestricted exponent and an explicit [special-value and six-mode contract](REPRODUCE.md).

In **126,422,016 trials**, both replacements agreed with both references on words and all five flags. Each trial fixes a tuple, modifier and mode. The first population uses a fresh [seed](tests/streams.hpp) and modifier zero. The following four [populations](results/sim.tsv) and the [witness sweeps](results/near.txt) use both modifiers. A PULP difference counts a trial once even if both word and flags differ.

| Population | Trials | PULP differences, any mode | Of which flags only | RNE wrong words |
|---|---:|---:|---:|---:|
| [New all-normal draw](results/normal.tsv) | 36,000,000 | 1,509,830 | 3,641 | 0 |
| Unrestricted uniform words | 36,000,000 | 1,319,401 | 2,709 | 0 |
| Sign and class combinations | 17,915,904 | 3,392 | 1,104 | 16 |
| Midpoints, cancellation and tiny terms | 14,486,016 | 178,564 | 9,449 | 1,201 |
| Encoding sweeps | 18,874,368 | 1,254,396 | 390,836 | 0 |
| Witness neighbourhoods | 3,145,728 | 105,190 | 88 | 6,620 |

The unrestricted, class, hard and encoding populations together produced 1,217 RNE word differences, **all zero signs**. In these four populations the local edit broke 13,290 previously correct trials and had 86 nearest word differences across RNE and RMM. For B → S, `0001 0001 0001 8001 80000000` cancels exactly. RNE requires `00000000/00`. Both baseline and edit yield `80000000/03`. In the new normal draw the edit had the same wrong-word counts as PULP in every mode and pair.

In the last population each normal-result witness in §3 anchors a complete 16-bit sweep of one factor or factor pair. All 6,620 RNE differences have normal expected results. Counts by table order, excluding the sign example, are 734, 108, 2 and 5,776. Even `f5 01 01 01 07ff` reproduces the H error. The focused trials include their seeds and can repeat inputs.

## 7 · Combinational cost

All three tops have the same scalar inputs and outputs and no registers. Each used the same single-thread slang frontend, flattened synthesis, ABC mapping and Nangate45 typical library. Entries give mapped cell area in µm² and estimated delay in ps, rounded to integers.

| Pair | PULP control | Compressed | Two-stage successor |
|---|---:|---:|---:|
| E5M2 → H | 2686 / 5897 | 2698 / 5455 | 2731 / 6734 |
| E4M3 → H | 2439 / 5771 | 2619 / 5108 | 2758 / 6284 |
| E5M2 → B | 2175 / 5246 | 2555 / 4547 | 2346 / 5702 |
| E4M3 → B | 2130 / 5017 | 2674 / 4714 | 2539 / 6157 |
| H → S | 6569 / 9340 | 7504 / 9714 | 7024 / 10714 |
| B → S | 6391 / 12418 | 6874 / 9185 | 5999 / 11098 |

[Unrounded maps](results/mapping.tsv) put the normalized three-zone design 0.45–25.56% above the control’s area. Delay fell 6.04–26.04% on five pairs and rose 4.00% for H → S. The control uses a replacement leading-zero encoder. The mapping is sensitive to such choices. There is no clock constraint, routing, wire-load model, power measurement or equal-throughput comparison. These data do not support a general cost advantage.

[Reproduction and limits](REPRODUCE.md) · [Source inventory](SOURCES.md)
