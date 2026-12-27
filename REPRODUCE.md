# Reproducing the runs

From the unpacked directory, use `./run` for a new build and the smoke tests. It runs serially and fails on any candidate discrepancy, any oracle disagreement or a missing pinned failure. No installation is performed. The first run reads four files from public GitHub. For offline use, place the exact four files in `src/` beforehand, using the [inventory](SOURCES.md). No checkout or credentials are required. The archived runs used local copies checked against these digests. The online fetch path has not been exercised in this environment.

### Tool versions

- Python 3.14.8, standard library. `./run exact` requires only Python and the included rows.
- [YoWASP Yosys](https://pypi.org/project/yowasp-yosys/0.71.0.0.post1285/) 0.71.0.0.post1285, commit b4c586fd3, including `read_slang`. The default command is `yowasp-yosys`. The `FRONT` environment variable can specify the command instead.
- Native [Yosys](https://github.com/YosysHQ/yosys) 0.72+post ce77108c5 with `yosys-config`, CXXRTL headers and `yosys-abc` (ABC 1.01, 15 December 2026). Use the native binary for CXXRTL and equivalence. Synthesis uses the YoWASP frontend and its synthesis passes followed by native ABC.
- Apple Clang 21.0.0, C++20 with `unsigned __int128`, `_BitInt(576)` and `-Xclang -fexperimental-max-bitint-width=1024`. Override `CXX` with a compatible compiler. These builds ran on arm64 macOS.
- [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0) with Std. Put `lean` on the command search path or set `LEAN` to its executable. The proof uses no third-party packages.

### Commands

| Command | Result |
|---|---|
| `./run exact` | Recompute the 17 pinned examples, 624 regressions and 34 printed traces with [Python integers](tests/exact.py) |
| `./run trace` | Expose both discarded fields, the borrow, the rounding input and two controls for the RTZ example |
| `./run normal e5_b` | Six modes on one million all-normal tuples, broken down by the two shifts |
| `./run smoke e5_h` | Compile and run one pair, including the nearest-even sign error |
| `./run study e5_h` | Smoke, uniform, classes, hard and encoding sweeps for that pair |
| `./run near` | Four focused 16-bit sweeps around the nearest-mode witnesses with normal results |
| `./run proof` | Rebuild all 18 modules in dependency order with warnings treated as errors and print axiom dependencies |
| `./run equiv e4_b` | Exhaustive two-state successor versus wider recurrence comparison |
| `./run tiny` | All 50,331,648 trials on the supplemental reduced instance |
| `./run map h_s` | Map all three lanes for H → S using a separately supplied `nangate.lib` |
| `./run map h_s --kind zone` | Map one lane only |
| `./run build b_s` | Print the compiled checker location for individual calls |

Use `e5_h e4_h e5_b e4_b h_s b_s` as individual pair keys. Here `e5 e4 h b s` stand for E5M2, E4M3, binary16, BF16 and binary32. Omit the pair to run all applicable pairs. Each build gets its own directory under `.build/`. The default tests perform a new build even when earlier results are present. A first YoWASP run may spend additional time compiling its runtime. To check one input after a build, run the printed executable with arguments such as `b_s vec 0754 23e2 8002 52b1 84800004 0 0` in the same directory. Keep the pair key consistent with the build. The arguments after `vec` are hexadecimal a, b, c, d, e, modifier and mode.

### Regenerating the directed-mode finding

Use `./run trace` to reproduce [trace.txt](results/trace.txt). The first block prints both exponent gaps, the actual shifts, the retained magnitudes, the discarded fields, the two carry-ins and the sums. The gaps, shifts and exponent keys are decimal. Words, fields and sums are hexadecimal. The sticky bits are read from the baseline signals. The command also prints all remaining modes and two RTZ controls. The [pinned tests](tests/witnesses.txt) include the even-accumulator ROD example and three more all-normal examples of directed or odd rounding.

Use `./run normal > normal.tsv` for the full [normal draw](results/normal.tsv), or give a pair key to rebuild one block at a time. This table is tab-separated, with one header. Each pair starts a separate MT19937-64 at `0x83e19c740b62fad5 + (SE<<24) + (SM<<16) + (DE<<8) + DM`. E and M count exponent and fraction bits for the source S and destination D. For each port in order a through e, mask a new output to the word width and retry that port if the exponent is zero or all ones. This samples uniform normal encodings, with independent signs, fractions and legal normal exponent fields. Repeat each of one million accepted tuples at modifier zero in modes 0–5. The new seed is independent of the earlier raw-word suite. The test makes no attempt to model a workload.

- The six **all** rows per pair are the only totals. `base_words` counts wrong words. `base_status_only` counts correct words with different flags. Add them for the any-difference count. `words_e_max` and `words_first_sub` are overlapping subsets of wrong words where e occupies the top slot or the first adder subtracts, respectively. `trial_words` counts local-patch word failures. PASS requires both exact oracles and both candidate RTL outputs to agree on every result and flag and the diagnostic checks to pass. The test counts PULP discrepancies.
- Each mode is partitioned by baseline signals from [probe.sv](tests/probe.sv). `no_loss` means the first discarded field is zero. `same_sign` means it is nonzero and the two lower terms share a sign. The remaining rows have opposite lower signs. `partial` retains some middle bits, `middle_lost` retains only some or all of the last magnitude, and `both_lost` retains neither. Here “lower” refers to the unit’s sorting keys.
- `e_grow`, `e_cancel` and `e_shrink` are subsets of `both_lost` where e leads. Do not add them to the partition. The integer direction test classifies the product sum relative to the sign of e. It also checks that RTZ mismatches exactly the first two groups on this draw.

### Comparison contract

Both products are negated when the modifier is one. Modes 0–5 are RNE, RTZ, RDN, RUP, RMM and ROD. ROD truncates and sets the retained low bit on inexact results, saturating on overflow. RSR requires separate stochastic hardware, disabled here. DYN is a selector. Neither has a deterministic output specification in this experiment.

On exact zero, retain a unanimous sign of three zero terms. Otherwise exact zero is negative only in RDN. On nonzero exact sums rounded to zero retain the exact sign. Signaling NaN or zero times infinity gives canonical NaN with NV. A quiet NaN takes priority over a pure infinity-sign conflict. In the absence of NaNs that conflict raises NV. Other infinities retain their signs. This is an explicit dot-product policy. The included Python specification aligns its quiet-NaN priority with the lane. NaN payload preservation is outside scope.

Underflow requires stored inexactness and tininess after rounding to destination precision with no exponent limit. The tests include two BF16 products subtracted from the S minimum normal. Both yield `00800000`, with flags 03 or 01. The control tests the stored exponent and gives 01 on both. Differences from this convention count in status totals. A mismatch count alone does not locate a cause.

### Reading the evidence

The [smoke inputs](tests/witnesses.txt) have pair, a–e, modifier, mode, exact word and flags, then baseline word and flags. [Regressions](tests/regressions.txt) use the same order with the trial in the final two columns and a correct baseline. The [printed examples](results/examples.txt) use hexadecimal words and flags. The `rs` value is the baseline guard/sticky field as a decimal integer. `lost` is the trial’s first discarded field in hex. `pre` gives its pre-round sign, hex magnitude and decimal guard/sticky field. Interpret these taps on finite, non-bypassed examples. The finite successor diagnostic checks selected carries, borrows, leading-pair loss, negative final shifts and zero head with nonzero tail.

The two [C++](tests/neighbours.hpp) [oracles](tests/integer.hpp) use different decoders, scales and rounding procedures. At a common scale of 2⁻²⁷⁰, the least possible product is 2⁻²⁶⁶ and each product is below 2²⁵⁶ in magnitude, leaving ample room in 576 signed bits. The neighbour search uses its own finer-than-quarter-ulp or quarter-ulp lattice at minimum normal and 128-bit arithmetic only when the full range fits. The experimental integer-width flag is a compiler dependency.

[Simulation rows](results/sim.tsv) give the order of the counters on each printed PASS line. `base_diffs` and `trial_diffs` include any differing word or flag. `newly_wrong` counts base-correct, trial-wrong occurrences, with `newly_wrong_word` its word-changing subset. `trial_nearest_words` combines both nearest modes. Only the final PASS token and the smoke runs are omitted in the table. [Focused rows](results/near.txt) follow the same convention. Counts include repeated inputs.

For the following five populations the [driver](tests/streams.hpp) starts a fresh MT19937-64 per suite and pair, seeded by `0x2d673ac5b10e4981 + (SE<<24) + (SM<<16) + (DE<<8) + DM`, where M counts fraction bits. All five populations cross each tuple with both modifiers and all six modes.

- Random draws 500,000 raw quintuplets per pair with no filtering.
- Classes crosses both signs of zero, minimum subnormal, one, infinity, quiet NaN and signaling NaN at each of five ports.
- Hard uses 200,000 trials before crossing controls per pair. It varies subnormal factors, terms near half an ulp, close leading cancellations, opposed small terms and tiny products. E4M3 → H adds the seven negative subnormals times the smallest subnormal crossed with all 1,024 nonnegative subnormal-or-zero accumulators beside 104.
- Sweep enumerates all FP8 ordered factor pairs in each product position and in opposite products. It also varies all 65,536 accumulator words in two contexts. For 16-bit sources it varies every encoding in two positions with fixed companions.
- Near varies the entire c,d field for each FP8 witness and all a encodings for the first B → S normal witness. Other inputs stay fixed.

### Checks beyond the generated trials

[Lean’s transcript](results/proof.txt) prints the axioms for the main theorems. The principal dependencies are propext, Classical.choice and Quot.sound. See [Packer](lean/Packer.lean) for odd rounding, [Neighbours](lean/Neighbours.lean) for decoded endpoints and [SpecialChecks](lean/SpecialChecks.lean) for the conjunction over formats. The five-mode lists in selected boundary examples remain historical checks. The quantified theorem covers the enlarged six-constructor Mode type.

[ABC equivalence](tests/equivalence.py) compares independently elaborated, flattened, combinational BLIF networks by named ports with 52 unconstrained input bits and 21 output bits per FP8 pair. No case splits or floating-point exclusions are used. The [hashes](results/equivalence.tsv) identify the networks for these versions. This is a solver verdict without a proof certificate. The reference orders magnitudes by three adjacent swaps. It represents a term by a magnitude, sign, omitted-fraction predicate and signed exponent anchor. ABC compares the recurrence with the RTL. Its translation from Lean was done by hand and remains unproved. The two invalid or disabled mode encodings have no arithmetic claim. An additional H → S attempt was stopped at the run budget. No larger-pair equivalence result is claimed.

[Small-instance enumeration](results/tiny.txt) checks every 4-bit E2M1 factor, every 6-bit E2M3 accumulator, both modifiers and all deterministic modes against both exact C++ specifications. This IEEE-style instance reserves the all-ones exponent for specials. It has no signaling source NaN with only one fraction bit. It is supplemental to the six target pairs and exercises the successor alone.

### Mapping

Supply the [specified library](SOURCES.md) for this optional run. [The script](tests/run.py) applies the same settings to `base_top`, `exact_top` with **ZONES=1, FRONT=0** and `exdot_opt_top`. The last discards the diagnostic output. Other branches in the experimental compressed source are outside the comparison. In particular, avoid FRONT=2, an earlier raw-exponent experiment with a recorded rounding failure. The selected design normalizes all three terms, sorts by leading exponent and compresses the gaps before a single multi-operand sum. It shares the final rounding block with the narrow design.

All tops have zero registers, fixed formats, identical scalar data and control widths and the same unconstrained inputs. Unsupported mode encodings may be optimized differently. The comparison includes no added loading or delay target. The script runs flattened synthesis, full optimization, technology mapping and fast optimization. It rejects residual logic blocks or latches in the BLIF. ABC runs `strash`, `dch -f`, `map`, `topo`, `stime -p`, `print_stats` and `print_gates`. It checks for a combinational map with equal area and timing gate counts. [Results](results/mapping.tsv) use the TOTAL area and cell-only delay, typical 1.10 V and 25 °C. These estimates are specific to this mapping flow.
