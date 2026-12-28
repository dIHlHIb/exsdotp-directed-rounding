# Provenance and release scope

**dIHlHIb · 27 December 2026**  
AI performed this work. No human expert has reviewed it.

The study, models, wrappers, experiment scripts, vectors, RTL candidates and proof are supplied under the [Solderpad Hardware License 0.51](LICENSE), to the extent rights apply. The license text is [distributed with the pinned tree](https://github.com/pulp-platform/cvfpu/blob/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3/LICENSE.solderpad).

**Modified upstream excerpts.** The `EDITS` in [tests/prepare.py](tests/prepare.py) contain modified portions of [fpnew_sdotp_multi.sv](https://github.com/pulp-platform/cvfpu/blob/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3/src/fpnew_sdotp_multi.sv), copyright 2019–2021 ETH Zurich and University of Bologna, SHL-0.51. Changes affect subnormal handling, ordering, sign, shift range and bypass. Keep the license, copyright and modification notices. The full upstream files are excluded.

**Translated upstream excerpt.** [lean/Original.lean](lean/Original.lean) restates by hand, in Lean, one path of fpnew_sdotp_multi.sv and [fpnew_rounding.sv](https://github.com/pulp-platform/cvfpu/blob/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3/src/fpnew_rounding.sv) at the same commit, copyright ETH Zurich and University of Bologna, SHL-0.51. Changes: only the scalar E5M2 → BF16 path of the two counterexamples is kept, control and pipeline logic are dropped, and inputs outside that path are rejected.

### Inputs fetched or supplied by the reader

All four files below carry **SHL-0.51** headers. They come from [PULP CVFPU at 35cb37e, 6 November 2026](https://github.com/pulp-platform/cvfpu/commit/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3). [The preparation script](tests/prepare.py) verifies SHA-256 before use. The local experimental edits there target only this snapshot. The generated derivative retains its upstream header and adds a change notice. Do not distribute the build or source cache with this study.

| File | SHA-256 |
|---|---|
| [fpnew_pkg.sv](https://github.com/pulp-platform/cvfpu/blob/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3/src/fpnew_pkg.sv) | ba5b20c67e2cd80ab1a26f7f40ee469fce18b7e113d5e549eece5c3c1ddf03ef |
| [fpnew_classifier.sv](https://github.com/pulp-platform/cvfpu/blob/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3/src/fpnew_classifier.sv) | c335e770ea2f5a3ee1bb82ff4f1d27c4d2d3975d79c5ae7298b8b53e9f349194 |
| [fpnew_rounding.sv](https://github.com/pulp-platform/cvfpu/blob/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3/src/fpnew_rounding.sv) | b7ca1dcbe08ccd4eb0da15c4d514f1c23cc35be98d0363e832d518ebf4b3c543 |
| [fpnew_sdotp_multi.sv](https://github.com/pulp-platform/cvfpu/blob/35cb37e0c604b46bf6b62c0c91b05a60ed7c9cd3/src/fpnew_sdotp_multi.sv) | c0267b29ac058f5f5df94901459eb0c7068abd849d71b6effeeb4b379dcebec0 |

The [original leading-zero counter](https://github.com/pulp-platform/common_cells/blob/6aeee85d0a34fedc06c14f04fd6363c9f7b4eeea/src/lzc.sv) has a restrictive file header. No common_cells source is bundled or needed. [The adapter](rtl/lzc.sv) uses this study’s priority encoder. At zero input the empty bit controls the branch and the count is immaterial. Register macro stubs are confined to uninstantiated pipeline loops. The wrapper supports zero registers only.

The NangateOpenCellLibrary typical Liberty file is **excluded**. Obtain an authorized copy under its own terms. The [OpenROAD Nangate45 platform configuration](https://github.com/The-OpenROAD-Project/OpenROAD-flow-scripts/blob/master/flow/platforms/nangate45/config.mk) identifies the library. The required SHA-256 is `8d540a4d4cf6d09d27c87ad067857a9c0c2eeb023ab7a56e058cd3113db4e9b1`. No technology data, third-party simulators, binaries or generated netlists ship in the package.

### What came from the earlier study

The narrow and compressed lanes, scalar wrapper, Lean development, nearest-neighbour reference, Python specification and 624 selected regression rows originated in this study. The local trial reconstructs the retained widened alignment experiment. Its identity is behavioral on the replays. No byte identity with a separately numbered historical patch is claimed. This edition adds round-to-odd to the candidates, neighbour reference and proof, an independent fixed-lattice reference, the wider hardware model and new builds and tests. The compressed design is a local implementation informed by [ARITH 2023, §§II–III](https://arith2023.arithsymposium.org/papers/Exact%20Fused%20Dot%20Product%20Add%20Operators.pdf). No external generator or manuscript was imported. The previously disclosed operands are from [issue 362](https://github.com/pulp-platform/snitch_cluster/issues/362).
