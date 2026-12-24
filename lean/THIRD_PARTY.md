# Files from public libraries

Four folders hold files of public Lean libraries. All of them are licensed under the Apache License 2.0 (`LICENSE`). The copyright notices in the files are kept, and `NOTICE` in the main folder repeats them.

| Folder | Files | Source |
| --- | --- | --- |
| `QuantumEscape/` | 145 | 140 from the Lean archive for Theorem III in [quantum-escape](https://github.com/bruc314/quantum-escape) by Bruce A. Bassett, commit `99604e11704ee68f455920656a2adb4712557007`, and five written for this paper |
| `AndersonAC/` | 853 | 852 from [anderson-ac-lean4](https://github.com/cadamcat/anderson-ac-lean4) by Yao Xu, commit `27247591f6ccabad193e530c2babcffe4fc7fd96`, and one written for this paper |
| `OAI/` | 1 | [openai/math](https://github.com/openai/math), commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a` |
| `DifferentialGeometry/` | 44 | [differential-geometry](https://github.com/qinz1yang/differential-geometry), version 1.0.0, commit `260d78bde1734eea2c25ed8b015c254d680f481f` |

## What the libraries prove

- **`AndersonAC/`** proves the theorem of the preprint *Absolutely Continuous Spectrum for Weak-Disorder Anderson Models in Dimensions at Least Three* in openai/math, commit `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. In Lean this is `AndersonAC.Blueprint.paperTheorem_blueprint`. The library contains the multiscale construction of that preprint.
- **`QuantumEscape/`** proves Theorem III of Bruce A. Bassett, *What Does It Mean for a Quantum Particle to Escape?* ([Hexagon 2612.05921](https://hexagonmath.org/2612.05921v1)). In Lean this is `IV.Time.Limit.exact_theorem_IV`. It runs the construction of `AndersonAC/`.
- **`OAI/`** has the operators and the probability law of the Anderson model.
- **`DifferentialGeometry/`** proves the general coarea formula.

## What was changed

Every changed file says so in its first line.

- **The damping.** In the two sources the construction runs at the dampings `η = u/4^m`, where `u ∈ (1/4, 1]` is fixed by the disorder strength. Here it runs at `η = κu/4^m` with a ratio `κ ∈ [1/3, 4/3]`, and `m` may be any number from `n₀ + 1` on. So every `η ≤ λ²/9` occurs (`IV.every_eta`). The new file `AndersonAC/Ratio.lean` introduces `κ`, and definitions and proofs in both folders were changed for it. The case `κ = 1` is the old one.
- **New conclusions about the construction.** `QuantumEscape/H1Reference_v001.lean` and `QuantumEscape/EveryDamping_v001.lean` prove the comparison with the explicit reference form, which is Lemma 3.2(1) of the paper, and collect the facts for every damping (`IV.exact_every_damping`).
- **The Lean version.** The sources use Lean 4.37.0 (`QuantumEscape/`), 4.34.1 (`AndersonAC/`) and 4.36.0 (`DifferentialGeometry/`). Where it was necessary, the files were adapted to Lean 4.35.0 and Mathlib v4.35.0. For this, two files with general facts were added, `QuantumEscape/IVCosine_v001.lean` and `QuantumEscape/IVInstances_v001.lean`, and `QuantumEscape/UnitRatio_v001.lean` states the case `κ = 1`.
- **Names and comments.** The files of `QuantumEscape/` stood in the main folder of their archive, so the lines with imports have new names. Commands that only print a report were removed, and a few words in comments were changed.
- **`DifferentialGeometry/`.** 20 of the 44 files were changed, only for the Lean version.
- **`OAI/`.** The one file is as in Bassett's archive.

Files that no proof of the main theorem needs were left out.

## Further credits

- 696 of the files in `AndersonAC/` were first adapted by Bruce A. Bassett for the archive named above. The others come directly from Yao Xu's library.
- `AndersonAC/Spectral/` contains six files that Yao Xu took from [LeanPool](https://github.com/LeanPool/lean-pool), commit `e41941e04db5ee7cce773e64203765566b04a416`: copyright (c) 2026 Kitware, Inc., author Jon Crall. One of them, `ProjValMeasure/Basic.lean`, goes back to [Spectra](https://github.com/adambornemann-glitch/Spectra), commit `8dbaaf6728d1342ae16acf79fd7eef7c59b37e63`: copyright (c) 2026 Spectra Formalization Project, author Adam Bornemann.
- `AndersonAC/BoundaryFinite/Nevanlinna.lean` was ported by Yao Xu from [Tau Ceti](https://github.com/TauCetiProject/TauCeti), commit `1892f4f4d83ca0f67f88a6add28b2cea82747f32`: copyright (c) 2026 The Tau Ceti contributors.
- `AndersonAC/S3/PolarIntegration.lean` has a proof that is adapted from openai/math.
- The authors of differential-geometry are Yuan Liao, Ziyang Qin, Jui-Hui Chung, Ayush Khaitan, Zhengyang Zhang, Hongzhou Lin, Zijian Zhang, Ligeng Zhu, Peng Lu and Bennett Chow. 31 of the 44 files name Zhengyang Zhang as the author.
- `DifferentialGeometry/Analysis/Calculus/Sard.lean` and `DifferentialGeometry/External/TauCeti/Analysis/Calculus/Sard/EqualDimension.lean` derive from Tau Ceti, commit `3358033ba2fd35f321356dceaf2372a0fd6c0bfd`: copyright (c) 2026 Joseph Tooby-Smith.
- [Mathlib](https://github.com/leanprover-community/mathlib4) v4.35.0 is a dependency. None of its files is copied here.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
