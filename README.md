# Quantum Waves Spread Like Heat in Weakly Disordered Crystals, with No Time Limit

Lean 4 proofs of the main theorems of the paper with this title by Dave Goel (version 4, [doi:10.5281/zenodo.25549029](https://doi.org/10.5281/zenodo.25549029)). No result of another author is assumed.

Let $`d \ge 3`$. The Anderson Hamiltonian $`H = H_0 + \lambda V_\omega`$ acts on $`\ell^2(\mathbb{Z}^d)`$. Here $`H_0`$ is the nearest-neighbour operator, and $`V_\omega`$ is a potential with independent values at the sites, uniform on $`[-1,1]`$. The number $`\lambda > 0`$ is the strength of the disorder. A quantum particle starts near the origin, with energies in a fixed band $`I_d`$ next to the bottom of the spectrum of $`H_0`$: its first state is $`F(H)e_0`$, where the filter $`F \ne 0`$ is a smooth function with compact support in $`I_d`$. In dimension three the band depends on a constant $`\varepsilon_0 \in (0, 1/100)`$, and the theorems hold for every such constant. They say how far the particle is from the origin after a long time $`T`$.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and two theorems. It imports Mathlib only. The library in `lean/AndersonDiffusion/` proves the theorems, and `lean/RegistrySolution.lean` makes them visible.

1. **Theorem 1.1, small disorder** (`theorem_1_1`). Let $`\lambda_n > 0`$ and $`\lambda_n \to 0`$, and take any times with $`T_n\lambda_n^2 \to \infty`$. There is no upper limit on the times. Then the law of the position at the time $`T_n`$, in units of $`\sqrt{T_n}/\lambda_n`$, converges to an explicit mixture of Gaussian laws. For every bounded continuous real function the integrals converge in mean and in probability over the disorder. There is no average over the time.
2. **Theorem 1.2 and Corollary 6.1, fixed disorder** (`theorem_1_2_corollary_6_1`). There is a threshold $`\lambda_* > 0`$ such that all of the following holds for every fixed $`\lambda \in (0, \lambda_*)`$. The position laws in (1) and (2) are averages over the disorder.
   - **(1)** For every filter and for long times $`T`$, the averages of the position law over the time, both the exponential (Abel) and the uniform (Cesàro) ones, have only a small part of their mass at distances much smaller or much larger than $`\sqrt{T}`$. These are the limits (1.8) and (1.9) of the paper.
   - **(2)** For every filter, the position laws at fixed times $`T`$ are tight on the scale $`\sqrt{T}`$. For all large $`T`$ a fixed positive fraction of the mass is at distances between $`c_1\sqrt{T}`$ and $`C_1\sqrt{T}`$, and the mean-square displacement is at least a constant times $`T`$.
   - **(3)** In every direction the Kubo–Greenwood conductivity at the width $`\eta`$ is at least $`c\lambda^{-2}`$ on the whole band, for all small $`\eta > 0`$. The constant $`c > 0`$ depends only on $`d`$ and on the band. The Drude weight is zero on the band.
   - **Corollary 6.1.** For a particle that starts at the origin, with no filter, the mean-square displacement, averaged over the disorder, is at least a constant times $`T`$ for all large $`T`$.

## What the proofs use

The paper builds on a preprint of 2026 in [openai/math](https://github.com/openai/math) on the almost surely absolutely continuous spectrum of this model in the band at small disorder, and on the multiscale construction behind it. Both are proved in this package, in files of two public libraries: [anderson-ac-lean4](https://github.com/cadamcat/anderson-ac-lean4) by Yao Xu, and the archive for Theorem III in [quantum-escape](https://github.com/bruc314/quantum-escape) by Bruce A. Bassett. The files were changed, so that the construction runs for every small damping, as Proposition 2.1 of the paper needs it. The coarea formula comes from the public library [differential-geometry](https://github.com/qinz1yang/differential-geometry).

In one place the package uses another result than the paper. Corollary 6.1 is deduced here from Bassett's Theorem III, which is proved in the package. The paper deduces it from its own Theorem 1.2(2).

The library consists of 119 files written for this paper, in `lean/AndersonDiffusion`, and of 1,043 files in the folders `lean/AndersonAC`, `lean/QuantumEscape`, `lean/DifferentialGeometry` and `lean/OAI`. All of these but six come from the public libraries.

The guide in the [`lean` folder](lean/README.md) explains the definitions, the structure of the proofs and where they take another route than the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`. The folders `lean/AndersonAC/`, `lean/QuantumEscape/`, `lean/DifferentialGeometry/` and `lean/OAI/` hold files of public libraries under the same license; see `NOTICE`.
