# What to read

## The short way

1. `AndersonDiffusion/Paper/Main.lean` holds the two compared theorems.
2. `AndersonDiffusion/Defs/Main.lean` holds every definition that these theorems use.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED`, `OTHER FORM` or `NOT FORMALIZED`) and a note on its form.

`AndersonDiffusion/Paper/Statements.lean` holds many of the smaller results of the paper, each under its number. The other folders of `AndersonDiffusion/` hold the proofs. All numbers are those of version 4 of the paper.

The comments above the two compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis, for example `d ≥ 3`, a positive rate, a test function or a Hermitian matrix. What is proved is the Lean statement below the comment.

Two letters differ from the paper. The disorder strength `λ` is written `g`, because `λ` has a meaning of its own in Lean. The constant `ε₀` of the band is written `e₂`.

## What is proved

Both compared theorems are in the namespace `AndersonDiffusion`.

| Paper | Lean |
| --- | --- |
| Theorem 1.1, the limit (1.6) and convergence in probability | `theorem_1_1` |
| Theorem 1.2(1), the limits (1.8) and (1.9) | `theorem_1_2_corollary_6_1` |
| Theorem 1.2(2), tightness, a positive fraction at distances of order `√T`, and the lower bound for the second moment | `theorem_1_2_corollary_6_1` |
| Theorem 1.2(3), the bound (1.10) for the conductivity and the zero Drude weight (1.11) | `theorem_1_2_corollary_6_1` |
| Corollary 6.1 | `theorem_1_2_corollary_6_1` |

Three consequences are not among the compared statements. The library proves them in `AndersonDiffusion/Paper/Consequences.lean`:

- The remark after Theorem 1.1: for every `ε > 0` the expectation in (1.6) is below `ε` for all small `λ` and all `T ≥ Mλ⁻²` (`theorem_1_1_uniform`).
- The first sentence of Theorem 1.2(1): for every small fixed `λ > 0` and every nonzero filter, every fixed quantile of the distance strictly between 0 and 1, for the Abel average with `η = 1/T` and for the Cesàro average, is of order `√T` (`theorem_1_2_1_quantiles`).
- The remark after Theorem 1.2: for every small fixed `λ > 0` the averaged mean-square displacement of the packet is `o(T²)` (`remark_1_2_no_ballistic`).

The hypotheses are `d ≥ 3`, `e₂ ∈ (0, 1/100)` and, in Theorem 1.1, those on the filter, the disorder strengths and the times. No result of another author and no open step of the paper is a hypothesis. The proofs of the paper use the following results from the literature. They are proved here:

| Result | Lean |
| --- | --- |
| Almost surely purely absolutely continuous spectrum in the band `I_d` at small disorder, Theorem 1.1 of the preprint in [openai/math](https://github.com/openai/math) that the paper cites | `AndersonAC.Blueprint.paperTheorem_blueprint`, and for every `e₂` in `(0, 1/100)` `AndersonDiffusion.Bridge.band_ac` |
| The multiscale construction of the same preprint, at small disorder and for every damping `η ≤ λ²/9` | `IV.exact_every_damping`, `IV.every_eta` |
| The coarea formula | `AndersonDiffusion.Shells.coarea_real` |

One more result of another author is proved here and used: Bassett's Theorem III, `IV.Time.Limit.exact_theorem_IV`. The paper cites it and does not use it, see "Where a proof takes another route".

Not formalized:

- The example `D₀(-6+s) = 8π√s (1 + O(s))` for `d = 3`.
- That `r_free` and `D₀` are smooth, and that the energy shells are smooth surfaces. The library proves that `r_free` and `D₀` are continuous near the band (`Shells.shell_regularity`), and this is enough for the proofs.
- Section 8: the two conjectures, the remarks on them, the open question, and the remark on the reflected band `-I_d`. Also Tables 1 and 2, the figures, Remark 1.3 and the comparison with earlier work.

Some lemmas of the paper are proved in another form, see `CLAIM_MAP.tsv`. Some theorems in `Paper/Statements.lean`, for example `thm_1_1` and `thm_1_2_2`, are steps. They take an earlier result of the paper as a hypothesis, such as `ShellRegularity`, `PhysicalRowLimit` or `AbelQuantiles`. `Paper/Main.lean` puts in the proofs.

## How the statements express the paper

- **The model.** `Site d` is `ℤᵈ`, `State d` is the complex Hilbert space `ℓ²(ℤᵈ)`, and `Disorder d` is `[-1,1]^{ℤᵈ}` with the product `disorder d` of the uniform laws. `hamiltonian g ω` is `H₀ + gV_ω` with `(H₀ψ)(x) = -∑ⱼ (ψ(x+eⱼ) + ψ(x-eⱼ))`, see `eq_1_1_hamiltonian`. `delta 0` is the unit vector `e₀` at the origin.
- **Functions of the Hamiltonian.** For a self-adjoint `A`, `evol A t` is `exp(-itA)`, `filterOp F A` is `F(A)` in the continuous functional calculus for `F` continuous on the spectrum of `A`, and `resolventOp A z` is `(A - z)⁻¹` for `z` outside of the spectrum.
- **The band.** `band d e₂` is `I_d`: the interval `(-6 + e₂/2, -6 + e₂)` for `d = 3`, and `(-2d + 1/200, -2d + 1/100)` for `d ≥ 4`. In the paper `ε₀` is one fixed number in `(0, 1/100)`. The theorems hold for every such number.
- **The filter.** `IsFilter d e₂ F` says that `F` is a smooth complex function with compact support inside the open band. Smooth means that all derivatives exist. The theorems are about filters that are not zero.
- **The density of states and `D₀`.** `rho0 d E` and `meanSqVelocity d E` are integrals over the energy shell `{a = E}` in the momentum cell `[-π,π)ᵈ`, with the `(d-1)`-dimensional Euclidean surface measure `μHE[d - 1]` of Mathlib. `drude d E` is `D₀(E) = 3⟨|v|²⟩/(2πdρ₀(E))`.
- **Theorem 1.1.** `quenchedLaw g F T ω` is the law (1.4) of the position in units of `√T/g`, and `limitLaw d e₂ F` has the density (1.5). The strengths `g n` are positive and tend to zero, they need not decrease. The times are real numbers with `T n * g n ^ 2 → ∞`. For the first few `n` a time can be zero or negative, and the filtered vector can vanish. So the statement says that the position law is a probability law for all large `n`, and then for every disorder `ω`.
- **The two kinds of convergence.** The functions `f` are real, continuous and bounded. For complex `f` take the real and the imaginary part. One conclusion is (1.6), another is convergence in probability. The theorem also says that the integral of `f` against the position law is a measurable function of `ω` for every `n`, so the expectation in (1.6) has its usual meaning.
- **Averages at fixed disorder.** `avgLaw`, `cesaroLaw` and `abelLaw` are the laws `μ̄_T`, `μ̄_T^Ces` and `ν_η` of the paper, given by their weights at the sites. `IsLaw` says that the weights are not negative and have the sum 1. `siteMass p D` is the mass of the set `D`.
- **The limits (1.8) and (1.9).** `AbelQuantiles` and `CesaroQuantiles` write the double limit with `ε`: for every `ε > 0` and all small `a > 0` the mass is at most `ε` for all small `η`, or for all large `T`.
- **Two norms.** The norm of `x : Site d` is the maximum norm, and the norm of `sitePoint x` is the Euclidean norm. As in the paper, (1.8), (1.9) and the second moments use the Euclidean norm, and the distances in part (2) use the maximum norm. In part (2) the positive fraction and the lower bound for the second moment hold for all large `T`, with the same constants `c₀` and `c₁`.
- **Second moments** are sums with values in `[0, ∞]`. The compared theorems bound them from below and do not say that the sums are finite. For the filtered packet at small disorder, `remark_1_2_no_ballistic` gives an upper bound, for real sums, and it also says that these sums and their expectations exist.
- **The constants.** One threshold `gd` serves for all parts and for all filters. It and the constant `c` of (1.10) depend only on `d` and `e₂`. In the paper `ε₀` is fixed, so there "depending only on `d`" means the same. The constants of part (2) may depend on `g` and `F` too, and those of Corollary 6.1 on `g`.
- **The conductivity.** `traceVol B` is the trace per unit volume `𝔼⟨e₀, Be₀⟩`, and `conductivity g η l E` is the real part of (1.7). The bound (1.10) is written without the lower limit: for each `g` with `0 < g < gd` there is an `η₀ > 0` such that the bound holds for all `η` between `0` and `η₀` and for all energies of the band at once.
- **The velocity.** `velocityOp l` is given by the formula `(v_lψ)(x) = -i(ψ(x+e_l) - ψ(x-e_l))`. By `velocity_commutator` it is the commutator `i[H, X_l]` for all `ψ` for which `x_l ψ(x)` is square summable.
- **The current–current measure.** The paper defines `𝔪_l` by indicator functions of `H`. `IsCurrentMeasure` uses continuous functions with compact support: `m` is a finite measure and `∫ f(a)h(b) dm(a,b) = 𝒯(f(H)v_l h(H)v_l)`. The measure of the paper has this property, and the theorem says that exactly one measure has it. So both definitions give the same measure.
- **Values that Lean fills in.** Lean gives the value `0` to the integral of a function that is not integrable, to a sum that does not converge, to a real or complex quotient by `0`, to the inverse of an operator that has none, and to `F(A)` if `F` is not continuous on the spectrum of `A`. This does not matter here:
  - For `Im z > 0` the operator `H - z` has an inverse (`resolvent_inverse`).
  - The operators in `conductivity` (for `η > 0`) and in `IsCurrentMeasure` have measurable entries and a bound that does not depend on `ω`, so the expectations in `traceVol` exist (`random_im_resolventOp`, `currentmeasure_random` and `currentmeasure_trace_integrable`).
  - Near the band `rho0` and `drude` are positive (`Shells.shell_regularity`), and the averaged mass is positive (`mass_positive`).
  - The compared theorems say that the limit law has the total mass 1, and so have the position laws: in Theorem 1.1 for all large `n`, and in Theorem 1.2 at every time, for `η > 0` and for `T > 0`.
  - The second moment in Corollary 6.1 is an integral of a function with values in `[0, ∞]`, which always exists.

## The structure of the proof

1. **The construction** (`AndersonAC/`, `QuantumEscape/`). Yao Xu's library contains the multiscale construction, and Bassett's archive runs it for the dampings `η = u/4^m`. Here it runs at `η = κu/4^m` with a ratio `κ` in `[1/3, 4/3]` (`AndersonAC/Ratio.lean`), so it covers every small damping (`QuantumEscape/EveryDamping_v001.lean`).
2. **The free energy shells** (`Shells/`). The coarea formula, the density of states `ρ₀`, the velocity density and the boundary values of the free resolvent near the band (`Regularity.lean`).
3. **The walk** (`Walk/`, Section 3 of the paper). `DampedWalk.lean` states what the walk needs from the construction, and `Bridge/DampedOutput.lean` proves it. The diffusion constant comes from the second moment of one free flight (`Symbol.lean`, `Limit.lean`). The comparison with the true resolvent is in `Transfer.lean`, and the limit (3.11) on the lattice in `RowLimit.lean`.
4. **Theorem 1.1** (`Proofs/`, Section 4). The Plancherel identity, the subadditivity in time and the passage from time averages to a fixed time. The theorem is put together in `Quenched.lean`.
5. **Theorem 1.2(1)** (`ActiveTails/`, `Fixed/`, Section 5). The tails of the active matrix, the recovery of terminal sites (`Recovery.lean`), the far and the near tail of the true resolvent (`Far.lean`, `Near.lean`), the mean over the energies (`EnergyMean.lean`) and the limit (1.8) (`Quantiles.lean`).
6. **Theorem 1.2(2) and (3)** (`Proofs/`, Sections 6 and 7). Fixed times are in `Recurrence.lean` and `Spreading.lean`, the conductivity in `Kubo.lean`, the current–current measure in `CurrentMeasure.lean` and the zero Drude weight in `Drude.lean`. As in the paper, the lower bound (1.10) comes from the limit (3.11), which also gives Theorem 1.1.
7. **Between the libraries** (`Bridge/`). The operators of the borrowed libraries are the operators of this library (`Model.lean`), the torus is compared with the lattice (`TorusLattice.lean`), and Corollary 6.1 is deduced in `PointSource.lean`.

## Where a proof takes another route

In these places other steps replace those of the paper. The theorems are the same.

- **Corollary 6.1.** The paper deduces it from its own Theorem 1.2(2), by the trace per unit volume. Here it comes from Theorem III of Bruce A. Bassett: at small disorder and at every time `t ≥ 41λ⁻⁸` a fixed fraction of the mass, averaged over the disorder, is at distances of order `√t/λ`. This theorem is proved in the package, in `QuantumEscape/`. Its internal number there is IV.
- **Proposition 2.3.** The paper removes the eigenvalues near `E` and counts them. Here this step is not needed. The map `w ↦ w/(1 - w Re ζ)` removes the real part of the damping `ζ`. What remains is a comparison at a purely imaginary damping, and its error is the spectral weight of the sites that are not active.
- **Propositions 3.3 and 3.4.** Sums over the momentum grid are compared with integrals by the Lipschitz constant of the integrand, and not by Poisson summation. The errors tend to zero, and no powers of `λ` are stated. The rows of the walk come from the comparison of the inverse forms by duality (`Walk/RowForms.lean`).
- **Lemma 4.3.** Only the continuity of `r_free` is proved. The intermediate value theorem replaces the contraction argument (`Shells/Align.lean`).
- **Theorem 1.1, Step 4.** Lévy's continuity theorem for two averaged laws replaces the approximation by Schwartz functions (`Proofs/Convergence.lean`).
- **Theorem 1.2(1).** The construction runs only at the dampings `η = u/4^m`. Every small `η` lies between two consecutive ones, and there the Abel average is at most four times the one at the smaller rate (`Fixed/AbelScale.lean`). The sites that are neither active nor recovered were lost after an early stage of the construction. The probability of this is small (`Fixed/LateLoss.lean`), and the paper bounds their number instead. As in the paper, the spectral weight of these sites is controlled by the uniform integrability of `Im G`, which rests on the absolutely continuous spectrum. The eigenvalues near `E` are not removed.
- **Theorem 1.2(2), the positive fraction.** For each large time the proof finds a frequency at which subadditivity detects the spreading. No sequence is extracted. It uses the limit (1.9) on a finite interval of times.
- **Theorem 1.2(3), the zero Drude weight.** The Abel average on the times from `1/η` to `2/η` replaces the Cesàro average.
- **The averaged mass is positive.** This follows from small potentials on a finite box, which have a positive probability. The spectrum of `H` is not used.
- **The current–current measure** is constructed as a limit of finite sums of point masses, and not by the joint spectral theorem.

## The borrowed libraries

- `AndersonAC/` has 852 files of [anderson-ac-lean4](https://github.com/cadamcat/anderson-ac-lean4) by Yao Xu, commit `2724759`, and one new file.
- `QuantumEscape/` has 140 files of the Lean archive for Theorem III in [quantum-escape](https://github.com/bruc314/quantum-escape) by Bruce A. Bassett, commit `99604e1`, and five new files.
- `OAI/` has one file of [openai/math](https://github.com/openai/math), commit `adc7f12`, with the operators and the probability law of the model.
- `DifferentialGeometry/` has 44 files of [differential-geometry](https://github.com/qinz1yang/differential-geometry), commit `260d78b`, with the general coarea formula.

[THIRD_PARTY.md](THIRD_PARTY.md) describes the changes and names all authors.

The compared theorems use none of these libraries in their statements: `RegistryChallenge.lean` imports Mathlib only.

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the two theorems from a file with open proofs and checks with Lean's kernel and with independent checkers that the library proves exactly these statements from the three standard axioms.
- `lake env lean PrintAxioms.lean` prints the two theorems and their axioms.

None of these checks can tell whether a statement says what the paper says. For that, compare `Paper/Main.lean` and `Defs/Main.lean` with the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
