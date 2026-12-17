# What to read

We prove the dynamical estimates and the Kubo identity of the paper in Lean 4, for its infinite-volume model. The paper's limits (3.11) and (1.8) remain unformalized. We use them as explicit hypotheses, as detailed below, to derive the corresponding transport conclusions. So Theorems 1.1 and 1.2 are not proved unconditionally in Lean.

Every theorem uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. There are no custom axioms: each input is an explicit hypothesis of the theorems that use it. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps the claims of the paper to their theorems, or says why a claim is not formalized.

## The model

`Defs/Lattice.lean` and `Defs/Model.lean` define `ℓ²(ℤᵈ)`, the product of the uniform laws on `[-1,1]`, the Hamiltonian `H = H₀ + gV` (the disorder strength `λ` of the paper is written `g`), the evolution `exp(-itH)`, the filter `F(H)` by the continuous functional calculus, the resolvent `(H - z)⁻¹`, the velocity operator and the trace per unit volume. `Defs/Shell.lean` defines the free density of states `ρ₀(E)` and the shell average `⟨|v|²⟩` as surface integrals over the energy shell, and `D₀(E) = 3⟨|v|²⟩/(2πdρ₀(E))`. `Defs/Laws.lean` defines the position laws, the limiting Gaussian mixture and the conductivity.

## The transport conclusions, given their inputs

- **Theorem 1.1** (`thm_1_1`): for every sequence `λ_n ↓ 0` with `T_n λ_n² → ∞`, with no upper restriction on `T_n`, the limit (1.6) holds for every bounded continuous real test function, with convergence in probability for each test. Given inputs 1 and 2 below. Its Laplace limit (4.4) is `eq_4_4_laplace`.
- **Theorem 1.2(1), the limit (1.9)** (`thm_1_2_1_cesaro`): the quantiles of the Cesàro averages. Given input 3.
- **Theorem 1.2(2)** (`thm_1_2_2`): tightness at deterministic times, a uniformly positive fraction of the mass on the diffusive scale, and the linear lower bound for the second moment, for every nonzero smooth band filter. Given input 3. The positivity of the averaged mass is proved (`mass_positive`).
- **Theorem 1.2(3), the bound (1.10)** (`thm_1_2_3_conductivity`): at each small fixed disorder strength, the conductivity is at least `c λ⁻²` uniformly over the band for all sufficiently small widths `η`, with one constant `c`. Given inputs 1 and 2.
- **Theorem 1.2(3), the equality (1.11)** (`thm_1_2_3_drude`): zero Drude weight. Given input 3 for every nonzero smooth band filter.

## What is taken as given

1. `ShellRegularity` (`Defs/Inputs.lean`): near the closed band, the free boundary resolvent exists and is smooth with imaginary part `πρ₀ > 0`, `D₀` is continuous and positive, and the coarea formula holds for energies in the band. The positive imaginary part and the continuous boundary value are Lemma 3.5 of the cited preprint on absolutely continuous spectrum. The smooth boundary value, the coarea identification and the continuity of `D₀` are further standard facts on the regular energy shells.
2. `PhysicalRowLimit` (`Defs/Inputs.lean`): the limit (3.11) of Proposition 3.4(2), uniform in the energy, in the epsilon form printed there.
3. `AbelQuantiles` (`Defs/Laws.lean`): the limit (1.8) of Theorem 1.2(1).

Inputs 2 and 3 are results of the paper itself. They rest on its multiscale construction (Proposition 2.1). Neither these two limits nor that construction is formalized here.

## Proved with only the hypotheses of the printed statements

- Section 1.1: the formula, norm and self-adjointness of `H`; the unitary group; the resolvent as a two-sided inverse; `v_l = i[H, X_l]`; the column at the origin of `f(H₀)` as a momentum integral of `f(a(q))`; the existence and uniqueness of the current–current spectral measure, and the conductivity as its double Lorentzian average.
- Section 2: the stage choice (2.1), the scale ratios, the decay of the series in Lemma 2.2, the identity (2.10), the bounds (2.11) with explicit constants, and the finite Cauchy–Schwarz inequality used from (2.12) to (2.13).
- Section 3: the symbol (3.1), Lemma 3.2(2) and (3), the second derivative and the two Lorentzian integrals of Proposition 3.3, the implication between limits used for (3.8), the row identity (3.9), and the off-diagonal decay of the resolvent in Proposition 3.4(2).
- Section 4: the estimates in Lemmas 4.1 to 4.4, the density of the real exponentials in real `L¹`, and the truncation bound (4.5). In Lemma 4.1 the free mass is a momentum integral; writing it as a shell integral uses input 1. Lemma 4.3 is stated for every `C¹` boundary function with positive imaginary part.
- Section 5: the exact identity in Lemma 5.2, two algebraic steps of Proposition 5.4, and the positivity of the averaged mass at its end.
- Section 6: the bound (6.1), for positive averaged mass.
- Section 7: the cyclicity of the trace, the resolvent shift, the comparison of the phase commutators, the Kubo identity, the fourth-moment bound and the displacement limit obtained from (7.2).

## Finite-volume steps with a comparison as hypothesis

- Lemma 3.2(1): the affine recursion for the values of the forms, given the step (2.5) and the comparison of the diagonal terms.
- Proposition 3.4(1), the estimate (3.10): with explicit constants, given the two-sided comparison with the Schur complement and the diagonal error bound.

The random event and its error rates are not part of these two theorems.

## Where a Lean proof takes another route

- Theorem 1.1, Step 4: for each test function, two averaged laws are formed, one on the event where the test error is nonnegative and one where it is nonpositive. Lévy's continuity theorem for both gives the limit with the absolute value inside the expectation, instead of an approximation by Schwartz functions.
- Theorem 1.2(2), the positive diffusive fraction: for each large time the proof finds a frequency at which subadditivity detects the spreading, directly and without extracting a sequence. It uses the limit (1.9), which is deduced from (1.8), on a finite time interval, so no exponential tail appears.
- Theorem 1.2(3), zero Drude weight: the fourth-moment bound and the Abel average itself, on the times from `1/η` to `2/η`, exclude a positive ballistic limit; the Cesàro average is not needed.
- Proposition 5.4, positivity of the averaged mass: it follows from the free spectral formula, the continuity of `F(H)e₀` in the disorder at zero disorder, and the positive probability of small potentials on a finite box. The spectrum of the disordered operator is not used.
- Proposition 3.3, the second derivative: translation invariance of the periodic integral moves one derivative to the other factor, so no integration by parts is needed.
- Proposition 3.4(1): the Schur complement is expressed through the harmonic extensions across the terminal sites, and its comparison with the Ward Laplacian through the Cauchy–Schwarz inequality for the difference of the two forms.
- The current–current spectral measure is constructed directly from the trace per unit volume as a limit of finite atomic measures, instead of through the joint spectral theorem.

## Comparing the statements

[../comparator/Challenge.lean](../comparator/Challenge.lean) repeats the statements of `Paper/Statements.lean` with their proofs left open. See [../comparator/README.md](../comparator/README.md).

## How this release was checked

We built the proof library from a clean project directory with Lean 4.35.0 and Mathlib v4.35.0. For all 54 statements, `#print axioms` reported exactly `propext`, `Classical.choice` and `Quot.sound`. The mathematical inputs listed above remain explicit hypotheses.

Lean's `leanchecker` replayed the 50 modules that declare constants. The root module only imports other modules. The full library export included all 1,326 distinct requested names and contained 69,358 declaration records including dependencies. All seven runs accepted that export, using Lean's default and paranoid kernels, Lean4Lean, con-leche, con-ron, the bundled NanoDa and standalone NanoDa 0.4.32. Both NanoDa runs reported no type-checking errors and a diagnostic about printing the axiom list. We checked the list independently against the export.

We compared all 54 statements with `lake comparator` in standard and `--paranoid` modes. Both comparisons passed. The standard run used the bundled NanoDa. The paranoid run used the same two exports and included standalone NanoDa 0.4.32 alongside the bundled checkers.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
