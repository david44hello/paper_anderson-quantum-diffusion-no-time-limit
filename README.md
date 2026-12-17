# Quantum Waves Spread Like Heat in Weakly Disordered Crystals, with No Time Limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript ([`paper/anderson_quantum_diffusion_no_time_limit_v1.pdf`](paper/anderson_quantum_diffusion_no_time_limit_v1.pdf), `v1`), public LaTeX source ([`paper/anderson_quantum_diffusion_no_time_limit.tex`](paper/anderson_quantum_diffusion_no_time_limit.tex)), and Lean 4 formalization companion (`lean/` and `comparator/`) for *Quantum Waves Spread Like Heat in Weakly Disordered Crystals, with No Time Limit*.

## Summary

In three or more dimensions, a quantum particle in a weakly disordered crystal is expected to diffuse. For the lattice Anderson model this was known, after averaging over the disorder, only up to times of order `λ^(−2−κ)` for a small fixed `κ > 0`, by work of Erdős, Salmhofer and Yau. We study the Anderson model on `Z^d`, `d ≥ 3`, with independent uniform site potentials of strength `λ`, in an open energy band near the bottom of the free spectrum that does not depend on `λ`. We prove that, as `λ → 0` and `T λ² → ∞` with no upper restriction on the time `T`, the position distribution at time `T` of a wave packet started at one site and filtered to energies in this band converges, in the coordinates `λ x / √T` and in probability over the random medium, to an explicit mixture of centered Gaussian heat kernels with the Boltzmann-Drude diffusion constant `D_0(E) = 3 ⟨|v|²⟩_{S_E} / (2π d ρ_0(E))`. Here `v` is the free velocity, `S_E` the energy shell and `ρ_0` the free density of states. Neither disorder averaging nor time averaging is needed. At every fixed sufficiently weak disorder we also prove that the time- and disorder-averaged displacement has exact order `√T`; that at every sufficiently large time `T` a uniformly positive fraction of the disorder-averaged packet lies at distance of order `√T`, so that the mean-square displacement grows at least linearly in `T`; and that in this band the regularized Kubo-Greenwood conductivity is bounded below by a constant times `λ^(−2)` as the regularization is removed, with zero Drude weight. The proofs build on the recent proof of purely absolutely continuous spectrum in the same band. Steps of the proofs are verified in Lean.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/anderson_quantum_diffusion_no_time_limit_v1.pdf` | Frozen `v1` manuscript PDF (22 pages) |
| `paper/anderson_quantum_diffusion_no_time_limit.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`54` mapped declarations across `52` `.lean` files, `0` custom axioms, `0` cited axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`54` distinct mapped declarations across `54` mapped rows of `65` total rows: `46` unconditional + `8` conditional, `0` custom axioms, `0` cited axioms; `11` rows including limits `(3.11)` and `(1.8)` remain outside the formalization):** Steps of the infinite-volume argument are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), and the proofs were checked with `lake comparator` using `nanoda 0.4.32`. Two limits proved in the paper, `(3.11)` (Proposition `3.4(2)`) and `(1.8)` (Theorem `1.2(1)`), together with the multiscale construction and related bounds (Propositions `2.1`, `2.3`, `3.3`, `3.4(2)`, `5.4`, and Lemmas `2.2`, `3.1`, `5.1`, `5.2`, `5.3`), remain outside the formalization. Conditional (`8` rows, each taking explicit hypotheses) derivations cover Theorem `1.1`, its Laplace limit `(4.4)`, and the conductivity bound `(1.10)` from `(3.11)` and free energy shell regularity; `(1.9)` and Theorem `1.2(2)` from `(1.8)`; zero Drude weight `(1.11)` from `(1.8)` for every nonzero smooth band filter; and two finite-volume form-comparison steps (Lemma `3.2(1)` and `(3.10)`). Unconditional (`46` rows, using Lean's three standard axioms with no further hypotheses beyond the printed statements) formalizations cover the infinite-volume model facts of Section `1.1`, averaged mass positivity, existence and uniqueness of the current–current spectral measure, the Kubo identity and trace cyclicity, Lemmas `4.1–4.4`, `(4.5)`, `(6.1)`, the displacement limit of Section `7`, and finite-volume steps of Sections `2`, `3`, and `5`. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
