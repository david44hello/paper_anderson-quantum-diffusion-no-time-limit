# Quantum Waves Spread Like Heat in Weakly Disordered Crystals, with No Time Limit

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** `v3` (2026-12-23, 01:30 UTC). First version 2026-12-17, 21:08 UTC.
**Preprint:** [Zenodo (`v3`)](https://doi.org/10.5281/zenodo.25548471) · [latest version (Zenodo)](https://doi.org/10.5281/zenodo.25345194) · [Hexagon 2612.03662](https://hexagonmath.org/2612.03662) · [MathPreprints FKWZQ.YPNIP](https://mathpreprints.org/FKWZQ.YPNIP)
**GitHub release tag:** [`v3`](https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/tree/v3)

[Read the `v3` paper](paper/anderson_quantum_diffusion_no_time_limit_v3.pdf) · [`v3` LaTeX source](paper/anderson_quantum_diffusion_no_time_limit_v3.tex)

## Abstract

In three or more dimensions, a quantum particle in a weakly disordered crystal is expected to diffuse. For the lattice Anderson model at disorder strength λ, diffusion was known only up to times that are a fixed power of 1/λ. We remove this time limit for uniform disorder, in an energy band near the bottom of the free spectrum. As λ→0, we prove that the position of a wave packet with energies in this band, in units of √T/λ, converges in law to an explicit mixture of Gaussians at every time T≫λ^(-2), in probability over the disorder and with no averaging in time. For every fixed small λ, we prove that every fixed quantile of the time- and disorder-averaged displacement is of order √T, that the disorder-averaged mean-square displacement grows at least linearly in T, and that the regularized Kubo-Greenwood conductivity stays above a constant times λ^(-2), with zero Drude weight. We build on the recent proof that the spectrum in this band is purely absolutely continuous.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32). 46 of 54 checked statements are proved unconditionally (among them Lemmas 4.2 and 4.4, Lemma 4.1 with the free mass written as ∫|F(a(q))|² dq/(2π)^d, Lemma 4.3 for any C¹ function with positive imaginary part in place of r_free, the bound (6.1), the Kubo identity, and the existence and uniqueness of the current–current measure), and 8 (Theorem 1.1, its Laplace limit (4.4), the limit (1.9), Theorem 1.2(2), the conductivity bound (1.10), the zero Drude weight (1.11), Lemma 3.2(1), and the estimate (3.10)) are proved from explicit hypotheses passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). These are the limit (3.11) and the regularity of the free energy shells for Theorem 1.1, (4.4), and (1.10), the limit (1.8) for (1.9), Theorem 1.2(2), and (1.11), and comparison bounds from the finite-volume construction for Lemma 3.2(1) and (3.10) (for these two, only deterministic inequalities with explicit error terms are formalized, without the event S or the powers of λ). The limits (1.8) and (3.11) are proved in this paper but not in Lean, and neither is the construction behind them (Proposition 2.1). Hence Theorems 1.1 and 1.2 are not formalized as stated. Corollary 6.1 is not formalized.

## Contents

- `paper/anderson_quantum_diffusion_no_time_limit_v3.pdf` — the paper, version `v3` (31 pages; MD5 `26d5ef97f401036e61e10fce751a9e2a`)
- `paper/anderson_quantum_diffusion_no_time_limit_v3.tex` — LaTeX source, one file (MD5 `9d3dd3b98173c226295c8721fdf47675`)
- `lean/` — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization, with the Lean files of `v1`; see [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv). The column `paper_lines` of `CLAIM_MAP.tsv` counts lines of the [`v1` LaTeX source](https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/blob/v1/paper/anderson_quantum_diffusion_no_time_limit.tex). The theorem, equation and section numbers there are the same in `v3`.
- `comparator/` — `lake comparator` challenge, unchanged from `v1`; see [`comparator/README.md`](comparator/README.md)
- `CITATION.cff` — citation metadata
- `SHA256SUMS` — checksums of the `v3` release files

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization, comparator configuration and repository documentation: Copyright (C) Dave Goel 2026–present. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:24:20 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-23 01:24 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
