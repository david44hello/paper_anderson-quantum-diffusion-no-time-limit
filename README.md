# Quantum Waves Spread Like Heat in Weakly Disordered Crystals, with No Time Limit

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/FKWZQ.YPNIP  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25577581  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25345194  
**Hexagon Math:** https://hexagonmath.org/2612.03662

## Abstract

In three or more dimensions, a quantum particle in a weakly disordered crystal is expected to diffuse. For the lattice Anderson model at disorder strength λ, diffusion was known only up to times that are a fixed power of 1/λ. We remove this time limit for uniform disorder, in an energy band near the bottom of the free spectrum. As λ→0, we prove that the position of a wave packet with energies in this band, in units of √T/λ, converges in law to an explicit mixture of Gaussians at every time T≫λ^(-2), in probability over the disorder and with no averaging in time. For every fixed small λ, we prove that every fixed quantile of the time- and disorder-averaged displacement is of order √T, that the disorder-averaged mean-square displacement grows at least linearly in T, and that the regularized Kubo-Greenwood conductivity stays above a constant times λ^(-2), with zero Drude weight. We build on the recent proof that the spectrum in this band is purely absolutely continuous.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/tree/v5/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000009&version=1). Theorems 1.1 and 1.2 and Corollary 6.1 are proved in Lean for every ε_0 ∈ (0,1/100), with no step of this paper and no result of the literature assumed. The almost surely absolutely continuous spectrum in I_d at small λ and the construction of [10] are proved there as well, in Lean libraries of Y. Xu and B. A. Bassett, which were changed so that they cover every small damping η. Some proofs take another route. Corollary 6.1 is derived from [2, Theorem III], which is proved in Bassett's library, and not from Theorem 1.2(2). Propositions 2.1, 2.3, 3.3, 3.4 and 5.4 and Lemmas 2.2, 3.1, 4.3, 5.1 and 5.3, and parts of Lemmas 3.2 and 4.1 are proved in other forms, which the claim map describes. Not formalized: the limit (5.3) of Lemma 5.2 (only steps of its proof are in Lean), the formula for D_0 near the bottom of the spectrum, the smoothness of r_free, of D_0 and of the energy shells (continuity of the first two is proved, and it is enough), Remark 1.3, and Section 8.

## Contents

- `paper/anderson_quantum_diffusion_no_time_limit_v5.pdf`: the paper (v5, 31 pages).
- `paper/anderson_quantum_diffusion_no_time_limit_v5.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 01:24:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981260** (`2026-12-23 02:16:05 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/blob/main/timestamps/v4/SHA256SUMS.txt) (2 files: PDF, TeX source) | RFC 3161 (DigiCert): `2026-12-23 02:05:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 01:52:18 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981380** (`2026-12-24 02:05:12 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
