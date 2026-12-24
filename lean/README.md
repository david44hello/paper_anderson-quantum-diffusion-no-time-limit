<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000009](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000009&version=1).**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_anderson-quantum-diffusion-no-time-limit/
<!-- LIVE-LINKS-END -->

# Quantum Waves Spread Like Heat in Weakly Disordered Crystals, with No Time Limit: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit).

This folder proves the main theorems of the paper in Lean 4: Theorem 1.1, Theorem 1.2 in all its parts, and Corollary 6.1. They are about a quantum particle in the Anderson model on `ℤᵈ`, `d ≥ 3`, with weak uniform disorder and with energies in a band next to the bottom of the free spectrum. The main result is a limit law, as the strength `λ` of the disorder tends to zero, for the position of the particle at times `T` with `Tλ² → ∞`.

No result of another author is assumed. The results that the paper takes from the literature are proved here too, in files of public libraries: the multiscale construction and the almost surely absolutely continuous spectrum in the band at small disorder (folders `AndersonAC/`, `QuantumEscape/` and `OAI/`) and the coarea formula (folder `DifferentialGeometry/`). Only the smoothness of the free resolvent, of `D₀` and of the energy shells near the band is not proved, because continuity is enough here. Corollary 6.1 is deduced from Bassett's Theorem III, which is proved here, and not from Theorem 1.2(2) as in the paper.

The library consists of 119 files written for this paper, in `AndersonDiffusion`, and of 1,043 files in the other four folders. All of these but six come from public libraries. [THIRD_PARTY.md](THIRD_PARTY.md) names the sources and the changes.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, the definitions and the places where a proof takes another route than the paper.

`RegistryChallenge.lean` is the one file with open proofs. It states the two compared theorems, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 82 distinct declarations across 81 mapped rows (3 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

The library has about 1,160 files with 289,000 lines, so the first build takes about 30 minutes on 24 processors.

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the two compared theorems, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE. For the folders `AndersonAC/`, `QuantumEscape/`, `DifferentialGeometry/` and `OAI/` see `NOTICE` in the main folder.
