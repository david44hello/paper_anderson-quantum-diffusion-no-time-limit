# Lean proofs: quantum diffusion in the Anderson model

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_anderson-quantum-diffusion-no-time-limit).

We prove the dynamical estimates and the Kubo identity of the paper in Lean 4, for its infinite-volume model. The paper's limits (3.11) and (1.8) remain unformalized. We use them as explicit hypotheses, as detailed below, to derive the corresponding transport conclusions.

- **From (3.11) of Proposition 3.4(2) and the regularity of the free energy shells:** Theorem 1.1, its Laplace limit (4.4) and the conductivity bound (1.10).
- **From (1.8) of Theorem 1.2(1):** the limit (1.9); Theorem 1.2(2); and the zero Drude weight (1.11), with (1.8) for every nonzero smooth band filter.
- **Without any of these inputs:** the estimates in Lemmas 4.2 and 4.4, Lemma 4.1 with the free mass written as the momentum integral of `|F(a(q))|²`, Lemma 4.3 for any `C¹` function with positive imaginary part in place of `r_free`, the cyclicity of the trace per unit volume, the Kubo identity, the existence and uniqueness of the current–current spectral measure, the displacement limit of Section 7, the positivity of the averaged mass, the bound (6.1), and the steps of Sections 2, 3 and 5 listed in the guide under "Proved without any of these inputs".
- **Given a comparison of forms:** the finite-volume steps of Lemma 3.2(1) and (3.10).

Every theorem uses only Lean's three standard axioms; there are no custom axioms.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 54 distinct declarations across 54 mapped rows (11 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
