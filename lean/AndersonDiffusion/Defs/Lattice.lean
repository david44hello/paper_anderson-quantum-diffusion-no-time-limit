-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Main

/-!
# The spatial phase, the commutator and the graph norm

The operator `W_k` of Section 4 is the multiplication by `exp(i k·x)`. The commutators `[W_k, ·]`
appear in Lemmas 4.1 and 4.4 and in Section 7, and the graph norm `|x|₁` in the proof of
Proposition 3.4(2).
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-- The pairing `k·x`. -/
noncomputable def dotSite (k : Vec d) (x : Site d) : ℝ := ∑ j, k j * (x j : ℝ)

/-- The graph norm `|x|₁`. -/
noncomputable def siteNormOne (x : Site d) : ℝ := ∑ j, |(x j : ℝ)|

theorem norm_phase_le (k : Vec d) (x : Site d) :
    ‖Complex.exp (Complex.I * (dotSite k x : ℂ))‖ ≤ 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The spatial phase `(W_k ψ)(x) = exp(i k·x) ψ(x)`. -/
noncomputable def phaseOp (k : Vec d) : Op d :=
  mulOp (fun x => Complex.exp (Complex.I * (dotSite k x : ℂ))) (norm_phase_le k)

/-- The commutator `[A, B] = AB - BA`. -/
noncomputable def comm (A B : Op d) : Op d := A * B - B * A

end AndersonDiffusion
