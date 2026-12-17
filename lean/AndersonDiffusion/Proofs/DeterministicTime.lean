-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Convergence
public import AndersonDiffusion.Proofs.FilterBounds
public import AndersonDiffusion.Proofs.ShortTime

/-!
# The characteristic function of the position law at a deterministic time

The bound at the time `T` by the Abel average at the rate `1/T`, from the commutator bound for the
energy filter and the Laplace bound for the phase seminorm.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology Matrix
open scoped ENNReal InnerProductSpace ComplexOrder

variable {d : ℕ}

/-- The characteristic function at the time `T` is controlled by the Abel average. -/
theorem eq_6_1_proof (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (hmass : 0 < avgMass d g F) (T : ℝ) (hT : 0 < T) (k : Vec d) :
    1 - ∑' x : Site d, Real.cos (dotSite k x) * avgLaw g F T x ≤
      32 * Real.exp 1 ^ 2 *
          (1 - ∑' x : Site d, Real.cos (dotSite k x) * abelLaw g F (1 / (2 * T)) x) +
        (32 * (2 * √d * fourierWeight F) ^ 2 + (2 * √d * fourierWeight F) ^ 2) /
          avgMass d g F * ‖k‖ ^ 2 :=
  eq_6_1_of_bounds g F hF hmass T hT k (fun ω => lemma_4_1_2_proof F hF g ω k)
    (lemma_4_4_5_proof F hF g k T T hT ⟨hT.le, le_rfl⟩)

end AndersonDiffusion
