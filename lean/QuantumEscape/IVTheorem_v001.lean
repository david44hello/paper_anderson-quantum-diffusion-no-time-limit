-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVFiniteAbel_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter OAI.Anderson
open scoped ENNReal Topology Matrix.Norms.L2Operator Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace IV.Time.Limit
open Pairs
variable {d m : ℕ}
/-- For small `λ`: annealed transport of the unfiltered origin state in a Euclidean annulus
at every prescribed real time from 41/λ⁸ onward. The law is Xu's product law. -/
theorem exact_theorem_IV (d : ℕ) (hd : 3 ≤ d) : TheoremIV d := by
  let e : ℝ := 1/200
  have he : e ∈ Set.Ioo (0:ℝ) (1/100) := by unfold e; constructor <;> norm_num
  obtain ⟨a,r,hr,hw⟩ := room d he.1
  exact of_finite hd (tent_cont a r) (tent_pos a r) (tent_abs a r) (finite_abel hd he hr hw)

end IV.Time.Limit
