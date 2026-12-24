-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVSandwich_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
/- Adapted from Yao Xu's AndersonAC.AgentS78.Construction at 27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace IV
variable {d m : ℕ}

def JG (l E : ℝ) (k : Torus d m) :=
  ∫ ω, readout l E (eta l m) k ω ∂OAI.Anderson.torusLaw d m

/-- The physical expectation. The tolerance is independent of the energy,
the allowed volume and the Fourier mode. -/
def TorusEstimate (d : ℕ) (e : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ l : ℝ, 0 < l → l < δ → ∀ E ∈ window d e, ∀ m : ℕ, 4 * n0 l ≤ m →
    ∀ k : Torus d m, Integrable (readout l E (eta l m) k) (OAI.Anderson.torusLaw d m) ∧
      a * response l k - ε ≤ JG l E k ∧ JG l E k ≤ b * response l k + ε

end IV
