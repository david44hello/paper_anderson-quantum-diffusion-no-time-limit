-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVCommon_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time
open scoped Matrix ComplexConjugate Topology NNReal
open IV.Compression
namespace Pairs

/-- Reduction to the uniform energy comparison and a fixed-frequency limit.
No measure on the energy pairs or convergence of averages is assumed here. -/
theorem of_pointwise {d : ℕ} (hd : 3 ≤ d) {e : ℝ} (he : e ∈ Set.Ioo (0:ℝ) (1/100))
    {g : ℝ → ℝ} (hc : Continuous g) (hg : ∀ x, 0 ≤ g x) (hb : ∀ x, |g x| ≤ 1)
    (hE : EnergyLink (packet d g) e) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ l, 0 < l → l < δ → Pointwise d g l) : TheoremIV d :=
  of_traces hd he hc hg hb hE hδ (fun l hl hs => common hg hb (h l hl hs))

end Pairs
end IV.Time
