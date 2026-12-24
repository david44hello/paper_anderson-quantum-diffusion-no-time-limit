-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVAnnulus_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time
open OAI.Anderson
variable {d : ℕ}

theorem remove_filter {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    (h : ShellConclusion (packet d g)) : Unfiltered d := by
  obtain ⟨a,b,p,δ,ha,hab,hp,hδ,H⟩ := h
  let ε := Real.sqrt (p/4)
  have hε : 0 < ε := by unfold ε;positivity
  have he : ε^2 = p/4 := Real.sq_sqrt (by positivity)
  obtain ⟨q,hq⟩ := approx d hg hε
  obtain ⟨δ',hδ',hu⟩ := large_scale ha q.natDegree
  refine ⟨a/2,2*b,p/4,min 1 (min δ δ'),by positivity,by linarith,by positivity,by positivity,?_⟩
  intro l hl hlt t ht
  have htt : 0 < t := lt_of_lt_of_le (by positivity) ht
  obtain ⟨hsmall,hlt'⟩ := lt_min_iff.mp hlt
  obtain ⟨hd,hd'⟩ := lt_min_iff.mp hlt'
  have hz := (H l hl hd t ht).trans
    (transfer ha hab hl hsmall.le htt hε hg hb q (hu l hl hd' t ht) (hq l hl hsmall.le))
  linarith only [hz,he]

/-- The two remaining analytical obligations on a single continuous filter.
The law and both observables are fixed by the infinite Anderson Hamiltonian. -/
def Dynamics (d : ℕ) (e : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x, |g x| ≤ 1) ∧
    EnergyLink (packet d g) e ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ l, 0 < l → l < δ → SpectralLimit (packet d g) l

/-- Conditional reduction. No claim that Dynamics has been proved. -/
theorem of_dynamics (hd : 3 ≤ d) {e : ℝ} (he : e ∈ Set.Ioo (0:ℝ) (1/100))
    (h : Dynamics d e) : TheoremIV d := by
  obtain ⟨g,hg,hb,hk,δ,hδ,hsp⟩ := h
  apply euclidean_result hd
  apply remove_filter hg hb
  apply filtered hd he hk (lt_min zero_lt_one hδ)
  intro l hl hlt
  obtain ⟨hs,hd'⟩ := lt_min_iff.mp hlt
  exact ⟨packet_probability hg hb hl hs.le,hsp l hl hd'⟩

end IV.Time
