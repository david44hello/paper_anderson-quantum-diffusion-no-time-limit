-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVSelection_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time

variable {d : ℕ} {P : Packet d}

theorem filtered (hd : 3 ≤ d) {e : ℝ} (he : e ∈ Set.Ioo (0:ℝ) (1/100))
    (hk : EnergyLink P e) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hs : ∀ l, 0 < l → l < δ₀ → (∀ t, IsProbabilityMeasure (P l t)) ∧ SpectralLimit P l) :
    ShellConclusion P := by
  obtain ⟨c,C,hc,hC,h⟩ := from_resolvent hd he hk
  obtain ⟨j,a,B,ε,ha,hab,hB,hε,ha2,hj,he',hB'⟩ := constants d hc hC
  let p := c/(288*((4:ℝ)^j)^2)
  have hp : 0 < p := by unfold p;positivity
  obtain ⟨δ,hδ,H⟩ := h ε hε
  refine ⟨a,2*B,p/8,min 1 (min δ₀ δ),ha,hab,by positivity,by positivity,?_⟩
  intro l hl hlt t ht
  obtain ⟨hsmall,hlt'⟩ := lt_min_iff.mp hlt
  obtain ⟨hprob,hsp⟩ := hs l hl (lt_min_iff.mp hlt').1
  have hA := H l hl (lt_min_iff.mp hlt').2
  have htt : 0 < t := lt_of_lt_of_le (by positivity) ht
  obtain ⟨m,hm,h₁,h₂⟩ := bracket hl hsmall.le ht
  let i : Fin d := ⟨0,by omega⟩
  let k := seed l (m+j)
  have hd₁ : p ≤ D P l i k t := by
    obtain ⟨hb,hu⟩ := ratios hl hsmall.le m j
    exact late hc htt h₁ h₂ (by positivity) hj he'
      ((hA m hm i k).2.trans (by gcongr))
      (le_trans (by gcongr) (hA (m+j) (by omega) i k).1)
      (read l hsp i k hl htt h₁ j)
  have ha₁ : (k*(a*scale l t))^2 ≤ p := by
    rw [show k*(a*scale l t) = a*(seed l (m+j)*scale l t) by unfold k;ring,mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg a) (seed_bound hl htt h₁ j)).trans ha2
  have hx (i : Fin d) : Measurable (coord i) := measurable_of_countable _
  have hscale : 0 < scale l t := by unfold scale; positivity
  rw [mul_assoc (2:ℝ)]
  refine extract (P l t) coord hx i (by positivity) ha₁ hd₁ ?_ hB'
  intro u v hv hv'
  have htst := (read l hsp u v hl htt h₁ j).1
  have h₃ := small_ratio hl htt hB h₂ hv hv'
  exact htst.trans (mul_le_mul_of_nonneg_left
    ((hA m hm u v).2.trans (add_le_add_left (mul_le_mul_of_nonneg_left h₃ hC.le) _))
    (by norm_num))

end IV.Time
