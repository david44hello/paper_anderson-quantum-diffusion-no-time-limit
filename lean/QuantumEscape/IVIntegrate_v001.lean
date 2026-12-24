-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVTimeTarget_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time

variable {d : ℕ} {P : Packet d}

theorem from_resolvent (hd : 3 ≤ d) {e : ℝ} (he : e ∈ Set.Ioo (0:ℝ) (1/100))
    (hk : EnergyLink P e) : Abel P := by
  obtain ⟨c,C,hc,hC,h⟩ := exact_JG d hd e he
  obtain ⟨a,b,ha,hb,h'⟩ := hk
  refine ⟨a*c,b*C,by positivity,by positivity,?_⟩
  intro ε hε
  let K := 1+b+a*c+b*C
  have hK : 0 < K := by unfold K;positivity
  let r := ε/K
  have hr : 0 < r := by unfold r;positivity
  have hεr : (1+b+a*c+b*C)*r = ε := mul_div_cancel₀ _ hK.ne'
  obtain ⟨δ,hδ,hj⟩ := h r hr
  obtain ⟨δ',hδ',hu⟩ := h' r hr
  refine ⟨min δ δ',lt_min hδ hδ',?_⟩
  intro l hl hlt m hm i v
  obtain ⟨k,β,ν,hν,hwin,hi,hβ,hβ',hgrid,herr⟩ := hu l hl (lt_min_iff.mp hlt).2 m hm i v
  have hh := hwin.mono (fun E hE => (hj l hl (lt_min_iff.mp hlt).1 E hE m hm k).2)
  have h₁ := integral_mono_ae (integrable_const (c*response l k-r)) hi (hh.mono fun _ hs => hs.1)
  have h₂ := integral_mono_ae hi (integrable_const (C*response l k+r)) (hh.mono fun _ hs => hs.2)
  rw [integral_const,probReal_univ,one_smul] at h₁ h₂
  have hx := (unit_response hl k).1
  have ht := (ha.trans_le hβ).le
  obtain ⟨hg,hg'⟩ := abs_le.mp hgrid
  obtain ⟨hw,hw'⟩ := abs_le.mp herr
  constructor
  · linarith only [hw,hεr,mul_le_mul_of_nonneg_left h₁ ht,
      mul_le_mul_of_nonneg_right hβ (mul_nonneg hc.le hx),
      mul_le_mul_of_nonneg_right hβ' hr.le,
      mul_le_mul_of_nonneg_left hg (mul_nonneg ha.le hc.le),
      show 0 ≤ b*C*r by positivity]
  · linarith only [hw',hεr,mul_le_mul_of_nonneg_left h₂ ht,
      mul_le_mul_of_nonneg_right hβ' (mul_nonneg hC.le hx),
      mul_le_mul_of_nonneg_right hβ' hr.le,
      mul_le_mul_of_nonneg_left hg' (mul_nonneg hb.le hC.le),
      show 0 ≤ a*c*r by positivity]

theorem read (l : ℝ) (h : SpectralLimit P l) (i : Fin d) (v : ℝ) {t : ℝ}
    (hl : 0 < l) (ht : 0 < t) {m : ℕ} (hc : t ≤ clock l m) (j : ℕ) :
    Comparisons (4^j) (clock l m) t (D P l i v t) (A P l i v m) (A P l i v (m+j)) := by
  obtain ⟨c,ν,hν,hc',hD,hA,hB⟩ := h i v t _ (4^j) ht hc (one_le_pow₀ (by norm_num))
  unfold A
  rw [shift hl]
  exact two_times_limit hc' ht hc hD hA hB

end IV.Time
