-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVGood_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
/- Adapted from Yao Xu's AndersonAC.AgentS78.Construction at 27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace IV
open Compression
variable {d m : ℕ}

theorem unit_response {l : ℝ} (hl : 0 < l) (k : Torus d m) :
    0 ≤ response l k ∧ response l k ≤ 1 := by
  have he : 0 ≤ ell k := symbol_pos (L:=OAI.Anderson.sideLength m) k
  have ht := eta_pos hl m
  unfold response
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))⟩

theorem average {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (b : Factors) {w t δ : ℝ} (hw : 0 ≤ w ∧ w ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    {S : Set Ω} (hS : MeasurableSet S) {f g : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hbad : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 2/t)
    (hgood : ∀ᵐ ω ∂μ, ω ∈ S → low b * w - penalty b * g ω ≤ f ω ∧
      f ω ≤ high b * w + penalty b * g ω)
    (hr : μ.real Sᶜ/t ≤ δ) (hv : (∫ ω, g ω ∂μ) ≤ δ) (hz : ∀ ω ∉ S, g ω = 0) :
    let err := (penalty b + (2+low b))*δ
    low b*w - err ≤ (∫ ω, f ω ∂μ) ∧ (∫ ω, f ω ∂μ) ≤ high b*w + err := by
  intro err
  let B := Sᶜ.indicator (fun _ => (2+low b)/t)
  let D := fun ω => penalty b*g ω + B ω
  have hi : Integrable B μ := (integrable_const _).indicator hS.compl
  have hD : Integrable D μ := (hg.const_mul _).add hi
  obtain ⟨hl,hh,hp⟩ := positive b
  have hev : (∫ ω, D ω ∂μ) ≤ err := by
    unfold D
    rw [integral_add (hg.const_mul _) hi,integral_const_mul]
    unfold B
    rw [integral_indicator_const _ hS.compl,smul_eq_mul]
    unfold err
    linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2+low b),
      mul_le_mul_of_nonneg_left hv hp.le,show μ.real Sᶜ*((2+low b)/t) = (2+low b)*(μ.real Sᶜ/t) by ring]
  have ha : ∀ᵐ ω ∂μ, low b*w - D ω ≤ f ω ∧ f ω ≤ high b*w + D ω := by
    filter_upwards [hgood] with ω h
    by_cases hω : ω ∈ S
    · simpa [D,B,hω] using h hω
    · unfold D B
      rw [hz ω hω,mul_zero,zero_add,Set.indicator_of_mem (Set.mem_compl hω)]
      have hu := hbad ω
      have h1 : low b*w ≤ low b := mul_le_of_le_one_right hl.le hw.2
      have h2 : low b ≤ (2+low b)/t := (le_div_iff₀ ht).mpr
        (by nlinarith only [mul_le_of_le_one_right hl.le ht'])
      have h3 : 2/t ≤ (2+low b)/t := div_le_div_of_nonneg_right (by linarith) ht.le
      constructor <;> linarith only [hu.1,hu.2,h1,h2,h3,mul_nonneg hh.le hw.1]
  have h₁ := integral_mono_ae ((integrable_const (low b*w)).sub hD) hf (ha.mono fun _ h => h.1)
  have h₂ := integral_mono_ae hf ((integrable_const (high b*w)).add hD) (ha.mono fun _ h => h.2)
  simp only [Pi.sub_apply] at h₁
  simp only [Pi.add_apply] at h₂
  rw [integral_sub (integrable_const _) hD,integral_const,probReal_univ,one_smul] at h₁
  rw [integral_add (integrable_const _) hD,integral_const,probReal_univ,one_smul] at h₂
  constructor <;> linarith only [h₁,h₂,hev]

end IV
