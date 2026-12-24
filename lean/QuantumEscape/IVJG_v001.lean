-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVExpect_v001
public import QuantumEscape.UnitRatio_v001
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

/-- Uniform physical resolvent estimate of Appendix G, equation JG. -/
theorem exact_JG (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    TorusEstimate d e := by
  obtain ⟨b,c,ch,C,hc,hch,hC,q,hq,K,hK,h⟩ := exact_spectral_inputs d hd e he
  obtain ⟨ha,hb,hp⟩ := positive b
  refine ⟨low b,high b,ha,hb,?_⟩
  intro ε hε
  let D := penalty b + (2+low b)
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨δ,hδ,H⟩ := h 0 (ε/D) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro l hl hlt E hE m hm' k
  have hn1 : 1 ≤ n0 l := (H l hl hlt E hE (n0 l + 1) le_rfl).2.2.2.2.1
  have hm : n0 l + 1 ≤ m := by omega
  obtain ⟨_,_,ht,hu,_,⟨P,hn₀,hPu,hf⟩,hR⟩ := H l hl hlt E hE m hm
  obtain ⟨hLaw,ρ,_,hmS,_,hr,_,_,_,_,hsa,hmo,hph,_,hv,_,_⟩ := hR P hn₀ hPu hf
  let R : Trace d m := ⟨P,E,ρ⟩
  let t := eta l m
  let f := readout l E t k
  have hfmeas : Measurable f := mreadout l E t k
  have hmap : R.μ.map trueConfig = OAI.Anderson.torusLaw d m := hLaw
  have hmtrue := trueConfig_measurable d m R.M
  have hi : Integrable (f ∘ trueConfig) R.μ := by
    refine ⟨(hfmeas.comp hmtrue).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C:=2/t) ?_⟩
    filter_upwards [] with ω
    obtain ⟨hx,hy⟩ := readout_limits l E t k ht (trueConfig ω)
    change ‖readout l E t k (trueConfig ω)‖ ≤ 2/t
    rw [Real.norm_eq_abs,abs_of_nonneg hx]
    exact hy
  unfold JG
  rw [← hmap]
  refine ⟨(integrable_map_measure hfmeas.aestronglyMeasurable hmtrue.aemeasurable).mpr hi,?_⟩
  have heq := integral_map (μ:=R.μ) hmtrue.aemeasurable hfmeas.aestronglyMeasurable
  change low b * response l k - ε ≤ (∫ ω, f ω ∂R.μ.map trueConfig) ∧
    (∫ ω, f ω ∂R.μ.map trueConfig) ≤ high b * response l k + ε
  rw [heq]
  have ht' : t ≤ 1 := by
    unfold t
    rw [eta_unit]
    exact (div_le_self ((show (0:ℝ) < 1/4 by norm_num).trans hu.1).le
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))).trans hu.2
  obtain ⟨hg,hv'⟩ := hv t ht
  rw [pow_zero,mul_one] at hv'
  have hav := average b (unit_response hl k) ht ht' hmS hi hg
    (fun ω => readout_limits l E t k ht (trueConfig ω))
    (R.good hl hn₀ hPu hsa hmo hph k) hr.le hv'
    (fun ω hw => Set.indicator_of_notMem hw _)
  have hcancel : (penalty b + (2+low b)) * (ε/D) = ε := mul_div_cancel₀ _ hD.ne'
  dsimp only at hav
  rw [hcancel] at hav
  exact hav

end IV

