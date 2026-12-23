-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H21Complete_v001
@[expose] public section
/- Appendix G, H2(1). Based on Yao Xu, anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96 (Apache-2.0).
   See the accompanying source manifest for attribution and modifications. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw SignIndex Query queriedSigns querySigns retained
  ObeysQueryRules Answer)
open AndersonAC.SolS2 (signFlip signFlip_retained signFlip_involutive map_restrict_signs_of_invariant)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace IV
/-- Simultaneous H2(1) and H2(3), the same source, initialization, plan and run.
The early stopping times are finite a.s. with respect to the full source law. -/
theorem exact_digits (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    Complete d e := by
  have h := named_realisation d hd e he
  obtain ⟨q,hq,C,Cr,cp,cg,c,hC,hcp,hcg,hc,N,hN⟩ := h
  refine ⟨q,hq,C,hC,?_⟩
  intro ε hε
  obtain ⟨b,hb,hrate⟩ := IV.uniform_rate d q 1 hq zero_le_one ε hε
  refine ⟨min b (1/4^(max N 1)), lt_min hb (by positivity),?_⟩
  intro _ l hl hδ E hE m hm
  obtain ⟨hn,h1⟩ := IV.small hl (hδ.trans_le (min_le_right _ _))
  have hu := IV.u_range hl h1
  obtain ⟨hp,hall⟩ := hN (IV.n0 l) m (le_of_max_le_left hn) hm (IV.u l) hu E hE
  refine ⟨IV.coupling hl, rfl, IV.eta_pos hl m, hu, le_of_max_le_right hn, hp, ?_⟩
  intro P hp₁ hp₂ hf
  obtain ⟨⟨B,ρ,hρ,hr,ht,hb'⟩,hbnd⟩ := hall P hp₁ hp₂ hf
  refine ⟨trueConfig_law d m _,ρ,hρ,?_⟩
  have heq : iv_physical P B = IV.completed P E ρ := by
    unfold iv_physical
    rw [ht,hb',hr]
    have hclr : clrOf (d := d) (m := m) (IV.n0 l) (IV.u l) = clrOf P.n₀ P.u := by rw [hp₁,hp₂]
    rw [hclr]
    rfl
  obtain ⟨hmS,hpS⟩ := hbnd B
  rw [heq] at hmS hpS
  have hp' : (sourcesLaw (Torus d m) (tileOrderSize P)).real (IV.completed P E ρ)ᶜ ≤
      IV.rate d m q 1 := by
    have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpS
    rw [ENNReal.toReal_ofReal (by unfold abortBound; positivity)] at ht'
    exact ht'
  have hfin := Trace.finite P hp₁ hp₂ (by linarith [hu.1]) B ρ hr ht hb'
  refine ⟨hmS,hp',(div_le_div_of_nonneg_right hp' (IV.eta_pos hl m).le).trans_lt
    (hrate l hl (hδ.trans_le (min_le_left _ _)) m hm),
    hfin, (Trace.mk P E ρ).exposure, Trace.used P hp₁ hp₂ (by linarith [hu.1]) B ρ hr ht hb',
    fun h4 => by omega,?_⟩
  filter_upwards [hfin (Trace.first d m (P.n₀+1))] with ω hw
  exact (Trace.mk P E ρ).starts ω hw

end IV
