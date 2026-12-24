-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Family_v001
@[expose] public section
/- Appendix G, H1 and H2. Adapted from Yao Xu, anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. See reference notices. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw SignIndex querySigns ObeysQueryRules)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IV
/-- Simultaneous H1, H2(1), H2(2) and H2(3), the same source, initialization, plan and run.
The early stopping times are finite a.s. with respect to the full source law. -/
theorem exact_every_inputs (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    EveryInputs d e := by
  have h := forms_realisation d hd e he
  obtain ⟨q,hq,Φ,C,Cr,cp,cg,c,hC,hcp,hcg,hc,N,hN⟩ := h
  obtain ⟨Nr,hNr⟩ := ready22_large d hd (Trace.historySize d C) c (Trace.one_le_historySize hC) hc
  refine ⟨Φ,c,historyExponent d c,1,hc,historyExponent_pos d hd c hc,le_rfl,q,hq,C,hC,?_⟩
  intro ε hε
  obtain ⟨b,hb,hrate⟩ := IV.uniform_rate d q 1 hq zero_le_one ε hε
  refine ⟨min b (1/4^(max (max N Nr) 1)), lt_min hb (by positivity),?_⟩
  intro _ l hl hδ E hE m hm
  obtain ⟨hn,h1⟩ := IV.small hl (hδ.trans_le (min_le_right _ _))
  have hu := IV.u_range hl h1
  obtain ⟨hp,hall⟩ := hN (IV.n0 l) m (by omega) hm (IV.u l) hu E hE
  refine ⟨IV.coupling hl, rfl, IV.eta_pos hl m, hu, le_of_max_le_right hn, hp, ?_⟩
  intro P hp₁ hp₂ hf
  obtain ⟨⟨B,ρ,hρ,hr,ht,hb',han,href⟩,hbnd⟩ := hall P hp₁ hp₂ hf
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
  obtain ⟨htr,hpd⟩ := Trace.rates hd hc hC hu (hNr (IV.n0 l) m (by omega))
    P hp₁ hp₂ hf B ρ hr ht hb'
  have hfin := Trace.finite P hp₁ hp₂ (by linarith [hu.1]) B ρ hr ht hb'
  refine ⟨hmS,hp',(div_le_div_of_nonneg_right hp' (IV.eta_pos hl m).le).trans_lt
    (hrate l hl (hδ.trans_le (min_le_left _ _)) m hm),
    hfin, (Trace.mk P E ρ).exposure, Trace.used P hp₁ hp₂ (by linarith [hu.1]) B ρ hr ht hb',
    ⟨htr,hpd,(Trace.mk P E ρ).clearing,(Trace.mk P E ρ).cutoff⟩,han,href,fun h4 => by omega,?_⟩
  filter_upwards [hfin (Trace.first d m (P.n₀+1))] with ω hw
  exact (Trace.mk P E ρ).starts ω hw

/-- The old shape, without the reference form. -/
theorem exact_finite_inputs (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    FiniteInputs d e := by
  obtain ⟨F,c,ch,C,hc,hch,hC,q,hq,K,hK,h⟩ := exact_every_inputs d hd e he
  refine ⟨F,c,ch,C,hc,hch,hC,q,hq,K,hK,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,h⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro _ l hl hs E hE m hm
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h l hl hs E hE m hm
  refine ⟨h1,h2,h3,h4,h5,h6,fun P hp hu hf => ?_⟩
  obtain ⟨hlaw,ρ,hρ,g1,g2,g3,g4,g5,g6,g7,g8,-,g9⟩ := h7 P hp hu hf
  exact ⟨hlaw,ρ,hρ,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩

end IV
