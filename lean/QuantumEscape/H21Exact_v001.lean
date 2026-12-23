-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H21Law_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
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
namespace IV.Trace
variable {d m : ℕ} (R : Trace d m)

theorem finite {n₀ : ℕ} {u E Cr cp cg c : ℝ} (P : TilePlan d m)
    (hn : P.n₀ = n₀) (hu : P.u = u) (hpos : 0 < u)
    (B : BoxInvariant d m n₀ u E Cr cp cg c P) (ρ : ℂ)
    (hr : B.rec₀ = IV.start P E ρ) (ht : B.ts₀ = initScratch B.rec₀)
    (hb : B.cl₀ = clearInitScratch 0 P.u (site₀ d m) B.rec₀) :
    ∀ n, ∀ᵐ ω ∂(Trace.mk P E ρ).μ, (Trace.mk P E ρ).time n ω ≠ ⊤ := by
  subst hn hu
  have h := runOps_finite_det_tv P B.ts₀ B.cl₀ (clrOf P.n₀ P.u) B.rec₀
    (fun j y => clearingBlock_measurable P.n₀ j P.u y)
    (fun j y M S => clearingBlock_orders P.n₀ j P.u y M S)
    (fun j y M S => clearingBlock_aux P.n₀ j P.u y M S)
    tileQueryStatement_proof
    (fun j y x k ω hk hh => clr_query P.n₀ j P.u y _ x k ω hk hh)
    tileHaltPatternStatement_proof (clearingHaltBound d m P.u)
    (fun j y x k ω hk => clr_halts P.n₀ j P.u y _ x k ω hk) hpos E B.Inv B.hInv0
    B.hInv B.hTV0 B.hTV B.ε B.hε0 B.hε B.hhalt
  rw [ht,hb,hr] at h
  exact h
end IV.Trace

namespace IV
omit [AndersonAC.S78.Ratio] in
/-- Simultaneous H2(1) and H2(3), the same source, initialization, plan and run.
The early stopping times are finite a.s. with respect to the full source law. -/
theorem exact_exposure (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    WithExposure d e := by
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
  exact ⟨hmS,hp',(div_le_div_of_nonneg_right hp' (IV.eta_pos hl m).le).trans_lt
    (hrate l hl (hδ.trans_le (min_le_left _ _)) m hm),
    Trace.finite P hp₁ hp₂ (by linarith [hu.1]) B ρ hr ht hb', (Trace.mk P E ρ).exposure⟩

end IV
