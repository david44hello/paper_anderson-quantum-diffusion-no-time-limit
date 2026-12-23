-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Target_v001
@[expose] public section
/- Appendix G. Adapted from Yao Xu, cadamcat/anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. See source notices. -/
open MeasureTheory Filter AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw)
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace AndersonAC.AgentS78
open AndersonAC.S78
open AndersonAC.S45 (splitPorts initialPorts reserves)
open scoped Matrix.Norms.L2Operator
variable {d m : ℕ}

theorem reserveTransport (hT : SweepTransportFullStatement d)
    (hTail : SweepRowTailFullStatement d) :
    ∀ cP CP cL CL C₀ : ℝ, 0 < cP → cP ≤ CP → 0 < cL → 0 < CL → 0 < C₀ → ∀ C : ℝ, 1 ≤ C →
    ∃ CA > (0 : ℝ), ∃ t0 > (0 : ℝ),
    ∀ [AndersonAC.S78.Ratio], ∀ (Cb : ℝ) (m n₀ : ℕ) (u E : ℝ) (ρ : ℂ) (P : TilePlan d m) (x : RunRecord d m),
    P.n₀ = n₀ → P.u = u → u ∈ Set.Ioc (1 / 4 : ℝ) 1 → n₀ ≤ m →
    sweepScale u m (m + 1) < t0 →
    StageBounds d m n₀ m u cP CP cL CL C₀ x.endpoint x.r →
    TileSweepCore C P (m + 1) n₀ u E ρ Cb Finset.univ x →
    IsDampedEndpoint (sweepEndMapTheta (sweepTheta P.u m (m + 1)) x).endpoint x.r
      (AndersonAC.S78.dampHeight m u) ∧
    (sweepEndMapTheta (sweepTheta P.u m (m + 1)) x).endpoint.active = x.endpoint.active ∧
    (∀ y, neutral x.endpoint.active y →
      let t := stageScale u m m
      let h := AndersonAC.S78.dampHeight m u
      let z := (sweepEndMapTheta (sweepTheta P.u m (m+1)) x).endpoint
      let target := stageTarget x.endpoint x.r t h x.endpoint.active y
      (1 - CA * t ^ (0.10 * delta)) * target ≤ Xof z x.r h y ∧
        Xof z x.r h y ≤ (1 + CA * t ^ (0.10 * delta)) * target) ∧
    (∀ i ∈ (sweepEndMapTheta (sweepTheta P.u m (m + 1)) x).endpoint.active,
      ‖(sweepEndMapTheta (sweepTheta P.u m (m + 1)) x).endpoint.g i i - x.r i‖ ≤
        4 * CA * AndersonAC.S78.dampHeight m u ^ (0.42 * delta)) := by
  intro cP CP cL CL C₀ hcP hCP hcL hCL hC₀ C hC
  obtain ⟨Crow, hCrow, tT, htT, hR'⟩ :=
    sweepReserveRowFull_of_tails hTail cP CP cL CL C₀ hcP hCP hcL hCL hC₀ C hC
  set Cs : ℝ := max (max CP (1 / cP)) Crow with hCs_def
  have hCs1 : 1 ≤ Cs := le_trans hCrow (le_max_right _ _)
  obtain ⟨C', hC', ts, hts, hsw⟩ := sweep_from_S45 Cs hCs1
  obtain ⟨tP, htP, hscale⟩ := AgentS78send.exists_positiveScale (2 * Cs) (by linarith)
  refine ⟨C', hC', min tT (min ts tP), lt_min htT (lt_min hts htP),
    fun Cb m n₀ u E ρ P x hn hu' hu hnm hsmall hSB hcore => ?_⟩
  have hpiv := hcore.pivots_some
  subst hn hu'
  have hSB' : StageBounds d m P.n₀ (m + 1 - 1) P.u cP CP cL CL C₀ x.endpoint x.r := by
    rwa [Nat.add_sub_cancel]
  have hts_eq := sweepScale_final P.u m
  have hu0 : 0 < P.u := lt_trans (by norm_num) hu.1
  have hθr := sweepTheta_range hu0 (Nat.succ_pos m) le_rfl
  have ht : 0 < stageScale P.u m m := stageScale_pos' hu m m
  have hη : sweepTheta P.u m (m + 1) * stageScale P.u m m = AndersonAC.S78.dampHeight m P.u := by
    rw [← hts_eq]; exact finalSweep_height hu0 m
  set t := stageScale P.u m m with ht_def
  set θ := sweepTheta P.u m (m + 1) with hθ_def
  have hθ1 : 1 / 4 ≤ θ := hθr.1
  have hθ2 : θ ≤ 5 / 8 := hθr.2.trans (by norm_num)
  have hθpos : 0 < θ := by linarith
  have hθlt : θ < 1 := by linarith
  have hsmall' : t < ts := by
    rw [← hts_eq]; exact lt_of_lt_of_le hsmall ((min_le_right _ _).trans (min_le_left _ _))
  have hsmallP : t < tP := by
    rw [← hts_eq]; exact lt_of_lt_of_le hsmall ((min_le_right _ _).trans (min_le_right _ _))
  -- old endpoint: damped at `t_m`
  have hDo : IsDampedEndpoint x.endpoint x.r t := by
    have := hcore.hist.damped (by omega : P.n₀ ≤ m + 1 - 1)
    rwa [Nat.add_sub_cancel] at this
  -- live set at the end and the active set of the post-sweep endpoint
  have hlive := hcore.live_end
  have hact : (sweepEndMapTheta θ x).endpoint.active = x.endpoint.active :=
    sweepEndActive_eq hlive
  -- post-sweep endpoint damped at `θ t = η`
  have hwf : x.sweep.wellFormed t (portR θ x.r) := by
    have := hcore.wellFormed; rwa [hts_eq] at this
  have hDs : IsDampedEndpoint (sweepEndMapTheta θ x).endpoint x.r (θ * t) :=
    sweepEndMapTheta_isDamped x x ht hθpos hθlt hDo rfl hwf hcore.start_lift
      (pivot_bit_of_ne_none hcore hpiv) hlive
  -- the transported sweep
  obtain ⟨n, e, q, h1, h2, h3, h4, h5, h6, h7, h9⟩ :=
    hT C Cb Crow m P.n₀ P.u E ρ P (m + 1) x rfl rfl hu (by omega) le_rfl hcore
      (hR' m P.n₀ P.u E ρ P (m + 1) Cb x rfl rfl hu (by omega) le_rfl
        (lt_of_lt_of_le hsmall (min_le_left _ _)) hSB' hcore)
  rw [hts_eq] at h1 h6 h7 h9
  -- old-state facts from the stage bounds at `m`
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := sweep_prestate (n₀ := P.n₀) x.endpoint x.r hcP hDo hu e hSB
  have hCmax : max CP (1 / cP) ≤ Cs := le_max_left _ _
  have hpos_max : 0 < max CP (1 / cP) := lt_of_lt_of_le hcP (le_trans hCP (le_max_left _ _))
  have hoS : ∀ i, (toS45 (sweepEndMapTheta θ x).endpoint x.r
        (e.trans (Equiv.subtypeEquivRight (fun y => by rw [hact])))).r i =
        (toS45 x.endpoint x.r e).r i ∧
      ‖(toS45 x.endpoint x.r e).r i‖ ≤ Cs ∧ 1 / Cs ≤ (toS45 x.endpoint x.r e).p i ∧
      (toS45 x.endpoint x.r e).p i ≤ Cs := by
    intro i
    obtain ⟨a1, a2, a3⟩ := p1 i
    refine ⟨rfl, a1.trans hCmax, le_trans ?_ a2, a3.trans hCmax⟩
    exact one_div_le_one_div_of_le hpos_max hCmax
  -- the final reserve block is `√θ` times the post-sweep matrix
  have hend : ∀ i k : Fin n, (q.state q.length).g (i, true) (k, true) =
      Real.sqrt θ * (toS45 (sweepEndMapTheta θ x).endpoint x.r
        (e.trans (Equiv.subtypeEquivRight (fun y => by rw [hact])))).g i k := by
    intro i k
    rw [h5]
    have hsq : (Real.sqrt θ : ℂ) ≠ 0 := by
      have : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθpos
      exact_mod_cast this.ne'
    have hi : (e i).val ∈ sweepEndActive x := by rw [sweepEndActive_eq hlive]; exact (e i).2
    have hk : (e k).val ∈ sweepEndActive x := by rw [sweepEndActive_eq hlive]; exact (e k).2
    simp only [toS45, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, sweepEndMapTheta,
      sweepEndMatrixTheta]
    rw [ite_eq_left ⟨hi, hk⟩]
    field_simp
    rfl
  -- the reserve-row cap with the larger constant
  have hrow : ∀ i, ((q.state q.length).ambient ((splitPorts (Fin n) θ).liftState
        (toS45 x.endpoint x.r e)).r).fourthRow t reserves (i, true) ≤
      (θ ^ 2 + Cs * S45.power t (S45.delta / 2000)) * S45.rowCap t := by
    intro i
    refine (h9 i).trans ?_
    have hp : 0 ≤ S45.power t (S45.delta / 2000) := Real.rpow_nonneg ht.le _
    have hr : 0 ≤ S45.rowCap t := Real.rpow_nonneg ht.le _
    have : Crow ≤ Cs := le_max_right _ _
    exact mul_le_mul_of_nonneg_right (by nlinarith) hr
  -- per-step positivity from validity at every prefix
  have hCs0 : 0 < Cs := lt_of_lt_of_le one_pos hCs1
  obtain ⟨hK0, hbroad⟩ := liftOld_facts (toS45 x.endpoint x.r e) t θ Cs hθ1 hθ2 hCs0
    (fun i => (hoS i).2) p2 p6
  have hamb : (q.state 0).ambient ((splitPorts (Fin n) θ).liftState (toS45 x.endpoint x.r e)).r =
      (splitPorts (Fin n) θ).liftState (toS45 x.endpoint x.r e) := by
    unfold S45.LiveState.ambient
    rw [h2, AgentS45.mask_univ, h3]
  have h8 := AgentS78send.seq_step_positive q t _ _ (2 * Cs) (by linarith)
    (hscale t ht hsmallP) h1 h2 (by rw [hamb]; exact hK0) hbroad h6 h7
  have H := hsw n t θ x.endpoint (sweepEndMapTheta θ x).endpoint x.r hact e _ _ rfl rfl q
    hDo hDs ht hsmall' hθ1 hθ2 hoS p2 p3 p4 p5 p6 h1 h2 h3 h4 hend h6 h8 (h7 _ le_rfl) hrow

  have haff := H.1.1
  have hlag := H.2.2
  rw [hη] at hDs haff hlag
  exact ⟨hDs,hact,haff,hlag⟩

end AndersonAC.AgentS78
