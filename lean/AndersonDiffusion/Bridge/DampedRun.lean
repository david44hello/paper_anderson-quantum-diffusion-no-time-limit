-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Bridge.DampedActive
public import AndersonDiffusion.Bridge.DampedRoot
public import QuantumEscape.IVOmitted_v001
public import QuantumEscape.H21Checks_v001

/-!
# A completed run of the construction gives `DampedPoint`

The construction runs at the damping `η = κ u / 4ᵐ` with a ratio `κ` in `[1/3, 4/3]`, as in (2.1).
Outside the null set of singular principal submatrices, every completed run gives `DampedPoint`.
The mean loss, that is the number of the terminal sites with their spectral weight, is the sum of
the losses of the sites, which Lemma 2.2 bounds.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
variable [AndersonAC.S78.Ratio]

namespace AndersonDiffusion.Bridge

open MeasureTheory
open AndersonAC.AgentS78 AndersonAC.S78
open OAI.Anderson (sideLength periodicHamiltonian)

variable {d m : ℕ} (R : IV.Trace d m) {F : IV.Factors}

/-- Outside the null set the torus matrix and its terminal block are invertible. -/
theorem units_of_run {g : ℝ} (hc : OAI.Anderson.scaleCoupling R.P.n₀ R.P.u = g) {ω : R.Ω}
    (hx : ω ∉ exceptionalSet (d := d) (m := m) R.P.n₀ R.P.u R.E R.M) :
    IsUnit (Fixed.torusMatrix (Walk.shiftedPotential g R.E (trueConfig ω))) ∧
      ∀ A : Finset (Torus d m), IsUnit (AndersonAC.S9.compress A
        (Fixed.torusMatrix (Walk.shiftedPotential g R.E (trueConfig ω)))) := by
  classical
  have hB : trueShifted R.P.n₀ R.P.u R.E (trueConfig ω) =
      Fixed.torusMatrix (Walk.shiftedPotential g R.E (trueConfig ω)) := by
    rw [shifted_matrix]
    unfold trueShifted
    rw [hc]
  have hall : ∀ U : Finset (Torus d m), IsUnit ((trueShifted R.P.n₀ R.P.u R.E (trueConfig ω)).submatrix
      (fun i : {i // i ∈ U} => i.val) (fun i : {i // i ∈ U} => i.val)) := by
    by_contra h
    exact hx h
  rw [hB] at hall
  refine ⟨?_, hall⟩
  exact (Matrix.isUnit_submatrix_equiv (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i)
    (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i)).1 (hall Finset.univ)

/-- At the first boundary the diagonal of the damped inverse is the damping `ρ`. -/
theorem first_diagonal (hn : R.P.n₀ ≤ m) (ha : R.Analytic F) {ω : R.Ω}
    (hx : ω ∉ exceptionalSet (d := d) (m := m) R.P.n₀ R.P.u R.E R.M) (hω : ω ∈ IV.completed R.P R.E R.ρ) :
    ∀ i, (initialEndpoint d m R.E (stageScale R.P.u R.P.n₀ m) R.ρ).g i i = R.ρ := by
  have hlive : R.time (IV.Trace.first d m (R.P.n₀ + 1)) ω ≠ ⊤ :=
    R.prior (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) hω.1
  have hpre : R.boundary R.P.n₀ ω = R.init := R.preamble _ le_rfl ω hlive
  have hs := (ha.2 ω hx).1 R.P.n₀ le_rfl hn hlive (by rw [hpre]; rfl)
  rw [hpre] at hs
  intro i
  exact (hs.1.1 i (Finset.mem_univ i)).1

/-- Every completed run outside the null set gives `DampedPoint`, if the powers of the damping in
the bounds of the construction are small. -/
theorem point_of_run {g η t₀ ε ε₀ : ℝ} (hm : 1 ≤ m) (hn : R.P.n₀ ≤ m) (hu : R.P.u ∈ Set.Ioc (1 / 4 : ℝ) 1)
    (hc : OAI.Anderson.scaleCoupling R.P.n₀ R.P.u = g) (hη : dampHeight m R.P.u = η)
    (ht₀ : stageScale R.P.u R.P.n₀ m = t₀) (ha : R.Analytic F) (hR : R.Reference F)
    (h1 : F.B * η ^ (0.42 * AndersonAC.S78.delta) ≤ ε₀ / 2) (h2 : F.B * t₀ ^ (0.35 * AndersonAC.S78.delta) ≤ ε₀ / 2)
    (h3 : F.B * t₀ ^ (0.10 * AndersonAC.S78.delta) ≤ ε₀) (h4 : ε₀ ≤ 1) (hε : ε₀ ≤ ε) {ω : R.Ω}
    (hx : ω ∉ exceptionalSet (d := d) (m := m) R.P.n₀ R.P.u R.E R.M) (hω : ω ∈ IV.completed R.P R.E R.ρ) :
    R.ρ = (∑ q : Fin d → ZMod (sideLength m), gridPropagator R.E t₀ R.ρ q) / (sideLength m : ℂ) ^ d ∧
      F.p ≤ R.ρ.im ∧ ‖R.ρ‖ ≤ F.P + 1 ∧
      Walk.DampedPoint F.p (F.P + 1) ε η R.E t₀ R.ρ (Walk.shiftedPotential g R.E (trueConfig ω))
        (R.outcome ω).endpoint.active (R.boundary m ω).r := by
  classical
  obtain ⟨hsb, hlast, -, hreal⟩ := (ha.2 ω hx).2 hω
  obtain ⟨⟨hpos, -, -⟩, -, hmask, -, hdamp, hker, -⟩ := hlast
  obtain ⟨⟨hρ, -⟩, -, hlag, hreset, hform⟩ := hR ω hx hω
  have hdiag := first_diagonal R hn ha hx hω
  obtain ⟨hunit, hterm⟩ := units_of_run R hc hx
  rw [hη] at hpos hdamp hker hlag hform
  rw [ht₀] at hreset hform hdiag
  have ht0 : 0 < t₀ := by rw [← ht₀]; exact stageScale_pos' hu _ _
  have hρ0 : 0 < R.ρ.im := F.hp.trans_le hρ
  have hηt : η ≤ t₀ := by
    rw [← ht₀, ← hη]
    have h0 : 0 < R.P.u := by linarith [hu.1]
    have h5 : 0 ≤ R.P.u / (4 : ℝ) ^ R.P.n₀ := by positivity
    unfold stageScale dampHeight
    linarith
  have hr : ∀ i ∈ (R.outcome ω).endpoint.active, F.p ≤ ((R.boundary m ω).r i).im ∧ ‖(R.boundary m ω).r i‖ ≤ F.P := by
    intro i hi
    have h := hsb.1.1 i (by rw [← hmask]; exact hi)
    exact ⟨h.2.1, h.2.2.2⟩
  have hε0 : 0 ≤ ε₀ / 2 := le_trans (mul_nonneg F.hB.le (Real.rpow_nonneg hpos.le _)) h1
  have hclose : ∀ i, ‖(R.boundary m ω).r i - R.ρ‖ ≤ ε₀ / 2 := fun i => (hreset i).trans h2
  have hnorm : ‖R.ρ‖ ≤ F.P + 1 := by
    have hcard := hsb.1.2.2.2.2.1
    have hne : (R.boundary m ω).endpoint.active.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [h0, Finset.card_empty] at hcard
      have : 0 < Fintype.card (Torus d m) := Fintype.card_pos
      omega
    obtain ⟨i, hi⟩ := hne
    have h5 := (hr i (by rw [hmask]; exact hi)).2
    calc ‖R.ρ‖ = ‖(R.boundary m ω).r i - ((R.boundary m ω).r i - R.ρ)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖(R.boundary m ω).r i‖ + ‖(R.boundary m ω).r i - R.ρ‖ := norm_sub_le _ _
      _ ≤ F.P + 1 := add_le_add h5 ((hclose i).trans (by linarith))
  refine ⟨initial_root hm ht0 hρ0 hdiag, hρ, hnorm, ?_⟩
  have hstate : ActiveState (Walk.shiftedPotential g R.E (trueConfig ω)) (R.outcome ω).endpoint
      (R.boundary m ω).r η := by
    refine ⟨hunit, hterm _, ?_, hdamp, hpos, fun i hi => F.hp.trans_le (hr i hi).1⟩
    unfold TrueSchurIdentity trueShifted at hreal
    rw [hc, ← shifted_matrix] at hreal
    exact hreal
  refine hstate.point (fun i hi => ⟨(hr i hi).1, (hr i hi).2.trans (by linarith), (hclose i).trans (by linarith)⟩)
    (fun i hi => ?_) hker fun y hy => ?_
  · calc ‖(R.outcome ω).endpoint.g i i - R.ρ‖
        = ‖((R.outcome ω).endpoint.g i i - (R.boundary m ω).r i) + ((R.boundary m ω).r i - R.ρ)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ε₀ / 2 + ε₀ / 2 := (norm_add_le _ _).trans (add_le_add ((hlag i hi).trans h1) (hclose i))
      _ ≤ ε := by linarith
  · have hf := hform y hy
    have hX : 0 ≤ refForm d m R.E t₀ R.ρ (η / t₀) y :=
      refForm_nonneg (div_nonneg hpos.le ht0.le) ((div_le_one ht0).2 hηt) y
    rw [refForm_eq hm ht0 hρ0 hdiag] at hf hX
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hX).trans hf.1,
      hf.2.trans (mul_le_mul_of_nonneg_right (by linarith) hX)⟩

/-- The weight `R.weight` of the construction is the imaginary part of the diagonal of the resolvent
on the torus. -/
theorem weight_eq (g t : ℝ) (i : Torus d m) (ω : R.Ω) :
    (Fixed.torusGreen (Walk.shiftedPotential g R.E (trueConfig ω)) t i i).im = R.weight g t i ω := by
  unfold Fixed.torusGreen IV.Trace.weight AndersonAC.S9.scalarQ AndersonAC.S9.matrixResolvent
  rw [shifted_matrix, add_smul, sub_sub]

/-- On a completed run the loss is the sum of the losses of the sites. -/
theorem loss_eq (g t : ℝ) {ω : R.Ω} (hω : ω ∈ IV.completed R.P R.E R.ρ) :
    (((R.outcome ω).endpoint.active)ᶜ.card : ℝ) +
        Fixed.lossSum (Walk.shiftedPotential g R.E (trueConfig ω)) t (R.outcome ω).endpoint.active =
      ∑ i, R.perSite g t i ω := by
  classical
  have h1 : ∀ i, R.perSite g t i ω =
      if i ∈ ((R.outcome ω).endpoint.active)ᶜ then 1 + R.weight g t i ω else 0 := by
    intro i
    simp [IV.Trace.perSite, IV.Trace.lost, Set.indicator, hω]
  simp_rw [h1]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold Fixed.lossSum
  simp_rw [weight_eq]

/-- If the mean loss of every site is at most `ε`, the mean loss on the good event is at most
`ε L^d`. -/
theorem loss_of_run {g t ε : ℝ} (hS : MeasurableSet (IV.completed R.P R.E R.ρ))
    (h : ∀ i, Integrable (R.perSite g t i) R.μ ∧ ∫ ω, R.perSite g t i ω ∂R.μ ≤ ε) :
    ∫ ω in IV.completed R.P R.E R.ρ, ((((R.outcome ω).endpoint.active)ᶜ.card : ℝ) +
        Fixed.lossSum (Walk.shiftedPotential g R.E (trueConfig ω)) t (R.outcome ω).endpoint.active) ∂R.μ ≤
      ε * (sideLength m : ℝ) ^ d := by
  rw [setIntegral_congr_fun hS fun ω hω => loss_eq R g t hω,
    integral_finsetSum _ fun i _ => (h i).1.integrableOn]
  have h0 : ∀ i, ∫ ω in IV.completed R.P R.E R.ρ, R.perSite g t i ω ∂R.μ = ∫ ω, R.perSite g t i ω ∂R.μ := fun i =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω =>
      Set.indicator_of_notMem (fun hl : ω ∈ R.lost i => hω hl.1) _
  simp_rw [h0]
  refine (Finset.sum_le_sum fun i _ => (h i).2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, OAI.Anderson.torus_card, mul_comm]
  push_cast
  rfl

/-- The active sites on the good event are measurable. -/
theorem active_measurable (hS : MeasurableSet (IV.completed R.P R.E R.ρ)) (i : Torus d m) :
    MeasurableSet {ω : R.Ω | ω ∈ IV.completed R.P R.E R.ρ ∧ i ∈ (R.outcome ω).endpoint.active} := by
  have h : {ω : R.Ω | ω ∈ IV.completed R.P R.E R.ρ ∧ i ∈ (R.outcome ω).endpoint.active} =
      IV.completed R.P R.E R.ρ \ R.lost i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, IV.Trace.lost, Set.mem_inter_iff, not_and, not_not]
    exact ⟨fun hx => ⟨hx.1, fun _ => hx.2⟩, fun hx => ⟨hx.1, hx.2 hx.1⟩⟩
  rw [h]
  exact hS.diff (R.mlost hS i)

/-- If the good event has positive probability, there is a completed run outside the null set. -/
theorem exists_run (ha : R.Analytic F) (h : R.μ.real (IV.completed R.P R.E R.ρ)ᶜ < 1) :
    ∃ ω : R.Ω, ω ∉ exceptionalSet (d := d) (m := m) R.P.n₀ R.P.u R.E R.M ∧ ω ∈ IV.completed R.P R.E R.ρ := by
  by_contra hno
  push Not at hno
  have h1 : ∀ᵐ ω ∂R.μ, ω ∈ (IV.completed R.P R.E R.ρ)ᶜ := by
    filter_upwards [ha.1] with ω hx
    exact hno ω hx
  have h2 : R.μ (IV.completed R.P R.E R.ρ)ᶜ = 1 :=
    (measure_congr (Filter.eventuallyEqSet_univ.2 h1)).trans measure_univ
  unfold Measure.real at h
  rw [h2] at h
  simp at h

end AndersonDiffusion.Bridge
