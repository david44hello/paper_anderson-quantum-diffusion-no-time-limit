-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Fixed.ActiveBridge
public import AndersonDiffusion.Fixed.RecoveredSites
public import AndersonDiffusion.Fixed.LateLoss
public import QuantumEscape.UnitRatio_v001

/-!
# What one completed run gives for both tails

`kept_of_run` finds in every completed run the terminal sites that can be recovered, as in
Lemma 5.1. The sites that are neither active nor recovered were lost after the stage `J`, and there
`Im G_{ii}` is at most `M` plus its part above `M`. The other lemmas prepare the sum of the two
tails in the proof of Proposition 5.4.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Fixed

open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open OAI.Anderson (TorusConfiguration sideLength periodicHamiltonian torusLaw)
open AndersonAC.S2 (sourcesLaw)
open IV.Trace (first)

variable {d m : ℕ}

/-- For `s > 0`: if the weight is at most one and lives on differences that are small or large, the sum of all
columns is at most the sum of the near and the far tail. -/
theorem columns_split (g E : ℝ) {s : ℝ} (hs : 0 < s) (ω : TorusConfiguration d m) {W : Torus d m → ℝ}
    (h1 : ∀ q, W q ≤ 1) {ρ : ℕ} {ρ' : ℝ}
    (hW : ∀ q, W q ≠ 0 → (∀ l, |((q l).valMinAbs : ℝ)| ≤ ρ) ∨ ∃ l, ρ' ≤ |((q l).valMinAbs : ℝ)|) :
    ∑ y, columnSum g E s W ω y ≤
      s * ∑ x, ∑ y, (if ∀ l, |((x l - y l).valMinAbs : ℝ)| ≤ ρ then
          ‖torusGreen (shiftedPotential g E ω) s x y‖ ^ 2 else 0) +
        s * ∑ x, ∑ y, (if ∃ l, ρ' ≤ |((x l - y l).valMinAbs : ℝ)| then
          ‖torusGreen (shiftedPotential g E ω) s x y‖ ^ 2 else 0) := by
  classical
  unfold columnSum
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hs.le
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  simp_rw [torusGreen_eq]
  have hsq : 0 ≤ ‖torusEntry g E s ω x y‖ ^ 2 := by positivity
  by_cases h0 : W (x - y) = 0
  · rw [h0, zero_mul]
    split_ifs <;> positivity
  · have hle : W (x - y) * ‖torusEntry g E s ω x y‖ ^ 2 ≤ ‖torusEntry g E s ω x y‖ ^ 2 :=
      mul_le_of_le_one_left hsq (h1 _)
    rcases hW _ h0 with h | h
    · simp only [Pi.sub_apply] at h
      rw [ite_eq_left h]
      split_ifs <;> linarith
    · simp only [Pi.sub_apply] at h
      rw [ite_eq_left h]
      split_ifs <;> linarith

/-- For `M ≥ 0` and `β ≥ 0`: if `β i = 1` at all sites outside `T`, the loss outside `T` is at most the sum of
`M β i` and of the part of `Im G_{ii}` above `M` over all sites. -/
theorem loss_le (g E s : ℝ) (ω : TorusConfiguration d m) (T : Finset (Torus d m))
    {M : ℝ} (hM : 0 ≤ M) (β : Torus d m → ℝ) (hβ : ∀ i, 0 ≤ β i) (hT : ∀ i, i ∉ T → β i = 1) :
    lossSum (shiftedPotential g E ω) s T ≤ ∑ i, (M * β i + max 0 (torusIm g E s ω i - M)) := by
  rw [lossSum_eq]
  have hn : ∀ i, 0 ≤ M * β i + max 0 (torusIm g E s ω i - M) := fun i =>
    add_nonneg (mul_nonneg hM (hβ i)) (le_max_left _ _)
  refine (Finset.sum_le_sum fun i hi => ?_).trans
    (Finset.sum_le_univ_sum_of_nonneg hn)
  rw [hT i (Finset.mem_compl.1 hi), mul_one]
  linarith [le_max_right (0 : ℝ) (torusIm g E s ω i - M)]

/-- For `u > 1/4`, `rankBound J` is larger than `2 t_J^(-1.03)`, the bound for the length of a chain of
terminal sites after the stage `J`. -/
theorem rank_scale {u : ℝ} (hu : 1 / 4 < u) (J m : ℕ) :
    0 ≤ stageScale u J m ^ (-1.03 : ℝ) ∧ 2 * stageScale u J m ^ (-1.03 : ℝ) < (rankBound J : ℝ) := by
  have h4 : (0 : ℝ) < 4 ^ (J + 1) := by positivity
  have hu0 : 0 < u := by linarith
  have ht : ((4 : ℝ) ^ (J + 1))⁻¹ ≤ stageScale u J m := by
    rw [IV.stage_unit]
    have h1 : ((4 : ℝ) ^ (J + 1))⁻¹ ≤ u / 4 ^ J := by
      rw [pow_succ, mul_inv, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 0 ≤ u / 4 ^ m := by positivity
    linarith
  have ht0 : 0 < stageScale u J m := lt_of_lt_of_le (by positivity) ht
  refine ⟨Real.rpow_nonneg ht0.le _, ?_⟩
  have h1 : stageScale u J m ^ (-1.03 : ℝ) ≤ 16 ^ (J + 1) := by
    calc stageScale u J m ^ (-1.03 : ℝ) ≤ (((4 : ℝ) ^ (J + 1))⁻¹) ^ (-1.03 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) ht (by norm_num)
      _ = ((4 : ℝ) ^ (J + 1)) ^ (1.03 : ℝ) := by
          rw [Real.inv_rpow h4.le, Real.rpow_neg h4.le, inv_inv]
      _ ≤ ((4 : ℝ) ^ (J + 1)) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)
      _ = 16 ^ (J + 1) := by
          rw [Real.rpow_two, ← pow_mul, mul_comm, pow_mul]
          norm_num
  unfold rankBound
  push_cast
  linarith

section Run

variable (R : IV.Trace d m) {F : IV.Factors}

/-- In every completed run outside a null set, on a large torus, there are recovered sites as in `Recoverable`, and at every site that is
neither active nor recovered the event `lateEvent` occurs. -/
theorem kept_of_run (hd : 3 ≤ d) (j₀ : Fin d) (hu : 1 / 4 < R.P.u) (ha : R.Analytic F) {J : ℕ} (h0 : R.P.n₀ < J)
    (hJ : J + 1 ≤ m / 2) (hL : 4 * rankBound J + 8 ≤ sideLength m) {ω : R.Ω}
    (hx : ω ∉ exceptionalSet (d := d) (m := m) R.P.n₀ R.P.u R.E R.M) (hω : ω ∈ IV.completed R.P R.E R.ρ) :
    ∃ (K' : Finset (Torus d m)) (rank : Torus d m → ℕ),
      Recoverable j₀ (rankBound J) (R.outcome ω).endpoint.active K' rank ∧
      ∀ i, i ∉ (R.outcome ω).endpoint.active ∪ K' → ω ∈ lateEvent R J (2 * ((rankBound J : ℝ) + 1)) i := by
  classical
  have ht : R.time (first d m (m + 2)) ω ≠ ⊤ := hω.1
  obtain ⟨hlive, hab⟩ := boundary_live R hJ ω ht
  have hs := (ha.2 ω hx).1 J h0.le (by omega) hlive hab
  have hmetric := hs.1.2.2.2.2.2.1
  set Z := Finset.univ \ (R.boundary J ω).endpoint.active with hZ
  obtain ⟨hℓ, hn⟩ := rank_scale hu J m
  obtain ⟨rank, hr1, hr2⟩ := terminal_rank j₀ Z _ (rankBound J) hℓ hn hL hmetric
  refine ⟨keptSites (R.outcome ω).endpoint.active Z rank, rank,
    kept_recoverable j₀ _ Z rank hr1 hr2, fun i hi => ?_⟩
  rw [Finset.mem_union, not_or] at hi
  obtain ⟨z, hzA, hzZ, hz⟩ := lost_near _ Z rank hr1 i hi.1 hi.2
  have hzJ : z ∈ (R.boundary J ω).endpoint.active := by
    by_contra h
    exact hzZ (by rw [hZ]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩)
  refine Set.mem_iUnion₂.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · unfold physicalDistance
    exact_mod_cast hz
  · rcases late_loss R hd h0 hJ ω ht z hzJ hzA with h | ⟨j, hj, h⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hj, h⟩)

/-- The final state of a completed run has the properties of `FinalState` for the operator
`H - E`. -/
theorem finalState_of_run {l CA : ℝ} (hc : OAI.Anderson.scaleCoupling R.P.n₀ R.P.u = l)
    (hη : OAI.Anderson.scaleHeight m R.P.u = IV.eta l m) (hs : 0 < IV.eta l m) (hs1 : IV.eta l m ≤ 1)
    (hCA : 0 < CA) (ha : R.Analytic F) (hlag : R.Lagged CA) {ω : R.Ω}
    (hx : ω ∉ exceptionalSet (d := d) (m := m) R.P.n₀ R.P.u R.E R.M) (hω : ω ∈ IV.completed R.P R.E R.ρ) :
    FinalState (shiftedPotential l R.E (trueConfig ω)) (R.outcome ω).endpoint (R.outcome ω).r (IV.eta l m)
      F.p F.P (F.P + CA) := by
  classical
  obtain ⟨hsb, hlast, -, hreal⟩ := (ha.2 ω hx).2 hω
  obtain ⟨-, -, hmask, hr, hdamp, -⟩ := hlast
  have hB : trueShifted R.P.n₀ R.P.u R.E (trueConfig ω) = torusMatrix (shiftedPotential l R.E (trueConfig ω)) := by
    rw [torusMatrix_eq]
    unfold trueShifted
    rw [hc]
  unfold TrueSchurIdentity at hreal
  have hall : ∀ U : Finset (Torus d m), IsUnit ((trueShifted R.P.n₀ R.P.u R.E (trueConfig ω)).submatrix
      (fun i : {i // i ∈ U} => i.val) (fun i : {i // i ∈ U} => i.val)) := by
    by_contra h
    exact hx h
  rw [hB] at hreal hall
  rw [IV.damp_unit, hη, ← hr] at hdamp
  have hdiag : ∀ i ∈ (R.outcome ω).endpoint.active,
      F.p ≤ ((R.outcome ω).r i).im ∧ ‖(R.outcome ω).r i‖ ≤ F.P := by
    intro i hi
    rw [hr]
    have h := hsb.1.1 i (by rw [← hmask]; exact hi)
    exact ⟨h.2.1, h.2.2.2⟩
  refine ⟨?_, hall _, hreal, hdamp, hdiag, fun i hi => ?_⟩
  · have h := hall Finset.univ
    exact (Matrix.isUnit_submatrix_equiv (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i)
      (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i)).1 h
  · have h := hlag ω hx hω i hi
    rw [← hr, hη] at h
    have h1 : CA * IV.eta l m ^ (0.42 * AndersonAC.S78.delta) ≤ CA :=
      mul_le_of_le_one_right hCA.le (Real.rpow_le_one hs.le hs1 (by unfold AndersonAC.S78.delta; norm_num))
    have h2 := (hdiag i hi).2
    calc ‖(R.outcome ω).endpoint.g i i‖
        = ‖((R.outcome ω).endpoint.g i i - (R.outcome ω).r i) + (R.outcome ω).r i‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)

end Run

end AndersonDiffusion.Fixed
