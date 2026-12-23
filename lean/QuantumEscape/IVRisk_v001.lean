-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVBirth_v001
public import QuantumEscape.H22Link_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
/- Adapted from Yao Xu's AndersonAC.AgentS78.Construction at 27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace IV.Trace
variable {d m : ℕ} (R : Trace d m)

theorem trial_mass {c : ℝ} (h : R.Trials c) (a : BirthLabel (Torus d m)) :
    R.μ.real (R.failed (slotIndex a)) ≤ birthBound c a.scale := by
  obtain ⟨_,ht,hb⟩ := h
  obtain ⟨hf,hu⟩ := hb a
  have z := mass_of_history R.μ _ (ht (slotIndex a)).measurableSpace_le _ Set.univ
    ((ht _).measurableSpace_le _ hf) MeasurableSet.univ _ hu
  simpa [birthBound] using z

theorem previous_mass {ch : ℝ} (hp : R.Pending ch) {j : ℕ}
    (hj : R.P.n₀ < j) (hm : j ≤ m/2) (x : Torus d m) :
    R.μ.real (R.pendingEnd (j-1) x) ≤ birthBound ch (j-1) := by
  by_cases h : R.P.n₀ < j-1
  · exact (hp _ h (by omega) x).2
  have he : R.pendingEnd (j-1) x = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω hω
    rw [show j-1 = R.P.n₀ by omega] at hω
    exact (R.starts ω hω.1 x).2.2.2 hω.2
  rw [he,measureReal_empty]
  exact (Real.exp_pos _).le

def risk (d : ℕ) (K c ch : ℝ) (j : ℕ) :=
  ((2:ℝ)^d * (1 + (1+historySize d K) * 4^(10*j))^d) *
    (birthBound ch (j-1) + birthBound c j)

theorem near_mass (hd : 3 ≤ d) {K c ch : ℝ} (hK : 1 ≤ K) (hu : 1/4 < R.P.u)
    (hf : ∀ j, StageCoverFacts K ((4:ℝ)^6*K) R.P.u R.P.n₀ j (R.P.cover j))
    (ht : R.Trials c) (hp : R.Pending ch) (i : Torus d m) {j : ℕ}
    (hj : R.P.n₀ < j) (hm : j ≤ m/2) :
    R.μ.real (R.nearPending j i) ≤ risk d K c ch j := by
  have hC := one_le_historySize (d:=d) hK
  have hb := AndersonAC.AgentS78Geo.ball_card i ((1+historySize d K) * 4^(10*j))
    (by positivity)
  have hx (y : Torus d m) : R.μ.real (R.hazard j y) ≤ birthBound ch (j-1) + birthBound c j :=
    (measureReal_union_le _ _).trans (add_le_add (R.previous_mass hp hj hm y)
      (R.trial_mass ht ⟨j,.tile,y⟩))
  refine (measureReal_mono (R.locate hd hK hu hf i hj) (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le (zone K j i) (R.hazard j)).trans ?_)
  refine (Finset.sum_le_sum (fun y _ => hx y)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hb (by unfold birthBound; positivity)
end IV.Trace

