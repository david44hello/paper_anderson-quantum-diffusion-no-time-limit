-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVTail_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem inner (x : X → ℝ) (hx : Measurable x) {k r p : ℝ}
    (hm : (k*r)^2 ≤ p) (hd : p ≤ test μ x k) :
    p/4 ≤ μ.real {y | r < |x y|} := by
  let S := {y | r < |x y|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hx.abs
  have hp : 0 ≤ p := (sq_nonneg _).trans hm
  have hi : Integrable (S.indicator (fun _ => (2:ℝ))) μ := (integrable_const _).indicator hS
  have hh : test μ x k ≤ ∫ y, p/2 + S.indicator (fun _ => (2:ℝ)) y ∂μ := by
    apply integral_mono (loss_int μ x hx k) ((integrable_const _).add hi)
    intro y
    change loss k (x y) ≤ p/2 + S.indicator (fun _ => (2:ℝ)) y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      linarith [(loss_range k (x y)).2]
    · rw [Set.indicator_of_notMem hy,add_zero]
      have hxy : |x y| ≤ r := le_of_not_gt hy
      have hq : (k*x y)^2 ≤ (k*r)^2 := by
        rw [mul_pow,mul_pow]
        exact mul_le_mul_of_nonneg_left ((sq_abs _).symm.le.trans
          (pow_le_pow_left₀ (abs_nonneg _) hxy 2)) (sq_nonneg k)
      unfold loss
      linarith only [hm,hq,Real.one_sub_sq_div_two_le_cos (x:=k*x y)]
  rw [integral_add (integrable_const _) hi, integral_const,probReal_univ,one_smul,
    integral_indicator_const _ hS,smul_eq_mul] at hh
  change p/4 ≤ μ.real S
  linarith

variable {d : ℕ}
def shell (x : Fin d → X → ℝ) (r R : ℝ) :=
  {y | (∃ i, r < |x i y|) ∧ ∀ i, |x i y| ≤ R}

theorem extract (x : Fin d → X → ℝ) (hx : ∀ i, Measurable (x i)) (i : Fin d)
    {k r R p b : ℝ} (hR : 0 < R) (hm : (k*r)^2 ≤ p) (hd : p ≤ test μ (x i) k)
    (hu : ∀ j, ∀ v : ℝ, 0 ≤ v → v ≤ 1/R → test μ (x j) v ≤ b)
    (hb : d*(2*b) ≤ p/8) : p/8 ≤ μ.real (shell x r (2*R)) := by
  let U := fun j => {y | 2*R < |x j y|}
  have hou : μ.real (⋃ j, U j) ≤ p/8 := by
    refine (measureReal_iUnion_fintype_le U).trans ?_
    refine (Finset.sum_le_sum (fun j _ => outer μ (x j) (hx j) hR (hu j))).trans ?_
    simpa using hb
  have hsub : {y | r < |x i y|} ⊆ shell x r (2*R) ∪ ⋃ j, U j := by
    intro y hy
    by_cases h : ∀ j, |x j y| ≤ 2*R
    · exact .inl ⟨⟨i,hy⟩,h⟩
    · push Not at h
      obtain ⟨j,hj⟩ := h
      exact .inr (Set.mem_iUnion.mpr ⟨j,hj⟩)
  have ha := (inner μ (x i) (hx i) hm hd).trans
    ((measureReal_mono hsub).trans (measureReal_union_le _ _))
  linarith only [ha,hou]

end IV.Time
