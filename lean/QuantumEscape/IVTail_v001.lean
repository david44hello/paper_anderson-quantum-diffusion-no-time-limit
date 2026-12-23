-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVTwoTimes_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time

abbrev unitInterval := Set.Ioc (0:ℝ) 1

theorem sinc_bound (z : ℝ) (hz : 2 ≤ |z|) :
    (1:ℝ)/2 ≤ ∫ u in unitInterval, loss u z := by
  have hne : z ≠ 0 := by intro h; simp [h] at hz; linarith
  unfold loss unitInterval
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_sub (by exact intervalIntegrable_const)
      (by apply Continuous.intervalIntegrable;fun_prop),
    intervalIntegral.integral_const,intervalIntegral.integral_comp_mul_right Real.cos hne,
    integral_cos]
  have hb : |z⁻¹ * Real.sin z| ≤ 1/2 := by
    rw [abs_mul,abs_inv]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one z)).trans
      (by rw [one_div];exact inv_anti₀ (by norm_num) hz)
  simp only [one_mul,zero_mul,Real.sin_zero,sub_zero,smul_eq_mul]
  linarith [(abs_le.mp hb).2]

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
def test (x : X → ℝ) (k : ℝ) := ∫ y, loss k (x y) ∂μ

theorem loss_int (x : X → ℝ) (hx : Measurable x) (k : ℝ) :
    Integrable (fun y => loss k (x y)) μ := by
  refine ⟨by apply Measurable.aestronglyMeasurable;unfold loss;fun_prop,
    HasFiniteIntegral.of_bounded (C:=2) ?_⟩
  filter_upwards [] with y
  rw [Real.norm_eq_abs,abs_of_nonneg (loss_range _ _).1]
  exact (loss_range _ _).2

theorem outer (x : X → ℝ) (hx : Measurable x) {R b : ℝ} (hR : 0 < R)
    (hu : ∀ k : ℝ, 0 ≤ k → k ≤ 1/R → test μ x k ≤ b) :
    μ.real {y | 2*R < |x y|} ≤ 2*b := by
  let ν := volume.restrict unitInterval
  let S := {y | 2*R < |x y|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hx.abs
  have hν : ν.real Set.univ = 1 := by simp [ν,unitInterval,Measure.real]
  let g := fun (u : ℝ) (y : X) => loss (u/R) (x y)
  have hi : Integrable (Function.uncurry g) (ν.prod μ) := by
    refine ⟨by apply Measurable.aestronglyMeasurable;unfold Function.uncurry g loss;fun_prop,
      HasFiniteIntegral.of_bounded (C:=2) ?_⟩
    filter_upwards [] with p
    simp only [Function.uncurry,g,Real.norm_eq_abs,abs_of_nonneg (loss_range _ _).1]
    exact (loss_range _ _).2
  have hl : (∫ y, S.indicator (fun _ => (1:ℝ)/2) y ∂μ) ≤ ∫ y, ∫ u, g u y ∂ν ∂μ := by
    apply integral_mono ((integrable_const _).indicator hS) hi.integral_prod_right
    intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      have hz : 2 ≤ |x y/R| := by
        rw [abs_div,abs_of_pos hR,le_div_iff₀ hR]
        exact le_of_lt hy
      change 1/2 ≤ ∫ u, loss (u/R) (x y) ∂ν
      simpa only [loss,div_mul_eq_mul_div,mul_div_assoc] using sinc_bound (x y/R) hz
    · rw [Set.indicator_of_notMem hy]
      exact integral_nonneg fun _ => (loss_range _ _).1
  have hh : (∫ u, ∫ y, g u y ∂μ ∂ν) ≤ ∫ _u, b ∂ν := by
    apply integral_mono_ae hi.integral_prod_left (integrable_const _)
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with u h
    exact hu (u/R) (div_nonneg h.1.le hR.le) (div_le_div_of_nonneg_right h.2 hR.le)
  rw [integral_indicator_const _ hS,smul_eq_mul] at hl
  rw [integral_integral_swap hi,integral_const,hν,one_smul] at hh
  change μ.real S ≤ 2*b
  linarith only [hl,hh]

end IV.Time

