-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVCosine_v001
public import QuantumEscape.IVJG_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time

def h (x : ℝ) := x ^ 2 / (1 + x ^ 2)
def coeff (L T t : ℝ) := 2 * max (L^2-2) 0 * (T/t)^2

theorem h_range (x : ℝ) : 0 ≤ h x ∧ h x ≤ 1 := by
  unfold h
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem upper_kernel (x u : ℝ) (hx : x^2 ≤ u^2) : 1-Real.cos x ≤ 4*h u := by
  unfold h
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  by_cases hu : 1 ≤ u^2
  · nlinarith only [hu, mul_le_mul_of_nonneg_right
      (Real.neg_one_le_cos x) (by positivity : 0 ≤ 1+u^2)]
  · have hs : 1-Real.cos x ≤ u^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]
    nlinarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1+u^2),
      mul_le_mul_of_nonneg_left (le_of_not_ge hu) (sq_nonneg u),sq_nonneg u]

theorem lower_cos (x u : ℝ) (hx : x^2 ≤ u^2) (hu : u^2 ≤ 1) :
    x^2 ≤ 2 * (1-Real.cos x) * (1+u^2) := by
  have hl : x^2 * (1/2 - u^2/24) ≤ 1-Real.cos x := by
    nlinarith only [Real.cos_le_one_sub_sq_div_two_add_pow_four x,
      mul_le_mul_of_nonneg_left hx (sq_nonneg x)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity))
  nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu (sq_nonneg u))
    (sq_nonneg x),mul_nonneg (sq_nonneg x) (sq_nonneg u)]

theorem h_diff (L u : ℝ) :
    h (L*u) - 2*h u =
    (u^2*((L^2-2)-L^2*u^2))/((1+(L*u)^2)*(1+u^2)) := by
  unfold h
  field_simp
  ring

theorem lower_kernel (L T t w : ℝ) (ht : 0 < t) (hT : t ≤ T) :
    h (L*(T*w))-2*h (T*w) ≤ coeff L T t * (1-Real.cos (t*w)) := by
  let u := T*w
  have hx : (t*w)^2 ≤ u^2 := by
    unfold u
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hT _) (sq_nonneg w)
  have hc : 0 ≤ 1-Real.cos (t*w) := sub_nonneg.mpr (Real.cos_le_one _)
  have hp : 0 ≤ max (L^2-2) 0 := le_max_right _ _
  rw [h_diff]
  by_cases hu : u^2 ≤ 1
  · have h₁ : u^2*((L^2-2)-L^2*u^2) ≤ u^2 * max (L^2-2) 0 :=
      mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans (le_max_left _ _))
        (sq_nonneg u)
    have h₂ : u^2 ≤ (T/t)^2 * (2 * (1-Real.cos (t*w)) * (1+u^2)) := by
      have he : u^2 = (T/t)^2 * (t*w)^2 := by unfold u; field_simp
      exact he.le.trans (mul_le_mul_of_nonneg_left (lower_cos _ _ hx hu) (by positivity))
    apply (div_le_iff₀ (by positivity)).mpr
    refine h₁.trans ((mul_le_mul_of_nonneg_right h₂ hp).trans ?_)
    unfold coeff
    change _ ≤ _ * ((1+(L*u)^2)*(1+u^2))
    nlinarith only [show 0 ≤ max (L^2-2) 0 * (T/t)^2 * (1-Real.cos (t*w)) *
      (L*u)^2 * (1+u^2) by positivity]
  · apply le_trans _ (show 0 ≤ coeff L T t * (1-Real.cos (t*w)) by unfold coeff; positivity)
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hu) (sq_nonneg L)]

end IV.Time

