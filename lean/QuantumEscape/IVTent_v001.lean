-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVPole_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter OAI.Anderson
open scoped ENNReal Topology Matrix.Norms.L2Operator Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace IV.Time.Limit
open Pairs
variable {d m : ℕ}
def tent (a r x : ℝ) := max 0 (min 1 (3 - |x-a|/r))
theorem tent_cont (a r : ℝ) : Continuous (tent a r) := by unfold tent; fun_prop
theorem tent_pos (a r x : ℝ) : 0 ≤ tent a r x := le_max_left _ _
theorem tent_one (a r x : ℝ) : tent a r x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem tent_abs (a r x : ℝ) : |tent a r x| ≤ 1 := by
  rw [abs_of_nonneg (tent_pos _ _ _)]
  exact tent_one _ _ _

variable {r η : ℝ}
theorem tent_in (hr : 0 < r) {a x : ℝ} (hx : |x-a| ≤ 2*r) : tent a r x = 1 := by
  have h := (div_le_iff₀ hr).mpr hx
  unfold tent
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

theorem tent_out (hr : 0 < r) {a x : ℝ} (hx : 3*r ≤ |x-a|) : tent a r x = 0 := by
  have h := (le_div_iff₀ hr).mpr hx
  unfold tent
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem tent_lip (hr : 0 < r) (a x y : ℝ) : |tent a r x - tent a r y| ≤ |x-y|/r := by
  have h : |(3-|x-a|/r) - (3-|y-a|/r)| ≤ |x-y|/r := by
    rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    simpa only [sub_sub_sub_cancel_right,abs_sub_comm y x] using abs_abs_sub_abs_le_abs_sub (y-a) (x-a)
  unfold tent
  have h0 : 0 ≤ |x-y|/r := by positivity
  rw [abs_le] at h ⊢
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

theorem pair_lower (g : ℝ → ℝ) (η x y : ℝ) :
    (g x ^ 2 + g y ^ 2) * weight η x y ≤ pair g η x y := by
  have h : weight η x y ≤ 1 := (h_range _).2
  unfold pair
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (g x-g y))]

theorem pair_pos (g : ℝ → ℝ) (η x y : ℝ) : 0 ≤ pair g η x y :=
  le_trans (mul_nonneg (by positivity) (h_range _).1) (pair_lower g η x y)

theorem pair_upper (hη : 0 < η) (hs : η ≤ r) (a x y : ℝ) :
    pair (tent a r) η x y ≤ 7 * weight η x y := by
  have hr := hη.trans_le hs
  let f := tent a r
  have he : |f x - f y| * η ≤ |x-y| :=
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
      ((le_div_iff₀ hr).mp (tent_lip hr a x y))
  have he' := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,sq_abs,sq_abs] at he'
  have hm : (f x-f y)^2 ≤ 1 := by
    rw [← sq_abs]
    apply pow_le_one₀ (abs_nonneg _)
    rw [abs_le]
    unfold f
    constructor <;> linarith [tent_pos a r x,tent_pos a r y,tent_one a r x,tent_one a r y]
  have hl : (f x-f y)^2 ≤ 5 * weight η x y := by
    rw [weight_eq hη,← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [he',mul_le_mul_of_nonneg_right hm (sq_nonneg (x-y))]
  have hh : f x * f y ≤ 1 :=
    (mul_le_of_le_one_right (tent_pos _ _ _) (tent_one _ _ _)).trans (tent_one _ _ _)
  change (f x-f y)^2 + 2*f x*f y*weight η x y ≤ _
  nlinarith only [hl,mul_le_mul_of_nonneg_right hh (show 0 ≤ weight η x y from (h_range _).1)]
end IV.Time.Limit
