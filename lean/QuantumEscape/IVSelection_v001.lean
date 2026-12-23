-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVIntegrate_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time

theorem late {t T L c C ε x y z : ℝ} (hc0 : 0 < c) (ht : 0 < t) (hc : t ≤ T) (hT : T < 4*t)
    (hL : 0 < L) (hstep : 2*C/L ≤ c/12) (he : ε ≤ c/36)
    (ha : x ≤ C*(1/L)+ε) (hb : c*(1/3)-ε ≤ y) (hs : Comparisons L T t z x y) :
    c/(288*L^2) ≤ z := by
  have h1 : c/6 ≤ y-2*x := by
    rw [← mul_div_assoc, mul_one] at ha
    rw [mul_div_assoc] at hstep
    linarith
  have h2 : coeff L T t ≤ 48*L^2 := by
    have hr : (T/t)^2 ≤ 4^2 := pow_le_pow_left₀ (by have := ht.trans_le hc; positivity)
      ((div_lt_iff₀ ht).mpr hT).le _
    have hq : max (L^2-2) 0 ≤ L^2 := max_le (by linarith) (sq_nonneg _)
    unfold coeff
    nlinarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (T/t)),
      mul_le_mul_of_nonneg_left hr (sq_nonneg L),sq_nonneg L]
  by_cases hz : 0 ≤ z
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h1,hs.2,mul_le_mul_of_nonneg_right h2 hz]
  · -- The positive lower bound rules out a negative deficit.
    have hh : 0 ≤ coeff L T t := by unfold coeff; positivity
    linarith only [hs.2,h1,mul_nonpos_of_nonneg_of_nonpos hh (le_of_not_ge hz),hc0]

theorem constants (d : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ (j : ℕ) (a B ε : ℝ), let p := c/(288*((4:ℝ)^j)^2)
    0 < a ∧ a < 2*B ∧ 0 < B ∧ 0 < ε ∧ a^2 ≤ p ∧ 2*C/4^j ≤ c/12 ∧
    ε ≤ c/36 ∧ d*(2*(4*(C*(8/B^2)+ε))) ≤ p/8 := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2*C/(c/12)) (by norm_num : (1:ℝ)<4)
  let p := c/(288*((4:ℝ)^j)^2)
  have hp : 0 < p := by unfold p;positivity
  let a := min (1:ℝ) (Real.sqrt p)
  let B := max (1:ℝ) (Real.sqrt (1024*d*C/p))
  let ε := min (c/36) (p/(128*((d:ℝ)+1)))
  have ha : 0 < a := by unfold a;positivity
  have hB : 0 < B := by unfold B;positivity
  have hε : 0 < ε := by unfold ε;positivity
  refine ⟨j,a,B,ε,ha,?_,hB,hε,?_,?_,min_le_left _ _,?_⟩
  · linarith only [show a ≤ 1 from min_le_left _ _,show 1 ≤ B from le_max_left _ _]
  · exact (pow_le_pow_left₀ ha.le (show a ≤ Real.sqrt p from min_le_right _ _) 2).trans
      (Real.sq_sqrt hp.le).le
  · rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ (by positivity : 0 < c/12)).mp hj]
  · have he : ε * (128*((d:ℝ)+1)) ≤ p := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hb : 1024*d*C/p ≤ B^2 := by
      apply (Real.sqrt_le_iff).mp (show Real.sqrt (1024*d*C/p) ≤ B from le_max_right _ _) |>.2
    have hr : 1024*d*C/B^2 ≤ p := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [(div_le_iff₀ hp).mp hb]
    change _ ≤ p/8
    simp only [mul_add,← mul_div_assoc]
    rw [div_eq_mul_inv] at hr
    simp only [div_eq_mul_inv]
    linarith only [hr,he,hε]

end IV.Time

