-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVIntervals_v001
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
variable {r η : ℝ}
theorem near_outer (hη : 0 < η) (hs : η ≤ r) (a x y : ℝ) :
    pair (tent a r) η x y ≤ 28 * ik a (4*r) η x y := by
  have hr := hη.trans_le hs
  by_cases hx : |x-a| ≤ 3*r
  · linarith only [pair_upper hη hs a x y,ik_lower hη hs hx y]
  by_cases hy : |y-a| ≤ 3*r
  · have he : ik a (4*r) η y x = ik a (4*r) η x y := by
      unfold ik; simp_rw [ker_symm η y x]
    have hh := ik_lower hη hs hy x
    rw [he,weight_eq hη,sub_sq_comm y x,← weight_eq hη] at hh
    linarith only [pair_upper hη hs a x y,hh]
  rw [pair,tent_out hr (le_of_not_ge hx),tent_out hr (le_of_not_ge hy)]
  simpa using (mul_nonneg (by norm_num : (0:ℝ) ≤ 28) (ik_nonneg hη a (4*r) x y))

theorem inner_tail (hη : 0 < η) (hr : 0 < r) {a x y : ℝ}
    (hx : 2*r ≤ |x-a|) (hy : 2*r ≤ |y-a|) :
    ik a r η x y ≤ 8*η/r := by
  have hp (z E : ℝ) (hz : 2*r ≤ |z-a|) (he : E ∈ seg a r) : pole η z E ≤ η/r^2 := by
    have h : r ≤ |z-E| := by linarith [abs_sub_le z E a,seg_mem.mp he]
    unfold pole den
    apply div_le_div_of_nonneg_left hη.le (by positivity)
    have := pow_le_pow_left₀ hr.le h 2
    rw [sq_abs] at this
    linarith [sq_nonneg η]
  have hbound (E : ℝ) (he : E ∈ seg a r) : ker η x y E ≤ 4*(η/r^2) := by
    refine (ker_upper hη x y E).trans ?_
    have hh : weight η x y ≤ 1 := (h_range _).2
    have hn : 0 ≤ pole η x E + pole η y E := by unfold pole den;positivity
    nlinarith only [hp _ _ hx he,hp _ _ hy he,mul_le_mul_of_nonneg_right hh hn]
  refine (setIntegral_mono_on (f:=ker η x y) (g:=fun _ => 4*(η/r^2)) (μ:=volume)
    (s:=seg a r) (ker_cont hη x y).integrableOn_Icc (integrableOn_const (by simp [seg]))
    measurableSet_Icc hbound).trans ?_
  rw [setIntegral_const,width hr,smul_eq_mul]
  exact le_of_eq (by field_simp;ring)

theorem near_inner (hη : 0 < η) (hr : 0 < r) (a x y : ℝ) :
    ik a r η x y ≤ 4*Real.pi*pair (tent a r) η x y + 8*η/r := by
  have hn := pair_pos (tent a r) η x y
  by_cases hh : 1 ≤ tent a r x ^ 2 + tent a r y ^ 2
  · have hw := (le_mul_of_one_le_left (show 0 ≤ weight η x y from (h_range _).1) hh).trans
      (pair_lower (tent a r) η x y)
    exact (ik_upper hη hr a x y).trans ((mul_le_mul_of_nonneg_left hw
      (by positivity : (0:ℝ) ≤ 4*Real.pi)).trans (le_add_of_nonneg_right (by positivity)))
  · have hx : 2*r ≤ |x-a| := by
      by_contra! hc;rw [tent_in hr hc.le] at hh;nlinarith [sq_nonneg (tent a r y)]
    have hy : 2*r ≤ |y-a| := by
      by_contra! hc;rw [tent_in hr hc.le] at hh;nlinarith [sq_nonneg (tent a r x)]
    exact (inner_tail hη hr hx hy).trans (le_add_of_nonneg_left (by positivity))
end IV.Time.Limit
