-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVBox_v001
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
def refScore (p : Polynomial ℂ) (l : ℝ) (i : Fin d) (v : ℝ) (ω : Configuration d) :=
  ∑ x ∈ box d p.natDegree, loss v (coord i x) * ‖polyRoot p l ω x‖^2

theorem exact_sum (p : Polynomial ℂ) (l : ℝ) (b : Torus d m)
    (ω : Configuration d) (h : 2*p.natDegree ≤ sideLength m/4) (w : Torus d m → ℝ) :
    ∑ y, w y * ‖polyMat p l (draw b ω) y b‖^2 =
    ∑ x ∈ box d p.natDegree, w (red m x+b) * ‖polyRoot p l ω x‖^2 := by
  let s := box d p.natDegree
  let f := fun x => red m x+b
  have he (x) (hx : x ∈ s) : liftT (red m x) = x := lift_red x
    (fun j => by have := box_mem.mp hx j;omega)
  have hi : Set.InjOn f ↑s := by
    intro x hx y hy hh
    rw [← he x hx,← he y hy,add_right_cancel hh]
  rw [← Finset.sum_subset (Finset.subset_univ (s.image f)) (by
    intro y _ hy
    have h0 := poly_zero l (draw b ω) p b y (fun x hx hxy =>
      hy (Finset.mem_image.mpr ⟨x,hx,hxy⟩))
    simp [h0]),Finset.sum_image hi]
  exact Finset.sum_congr rfl fun x hx => by unfold f;rw [poly_match l ω b h hx]

theorem rounded {p : Polynomial ℂ} (l : ℝ) (i : Fin d) (v : ℝ) (b : Torus d m)
    (ω : Configuration d) (h : 2*p.natDegree ≤ sideLength m/4)
    (hb : ‖polyMat p l (draw b ω)‖ ≤ 2) :
    |polyCol p l (axis i v m) b (draw b ω) - refScore p l i v ω| ≤
      2*Real.pi / (sideLength m:ℝ) * p.natDegree * 4 := by
  have hmass : (∑ x ∈ box d p.natDegree, ‖polyRoot p l ω x‖^2) ≤ 4 := by
    have he := exact_sum p l b ω h (fun _ => 1)
    simp only [one_mul] at he
    rw [← he]
    exact (col_l2 _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans (by norm_num))
  rw [polyCol,exact_sum p l b ω h,refScore,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ 2*Real.pi / (sideLength m:ℝ) * p.natDegree by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun x hx => ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖polyRoot p l ω x‖)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [score,add_sub_cancel_right,wave_axis,Complex.exp_ofReal_mul_I_re,loss,
    sub_sub_sub_cancel_left,abs_sub_comm (Real.cos (v*_))]
  apply le_trans (Real.abs_cos_sub_cos_le _ _)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul (freq_error m v) (by unfold coord;exact_mod_cast box_mem.mp hx i)
    (abs_nonneg _) (by positivity)
end IV.Time.Limit
