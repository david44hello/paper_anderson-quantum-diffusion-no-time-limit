-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVSpectral_v001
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
def step (y : ℝ) : ℂ := 1 + (y:ℂ)*Complex.I - (y:ℂ)^2

theorem step_bound {y : ℝ} (h : |y| ≤ 1) : ‖step y‖ ≤ 1 := by
  have he : ‖step y‖^2 = (1-y^2)^2 + y^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [step,← Complex.ofReal_pow]
    ring
  have hle : y^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
  nlinarith [sq_nonneg y]

theorem step_error {y : ℝ} (h : |y| ≤ 1) :
    ‖Complex.exp ((y:ℂ)*Complex.I) - step y‖ ≤ 2*y^2 := by
  have he : ‖(y:ℂ)*Complex.I‖ = |y| := by simp
  have hh := Complex.norm_exp_sub_one_sub_id_le (he.trans_le h)
  rw [he,sq_abs] at hh
  unfold step
  rw [show Complex.exp ((y:ℂ)*Complex.I) - (1 + (y:ℂ)*Complex.I - (y:ℂ)^2) = (Complex.exp ((y:ℂ)*Complex.I) - 1 - (y:ℂ)*Complex.I) + (y:ℂ)^2 by ring]
  exact (norm_add_le _ _).trans (by simp only [norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs];linarith)

theorem contract_pow {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖z^n-w^n‖ ≤ n * ‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show z^n*z-w^n*w = (z^n-w^n)*z + w^n*(z-w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw))

open Polynomial
def iter (t : ℝ) (n : ℕ) : Polynomial ℂ :=
  let Y := C (((-t / n:ℝ):ℂ)) * X
  (1 + Y * C Complex.I - Y^2)^n

theorem iter_degree (t : ℝ) (n : ℕ) : (iter t n).natDegree ≤ n*2 := by
  unfold iter
  dsimp
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left n ?_)
  compute_degree!

theorem iter_value (t x : ℝ) (n : ℕ) :
    (iter t n).eval (x:ℂ) = step (-t*x/n)^n := by
  simp only [iter,eval_pow,eval_sub,eval_add,eval_one,eval_mul,eval_C,eval_X,step]
  push_cast
  rw [div_mul_eq_mul_div]

theorem iter_bound {t x : ℝ} {n : ℕ} (hn : 0 < n) (h : |-t*x| ≤ n) :
    ‖Complex.exp (((-t*x:ℝ):ℂ)*Complex.I) - (iter t n).eval (x:ℂ)‖ ≤ 2*(-t*x)^2/n := by
  have hh : |-t*x/n| ≤ 1 := by rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<n)];exact (div_le_one (by positivity)).mpr h
  have he : (((-t*x:ℝ):ℂ)*Complex.I) = n * (((-t*x/n:ℝ):ℂ)*Complex.I) := by
    have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp
  rw [he,Complex.exp_nat_mul,iter_value]
  refine (contract_pow (Complex.norm_exp_ofReal_mul_I _).le (step_bound hh) n).trans ?_
  refine (mul_le_mul_of_nonneg_left (step_error hh) (by positivity : 0 ≤ (n:ℝ))).trans ?_
  exact le_of_eq (by field_simp)
end IV.Time.Limit
