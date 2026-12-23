-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVInstances_v001
public import QuantumEscape.IVShort_v001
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
open Polynomial
def polyMat (p : Polynomial ℂ) (l : ℝ) (ω : TorusConfiguration d m) :=
  aeval (periodicHamiltonian l ω) p

theorem op_error {g : ℝ → ℝ} (hg : Continuous g) {l t ε : ℝ} (hl : 0 < l) (hs : l ≤ 1)
    (hε : 0 ≤ ε) {p : Polynomial ℂ} (hp : Fits p d g t ε) (ω : TorusConfiguration d m) :
    ‖mat g l t ω - polyMat p l ω‖ ≤ ε := by
  let H := periodicHamiltonian l ω
  have ha := periodicHamiltonian_isHermitian_proof d m l ω
  have hf := pc hg t
  unfold mat polyMat
  rw [complex_flow hg t ha.isSelfAdjoint,← cfc_polynomial p _ ha.isSelfAdjoint.isStarNormal,
    ← cfc_sub _ _ _ (by fun_prop) (by fun_prop)]
  apply norm_cfc_le hε
  intro z hz
  rw [ha.spectrum_eq_image_range] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  rw [← ha.spectrum_real_eq_range_eigenvalues] at hx
  exact hp x (torus_band hl hs ω hx)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem col_l2 (A : Matrix ι ι ℂ) (b : ι) :
    ∑ y, ‖A y b‖^2 ≤ ‖A‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (EuclideanSpace.single b (1:ℂ))) 2
  have hone : ‖EuclideanSpace.single b (1:ℂ)‖ = 1 := by simp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,hone,one_pow,mul_one] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) h
  congr 2
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem sum_prod (A B : Matrix ι ι ℂ) (b : ι) :
    ∑ y, ‖A y b‖*‖B y b‖ ≤ ‖A‖*‖B‖ := by
  have hh := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖A y b‖)
    (fun y => ‖B y b‖)).trans (mul_le_mul (col_l2 A b) (col_l2 B b)
      (by positivity) (sq_nonneg _))
  rw [← mul_pow] at hh
  exact le_of_sq_le_sq hh (by positivity)

theorem score_error (A B : Matrix ι ι ℂ) (b : ι) (w : ι → ℝ)
    (hw : ∀ y, w y ∈ Set.Icc (0:ℝ) 2) :
    |(∑ y, w y * ‖A y b‖^2) - ∑ y, w y * ‖B y b‖^2| ≤ 2*‖A-B‖*(‖A‖+‖B‖) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht (y) : |w y * ‖A y b‖^2 - w y * ‖B y b‖^2| ≤
      2 * (‖(A-B) y b‖*‖A y b‖ + ‖(A-B) y b‖*‖B y b‖) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw y).1,sq_sub_sq,abs_mul,
      abs_of_nonneg (show 0 ≤ ‖A y b‖ + ‖B y b‖ by positivity),← mul_add,
      mul_comm (‖A y b‖ + ‖B y b‖)]
    exact mul_le_mul (hw y).2 (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
      (by positivity)) (by positivity) (by norm_num)
  refine (Finset.sum_le_sum (fun y _ => ht y)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,mul_assoc,mul_add ‖A-B‖]
  exact mul_le_mul_of_nonneg_left (add_le_add (sum_prod _ _ _) (sum_prod _ _ _)) (by norm_num)

theorem mat_bound {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    (l t : ℝ) (ω : TorusConfiguration d m) : ‖mat g l t ω‖ ≤ 1 := by
  rw [mat,complex_flow hg t (periodicHamiltonian_isHermitian_proof _ _ _ _).isSelfAdjoint]
  apply norm_cfc_le (by norm_num)
  intro z _
  simp only [phase,amp,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact hb _

def polyCol (p : Polynomial ℂ) (l : ℝ) (k b : Torus d m) (ω : TorusConfiguration d m) :=
  ∑ y, score k b y * ‖polyMat p l ω y b‖^2

theorem col_error {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    {l t ε : ℝ} (hl : 0 < l) (hs : l ≤ 1)
    (hε : 0 ≤ ε) (he : ε ≤ 1) {p : Polynomial ℂ} (hp : Fits p d g t ε)
    (k b : Torus d m) (ω : TorusConfiguration d m) :
    |col g l t k b ω - polyCol p l k b ω| ≤ 6*ε ∧ ‖polyMat p l ω‖ ≤ 2 := by
  have h := op_error hg hl hs hε hp ω
  have ha := mat_bound hg hb l t ω
  have hh : ‖polyMat p l ω‖ ≤ 2 := by
    have hh := norm_sub_norm_le (polyMat p l ω) (mat g l t ω)
    rw [norm_sub_rev] at hh
    linarith
  refine ⟨(score_error _ _ b _ (score_bounds k b)).trans ?_,hh⟩
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
      (add_le_add ha hh) (by positivity) (by positivity)).trans (by linarith)
end IV.Time.Limit
