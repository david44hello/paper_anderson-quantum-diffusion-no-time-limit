-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVInstances_v001
public import QuantumEscape.IVLaw_v001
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
theorem mat_cont {g : ℝ → ℝ} (hg : Continuous g) {l : ℝ} (hl : 0 < l) (hs : l ≤ 1) :
    Continuous (fun p : ℝ × TorusConfiguration d m => mat g l p.1 p.2) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Torus d m) (Torus d m) ℂ) := .restrictScalars ℚ ℂ _
  have h := continuous_periodicHamiltonian d m l
  have h1 : Continuous (fun ω : TorusConfiguration d m => cfc g (periodicHamiltonian l ω)) :=
    h.cfc (s:=fun _ => band d) g (fun _ => isCompact_Icc)
      (fun _ => Eventually.of_forall (fun ω => torus_band hl hs ω))
      (fun _ => hg.continuousOn)
      (fun ω => (periodicHamiltonian_isHermitian_proof d m l ω).isSelfAdjoint)
  simp_rw [mat,as_exp hg _ (periodicHamiltonian_isHermitian_proof _ _ _ _).isSelfAdjoint]
  exact (h1.comp continuous_snd).mul (NormedSpace.exp_continuous.comp
    (Continuous.smul (show Continuous (fun p : ℝ × TorusConfiguration d m => (((-p.1:ℝ):ℂ)*Complex.I)) by fun_prop) (h.comp continuous_snd)))

theorem col_cont {g : ℝ → ℝ} (hg : Continuous g) {l : ℝ} (hl : 0 < l) (hs : l ≤ 1)
    (k b : Torus d m) :
    Continuous (fun p : ℝ × TorusConfiguration d m => col g l p.1 k b p.2) := by
  unfold col
  exact continuous_finsetSum _ (fun y _ =>
    continuous_const.mul (((mat_cont hg hl hs).matrix_elem y b).norm.pow 2))

theorem col_bound {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    (l t : ℝ) (k b : Torus d m) (ω : TorusConfiguration d m) :
    ‖col g l t k b ω‖ ≤ 2 := by
  unfold col
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (Finset.sum_le_sum (g:=fun y => 2 * ‖mat g l t ω y b‖^2) ?_)
  · rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (by norm_num) (mass_bound hg hb _ _ _ _)
  · intro y _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (score_bounds _ _ _).1 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (score_bounds _ _ _).2 (sq_nonneg _)

def obs (g : ℝ → ℝ) (l : ℝ) (k : Torus d m) (t : ℝ) (ω : TorusConfiguration d m) :=
  matrixD (periodicHamiltonian l ω) (periodicHamiltonian_isHermitian_proof d m l ω)
    g (wave k) t
def mean (g : ℝ → ℝ) (l : ℝ) (k : Torus d m) (t : ℝ) :=
  ∫ ω, obs g l k t ω ∂torusLaw d m

theorem columns (g : ℝ → ℝ) (l : ℝ) (k : Torus d m) (t : ℝ) (ω : TorusConfiguration d m) :
    obs g l k t ω = (∑ b, col g l t k b ω) / Fintype.card (Torus d m) := by
  have hn : 0 < (Fintype.card (Torus d m):ℝ) := by exact_mod_cast Fintype.card_pos
  unfold obs matrixD Compression.hs Compression.comm col mat
  rw [as_matrix]
  simp only [Matrix.sub_apply, Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [div_eq_mul_inv (∑ _, _),mul_comm (∑ _, _),← one_div (Fintype.card (Torus d m):ℝ)]
  rw [show (1:ℝ) / (Fintype.card (Torus d m):ℝ) = 1 / (2 * Fintype.card (Torus d m))*2 by field_simp]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm _ (wave k b),← sub_mul,norm_mul,mul_pow,phase_dist,mul_assoc]
end IV.Time.Limit
