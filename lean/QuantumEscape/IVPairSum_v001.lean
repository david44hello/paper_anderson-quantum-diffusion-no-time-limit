-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVConjugate_v001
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
open IV.Compression AndersonAC.S9
variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
def factors (hH : H.IsHermitian) (f : n → ℂ) (i j : n) : ℝ :=
  1/(2*(Fintype.card n:ℝ))*‖twist hH f j i‖^2

def joint (hH : H.IsHermitian) (f : n → ℂ) (P : ℝ → ℝ → ℝ) :=
  ∑ i, ∑ j, factors hH f i j * P (hH.eigenvalues i) (hH.eigenvalues j)

theorem total [Nonempty n] (hH : H.IsHermitian) (f : n → ℂ) (hf : ∀ i, ‖f i‖ = 1) :
    ∑ i, ∑ j, factors hH f i j = 1/2 := by
  have he : hs (twist hH f) = hs (Matrix.diagonal f) := by
    let U := hH.eigenvectorUnitary
    rw [← hs_unitary U (twist hH f)]
    exact congrArg hs ((Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U).apply_symm_apply _)
  have he' : hs (Matrix.diagonal f) = (Fintype.card n:ℝ) := by
    simp [hs,Matrix.diagonal_apply,apply_ite norm,ite_pow,hf]
  simp only [factors,← Finset.mul_sum]
  change 1/(2*(Fintype.card n:ℝ)) * hs (twist hH f) = _
  have hn : 0 < (Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [he,he']
  field_simp

theorem joint_le [Nonempty n] (hH : H.IsHermitian) {f : n → ℂ} (hf : ∀ i, ‖f i‖ = 1)
    {P Q : ℝ → ℝ → ℝ} {c b : ℝ} (h : ∀ x y, P x y ≤ c*Q x y + b) :
    joint hH f P ≤ c * joint hH f Q + b/2 := by
  unfold joint
  rw [show b/2 = b*(∑ i, ∑ j, factors hH f i j) by rw [total hH f hf];ring]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hh : 0 ≤ factors hH f i j := by unfold factors;positivity
  nlinarith only [mul_le_mul_of_nonneg_left (h (hH.eigenvalues i) (hH.eigenvalues j)) hh]

theorem joint_int (hH : H.IsHermitian) (f : n → ℂ)
    (F : ℝ → ℝ → ℝ → ℝ) {μ : Measure ℝ} (hi : ∀ x y, Integrable (fun s => F s x y) μ) :
    (∫ s, joint hH f (F s) ∂μ) =
      joint hH f (fun x y => ∫ s, F s x y ∂μ) := by
  unfold joint
  have h (i j : n) := (hi (hH.eigenvalues i) (hH.eigenvalues j)).const_mul (factors hH f i j)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j)]
  simp_rw [integral_const_mul]

theorem resolvent_joint (hH : H.IsHermitian) (f : n → ℂ) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    J η f (matrixResolvent H E η) = joint hH f (fun x y => ker η x y E) := by
  rw [matrixResolvent_diagonalization _ hH _ _ hη]
  change η / (2 * (Fintype.card n:ℝ)) * hs (comm f _) = _
  rw [conjugate_hs]
  simp only [Finset.mul_sum,joint,factors]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← diff_sq hη]
  unfold poleC
  ring
end IV.Time.Limit
