-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVPowers_v001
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
theorem torus_band {l : ℝ} (hl : 0 < l) (hs : l ≤ 1) (ω : TorusConfiguration d m) :
    spectrum ℝ (periodicHamiltonian l ω) ⊆ band d := by
  let h := periodicHamiltonian_isHermitian_proof d m l ω
  rw [h.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨j,rfl⟩
  let v := (h.eigenvectorBasis j).ofLp
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have hle (y) : ‖v y‖ ≤ ‖v x‖ := hx y (Finset.mem_univ _)
  have hp : 0 < ‖v x‖ := by
    by_contra! h0
    apply h.eigenvectorBasis.orthonormal.ne_zero j
    ext i
    exact norm_le_zero_iff.mp ((hle i).trans h0)
  have he := congrFun (h.mulVec_eigenvectorBasis j) x
  change ∑ y, periodicHamiltonian l ω x y * v y = h.eigenvalues j • v x at he
  have h1 : ‖(l * (ω x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hl]
    exact mul_le_one₀ hs (abs_nonneg _) (abs_le.mpr (ω x).property)
  rw [row] at he
  apply abs_le.mp
  apply le_of_mul_le_mul_right _ hp
  rw [← Real.norm_eq_abs,← norm_smul,← he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg,norm_mul]
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum (s:=Finset.univ) fun (i : Fin d) _ =>
    (norm_add_le (v (x + torusBasisVector i)) (v (x - torusBasisVector i))).trans
      (add_le_add (hle _) (hle _)))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  apply (add_le_add hsum (mul_le_of_le_one_left (norm_nonneg _) h1)).trans
  exact le_of_eq (by ring)
end IV.Time.Limit
