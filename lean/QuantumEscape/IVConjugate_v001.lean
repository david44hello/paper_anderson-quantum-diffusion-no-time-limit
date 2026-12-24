-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVNested_v001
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
/- Adapted from Yao Xu, AndersonAC/S9Fin/CutRank and PoissonTrace,
27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. -/
lemma starAlgEquiv_matrix_inv (φ : Matrix n n ℂ ≃⋆ₐ[ℂ] Matrix n n ℂ)
    (M : Matrix n n ℂ) (hM : IsUnit M) : (φ M)⁻¹ = φ M⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← map_mul, Matrix.nonsing_inv_mul M (M.isUnit_iff_isUnit_det.mp hM), map_one]

lemma matrixResolvent_diagonalization (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E η : ℝ) (hη : 0 < η) :
    matrixResolvent H E η = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hH.eigenvectorUnitary
      (Matrix.diagonal (fun i => ((hH.eigenvalues i - E : ℝ) - η * Complex.I)⁻¹)) := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hH.eigenvectorUnitary
  let v (i : n) : ℂ := (hH.eigenvalues i - E : ℝ) - η * Complex.I
  have hn : ∀ i, v i ≠ 0 := by
    intro i h
    have hh := congrArg Complex.im h
    simp [v] at hh
    exact hη.ne' hh
  have hV : IsUnit (Matrix.diagonal v) := Matrix.isUnit_diagonal.mpr
    (Pi.isUnit_iff.mpr (fun i => isUnit_iff_ne_zero.mpr (hn i)))
  have hdiag : Matrix.diagonal v = Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) -
      ((E : ℂ) + η * Complex.I) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [v]
      ring
    · simp [Matrix.one_apply, hij]
  have hmat : H - ((E : ℂ) + η * Complex.I) • 1 = φ (Matrix.diagonal v) := by
    rw [hdiag]
    simp only [map_sub, map_smul, map_one]
    have hspec : H = φ (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) := hH.spectral_theorem
    exact congrArg (fun M : Matrix n n ℂ => M - ((E : ℂ) + η * Complex.I) • 1) hspec
  have hinv : (Matrix.diagonal v)⁻¹ = Matrix.diagonal (fun i => (v i)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, hn, Matrix.one_apply]
  unfold matrixResolvent
  rw [hmat, starAlgEquiv_matrix_inv φ _ hV, hinv]

def poleC (η x E : ℝ) : ℂ := ((x-E:ℝ):ℂ) - η * Complex.I
theorem pole_sq (η x E : ℝ) : ‖poleC η x E‖^2 = den η x E := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [poleC,den]
  ring

theorem diff_sq {η : ℝ} (hη : 0 < η) (x y E : ℝ) :
    η * ‖(poleC η x E)⁻¹ - (poleC η y E)⁻¹‖^2 = ker η x y E := by
  have hh (z) : poleC η z E ≠ 0 := by
    intro hz
    have h := pole_sq η z E
    rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
    exact (den_pos hη z E).ne h
  rw [inv_sub_inv (hh _) (hh _),norm_div,norm_mul,div_pow,mul_pow,pole_sq,pole_sq]
  rw [show poleC η y E - poleC η x E = ((y-x:ℝ):ℂ) by unfold poleC;push_cast;ring]
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,sub_sq_comm y x,ker,mul_div_assoc]

def twist (hH : H.IsHermitian) (f : n → ℂ) :=
  (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary).symm (Matrix.diagonal f)

theorem conjugate_hs (hH : H.IsHermitian) (f z : n → ℂ) :
    hs (comm f (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary (Matrix.diagonal z))) =
      ∑ i, ∑ j, ‖twist hH f j i‖^2 * ‖z i-z j‖^2 := by
  let U := hH.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  let V := twist hH f
  have hf : φ V = Matrix.diagonal f := φ.apply_symm_apply _
  let Z := Matrix.diagonal z
  have he : comm f (φ Z) = φ (V*Z-Z*V) := by
    rw [map_sub,map_mul,map_mul,hf];rfl
  change hs (comm f (φ Z)) = _
  rw [he,hs_unitary]
  simp only [hs,Z,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (z j),← mul_sub,norm_mul,mul_pow]
end IV.Time.Limit
