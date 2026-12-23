-- This file was changed from its original, see THIRD_PARTY.md.
module
public import Mathlib.Algebra.Group.Pi.Units
public import QuantumEscape.H1CompressionTarget_v001
@[expose] public section
/- Adapted from Yao Xu, anderson-ac-lean4 27247591f6ccabad193e530c2babcffe4fc7fd96,
Apache-2.0, S9Rank/Rank.lean and S9Fin/Algebra.lean. Local definitions and trace bridge. -/
noncomputable section
open scoped Matrix ComplexOrder ComplexConjugate InnerProduct Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace IV.Compression
variable {n : Type} [Fintype n] [DecidableEq n]
theorem hs_trace (G : Matrix n n ℂ) : hs G = (Gᴴ * G).trace.re := by
  simp only [hs, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change _ = RCLike.re (star (G j i) * G j i)
  rw [← starRingEnd_apply, RCLike.conj_mul, RCLike.re_ofReal_pow]

theorem rank_hs (G : Matrix n n ℂ) : hs G ≤ (G.rank : ℝ) * ‖G‖ ^ 2 := by
  classical
  have hHerm : (Gᴴ * G).IsHermitian :=
    Matrix.isHermitian_conjTranspose_mul_self G
  -- Hilbert–Schmidt norm squared equals the sum of eigenvalues of `Gᴴ * G`.
  have hHS : hs G = ∑ i, hHerm.eigenvalues i := by
    rw [hs_trace, hHerm.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  -- Each eigenvalue lies in `[0, ‖G‖²]`.
  have hle : ∀ i, hHerm.eigenvalues i ≤ ‖G‖ ^ 2 := by
    intro i
    have hnorm : ‖G‖
        = ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) G‖ := rfl
    rw [hnorm]
    have hv : ‖hHerm.eigenvectorBasis i‖ = 1 :=
      hHerm.eigenvectorBasis.orthonormal.1 i
    have hmul := hHerm.mulVec_eigenvectorBasis i
    have hTv : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (Gᴴ * G)
          (hHerm.eigenvectorBasis i)
        = (hHerm.eigenvalues i) • (hHerm.eigenvectorBasis i) := by
      rw [Matrix.toEuclideanCLM_toLp, hmul, WithLp.toLp_smul]
    have hTA : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) (Gᴴ * G)
        = ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) G)†
          ∘L ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) G) := by
      have h1 : Gᴴ = star G := rfl
      rw [h1, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.mul_def]
    have hnorm2 : ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) G
          (hHerm.eigenvectorBasis i)‖ ^ 2 = hHerm.eigenvalues i := by
      have h1 := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right
        ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) G)
        (hHerm.eigenvectorBasis i)
      rw [← hTA, hTv] at h1
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) _ _] at h1
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
      simp [hv] at h1
      exact h1
    rw [← hnorm2]
    calc ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) G
            (hHerm.eigenvectorBasis i)‖ ^ 2
        ≤ (‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) G‖
            * ‖hHerm.eigenvectorBasis i‖) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          exact ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) G).le_opNorm _
      _ = ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) G‖ ^ 2 := by
          simp [hv]
  -- Sum over nonzero eigenvalues, bounded by rank times `‖G‖²`.
  have hrank : (Gᴴ * G).rank = G.rank := Matrix.rank_conjTranspose_mul_self G
  have hrank2 : (Gᴴ * G).rank = Fintype.card {i // hHerm.eigenvalues i ≠ 0} :=
    hHerm.rank_eq_card_non_zero_eigs
  have hsum : (∑ i, hHerm.eigenvalues i)
      = ∑ i ∈ Finset.univ.filter (fun i => hHerm.eigenvalues i ≠ 0),
        hHerm.eigenvalues i := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    simp at hx
    exact hx
  have hle_sum : ∑ i ∈ Finset.univ.filter
        (fun i => hHerm.eigenvalues i ≠ 0), hHerm.eigenvalues i
      ≤ ((Finset.univ.filter (fun i => hHerm.eigenvalues i ≠ 0)).card : ℝ)
        * ‖G‖ ^ 2 := by
    have hle' := Finset.sum_le_card_nsmul
      (Finset.univ.filter (fun i => hHerm.eigenvalues i ≠ 0))
      (fun i => hHerm.eigenvalues i) (‖G‖ ^ 2)
      (fun i _ => hle i)
    rwa [nsmul_eq_mul] at hle'
  have hcard : (Finset.univ.filter
      (fun i => hHerm.eigenvalues i ≠ 0)).card = Matrix.rank G := by
    rw [← hrank, hrank2, Fintype.card_subtype]
  rw [hHS, hsum, ← hcard]
  exact hle_sum

lemma damping_isUnit (B : Matrix n n ℂ) (hB : B.IsHermitian) (η : ℝ) :
    IsUnit (1 - (η * Complex.I) • B) := by
  let φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hB.eigenvectorUnitary
  have hd : IsUnit (Matrix.diagonal (fun i => 1 - (η * Complex.I) * (hB.eigenvalues i : ℂ))) := by
    apply Matrix.isUnit_diagonal.mpr
    apply _root_.Pi.isUnit_iff.mpr
    intro i
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hh := congrArg Complex.re h
    simp at hh
  have hdiag : Matrix.diagonal (fun i => 1 - (η * Complex.I) * (hB.eigenvalues i : ℂ)) =
      1 - (η * Complex.I) • Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag] at hd
  have heq : φ (1 - (η * Complex.I) • Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)) =
      1 - (η * Complex.I) • B := by
    simp only [map_sub, map_one, map_smul]
    rw [← hB.spectral_theorem]
  rw [← heq]
  exact hd.map φ.toAlgEquiv.toAlgHom.toRingHom


open LinearMap in
theorem projection_trace (Q : Matrix n n ℂ) (he : Q * Q = Q) : Q.trace.re = (Q.rank : ℝ) := by
  have h : IsIdempotentElem Q.toLin' := by
    change Q.toLin' ∘ₗ Q.toLin' = Q.toLin'
    rw [← Matrix.toLin'_mul, he]
  have hh := h.isProj_range.trace
  rw [Matrix.trace_toLin'_eq] at hh
  rw [hh,Complex.natCast_re]
  rfl
end IV.Compression
