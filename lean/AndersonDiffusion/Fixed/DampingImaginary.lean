-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The imaginary part after the change of damping, in the proof of Proposition 5.4

`S = B_A (1 - R B_A)⁻¹` is the matrix with the damping `R`, and `𝒢 = f_i(L B_A L*)` is the matrix
after the local recovery `L`. For a set `Q` of sites, the block of `Im 𝒢` on `Q` is bounded by the
block of `S` on the sites that `L` connects with `Q`. In the paper this follows from (5.7).
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder InnerProductSpace

private lemma complex_nonneg_add {valZ valW : ℂ} (hZ : 0 ≤ valZ) (hW : 0 ≤ valW) :
    0 ≤ valZ + valW := by
  rw [Complex.le_def] at hZ hW ⊢
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im] at hZ hW ⊢
  exact ⟨by linarith, by linarith⟩

private lemma complex_nonneg_mul {valZ valW : ℂ} (hZ : 0 ≤ valZ) (hW : 0 ≤ valW) :
    0 ≤ valZ * valW := by
  rw [Complex.le_def] at hZ hW ⊢
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im] at hZ hW ⊢
  exact ⟨by nlinarith, by nlinarith⟩

private lemma complex_ofReal_nonneg {valR : ℝ} (hR : 0 ≤ valR) :
    (0 : ℂ) ≤ (valR : ℂ) := by
  rw [Complex.le_def]
  simp [hR]

private lemma star_mul_self_eq_norm_sq (valZ : ℂ) :
    star valZ * valZ = ((‖valZ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mulVec_eq {dimM dimN : Type*} [Fintype dimM] [Fintype dimN]
    (matB : Matrix dimM dimN ℂ) (vecX : dimN → ℂ) :
    star (matB *ᵥ vecX) = star vecX ᵥ* matBᴴ := by
  funext idxI
  simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, conjTranspose_apply,
    star_sum, star_mul]

private lemma inner_eq_star_dotProduct {dimN : Type*} [Fintype dimN]
    (vecX vecY : EuclideanSpace ℂ dimN) :
    ⟪vecX, vecY⟫_ℂ = star vecX.ofLp ⬝ᵥ vecY.ofLp := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, Pi.star_apply, RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma toEuclideanLin_coord {dimM dimN : Type*}
    [Fintype dimM] [DecidableEq dimM] [Fintype dimN] [DecidableEq dimN]
    (matA : Matrix dimM dimN ℂ) (vecX : EuclideanSpace ℂ dimN) (rowI : dimM) :
    Matrix.toEuclideanLin matA vecX rowI = ∑ colJ, matA rowI colJ * vecX colJ := by
  have hMul := LinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun dimN ℂ).toBasis
    (EuclideanSpace.basisFun dimM ℂ).toBasis
    (Matrix.toEuclideanLin matA) vecX
  have hEq : LinearMap.toMatrix (EuclideanSpace.basisFun dimN ℂ).toBasis
      (EuclideanSpace.basisFun dimM ℂ).toBasis (Matrix.toEuclideanLin matA) = matA :=
    LinearMap.toMatrix_toLin _ _ matA
  rw [hEq] at hMul
  have hAt := congrFun hMul rowI
  simpa [Matrix.mulVec, dotProduct] using hAt.symm

private lemma toEuclideanLin_mul_apply {dimL dimM dimN : Type*}
    [Fintype dimL] [DecidableEq dimL] [Fintype dimM] [DecidableEq dimM]
    [Fintype dimN] [DecidableEq dimN]
    (matA : Matrix dimL dimM ℂ) (matB : Matrix dimM dimN ℂ)
    (vecX : EuclideanSpace ℂ dimN) :
    Matrix.toEuclideanLin (matA * matB) vecX =
      Matrix.toEuclideanLin matA (Matrix.toEuclideanLin matB vecX) := by
  ext rowI
  rw [toEuclideanLin_coord, toEuclideanLin_coord]
  calc
    ∑ colJ, (matA * matB) rowI colJ * vecX colJ
      = ∑ colJ, (∑ idxK, matA rowI idxK * matB idxK colJ) * vecX colJ := by
          refine Finset.sum_congr rfl fun colJ _ => by rw [Matrix.mul_apply]
    _ = ∑ colJ, ∑ idxK, matA rowI idxK * (matB idxK colJ * vecX colJ) := by
          refine Finset.sum_congr rfl fun colJ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun idxK _ => mul_assoc _ _ _
    _ = ∑ idxK, ∑ colJ, matA rowI idxK * (matB idxK colJ * vecX colJ) := Finset.sum_comm
    _ = ∑ idxK, matA rowI idxK * ∑ colJ, matB idxK colJ * vecX colJ := by
          refine Finset.sum_congr rfl fun idxK _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ idxK, matA rowI idxK * Matrix.toEuclideanLin matB vecX idxK := by
          refine Finset.sum_congr rfl fun idxK _ => by rw [toEuclideanLin_coord]

private lemma toEuclideanLin_one_apply {dimN : Type*} [Fintype dimN] [DecidableEq dimN]
    (vecX : EuclideanSpace ℂ dimN) :
    Matrix.toEuclideanLin (1 : Matrix dimN dimN ℂ) vecX = vecX := by
  ext rowI
  rw [toEuclideanLin_coord]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

private lemma toEuclideanLin_one_sub_mul {dimA : Type*} [Fintype dimA] [DecidableEq dimA]
    (matM matB : Matrix dimA dimA ℂ) (vecX : EuclideanSpace ℂ dimA) :
    Matrix.toEuclideanLin (1 - matM * matB) vecX =
      vecX - Matrix.toEuclideanLin matM (Matrix.toEuclideanLin matB vecX) := by
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]

private lemma norm_toEuclideanLin_le {dimM dimN : Type*}
    [Fintype dimM] [DecidableEq dimM] [Fintype dimN] [DecidableEq dimN]
    (matA : Matrix dimM dimN ℂ) (vecX : EuclideanSpace ℂ dimN) :
    ‖Matrix.toEuclideanLin matA vecX‖ ≤ ‖matA‖ * ‖vecX‖ := by
  exact ContinuousLinearMap.le_opNorm
    (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin matA)) vecX

private lemma finsupp_quadForm_eq_dotProduct {dimN : Type*} [Fintype dimN]
    (matA : Matrix dimN dimN ℂ) (vecX : dimN →₀ ℂ) :
    (vecX.sum fun idxI valI => vecX.sum fun idxJ valJ => star valI * matA idxI idxJ * valJ) =
      star (vecX : dimN → ℂ) ⬝ᵥ matA *ᵥ (vecX : dimN → ℂ) := by
  rw [Finsupp.sum_fintype vecX _ (fun idxI => by simp [Finsupp.sum])]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun idxI _ => ?_
  rw [Finsupp.sum_fintype vecX _ (fun idxJ => by simp)]
  refine Finset.sum_congr rfl fun idxJ _ => mul_assoc _ _ _

private lemma posSemidef_quadForm_nonneg {dimN : Type*} [Fintype dimN]
    {matA : Matrix dimN dimN ℂ} (hA : matA.PosSemidef) (vecV : dimN → ℂ) :
    0 ≤ star vecV ⬝ᵥ matA *ᵥ vecV := by
  have hF := hA.2 (Finsupp.equivFunOnFinite.symm vecV)
  rw [finsupp_quadForm_eq_dotProduct] at hF
  have hCoe : ((Finsupp.equivFunOnFinite.symm vecV : dimN →₀ ℂ) : dimN → ℂ) = vecV := by
    funext idxI
    exact Finsupp.equivFunOnFinite_symm_apply_apply vecV idxI
  rwa [hCoe] at hF

private lemma posSemidef_of_dotProduct {dimN : Type*} [Fintype dimN]
    {matA : Matrix dimN dimN ℂ} (hHerm : matA.IsHermitian)
    (hNonneg : ∀ vecV : dimN → ℂ, 0 ≤ star vecV ⬝ᵥ matA *ᵥ vecV) :
    matA.PosSemidef := by
  refine ⟨hHerm, fun vecX => ?_⟩
  rw [finsupp_quadForm_eq_dotProduct]
  exact hNonneg vecX

private lemma posSemidef_add_aux {dimN : Type*} [Fintype dimN]
    {matA matB : Matrix dimN dimN ℂ} (hA : matA.PosSemidef) (hB : matB.PosSemidef) :
    (matA + matB).PosSemidef := by
  refine posSemidef_of_dotProduct ?_ fun vecX => ?_
  · show (matA + matB)ᴴ = matA + matB
    rw [conjTranspose_add, hA.1.eq, hB.1.eq]
  · rw [Matrix.add_mulVec, dotProduct_add]
    exact complex_nonneg_add (posSemidef_quadForm_nonneg hA vecX)
      (posSemidef_quadForm_nonneg hB vecX)

private lemma posSemidef_smul_real {dimN : Type*} [Fintype dimN]
    {valR : ℝ} (hR : 0 ≤ valR) {matA : Matrix dimN dimN ℂ} (hA : matA.PosSemidef) :
    ((valR : ℂ) • matA).PosSemidef := by
  refine posSemidef_of_dotProduct ?_ fun vecX => ?_
  · show ((valR : ℂ) • matA)ᴴ = (valR : ℂ) • matA
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1.eq]
  · have hEq : star vecX ⬝ᵥ ((valR : ℂ) • matA) *ᵥ vecX =
        (valR : ℂ) * (star vecX ⬝ᵥ matA *ᵥ vecX) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Pi.star_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun idxI _ => Finset.sum_congr rfl fun idxJ _ => by ring
    rw [hEq]
    exact complex_nonneg_mul (complex_ofReal_nonneg hR) (posSemidef_quadForm_nonneg hA vecX)

private lemma posSemidef_conj_left {dimM dimN : Type*} [Fintype dimM] [Fintype dimN]
    {matA : Matrix dimM dimM ℂ} (hA : matA.PosSemidef) (matB : Matrix dimM dimN ℂ) :
    (matBᴴ * matA * matB).PosSemidef := by
  refine posSemidef_of_dotProduct ?_ fun vecX => ?_
  · show (matBᴴ * matA * matB)ᴴ = matBᴴ * matA * matB
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.1.eq,
      Matrix.mul_assoc]
  · have hEq : star vecX ⬝ᵥ (matBᴴ * matA * matB) *ᵥ vecX =
        star (matB *ᵥ vecX) ⬝ᵥ matA *ᵥ (matB *ᵥ vecX) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← star_mulVec_eq]
    rw [hEq]
    exact posSemidef_quadForm_nonneg hA (matB *ᵥ vecX)

private lemma posSemidef_conj_right {dimM dimN : Type*} [Fintype dimM] [Fintype dimN]
    {matA : Matrix dimN dimN ℂ} (hA : matA.PosSemidef) (matB : Matrix dimM dimN ℂ) :
    (matB * matA * matBᴴ).PosSemidef := by
  have hRes := posSemidef_conj_left hA matBᴴ
  rwa [conjTranspose_conjTranspose] at hRes

private lemma posSemidef_conjTranspose_mul_self_aux {dimM dimN : Type*}
    [Fintype dimM] [Fintype dimN] (matB : Matrix dimM dimN ℂ) :
    (matBᴴ * matB).PosSemidef := by
  refine posSemidef_of_dotProduct ?_ fun vecX => ?_
  · show (matBᴴ * matB)ᴴ = matBᴴ * matB
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  · have hEq : star vecX ⬝ᵥ (matBᴴ * matB) *ᵥ vecX =
        ((∑ idxI, ‖(matB *ᵥ vecX) idxI‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← star_mulVec_eq,
        Complex.ofReal_sum]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun idxI _ => star_mul_self_eq_norm_sq ((matB *ᵥ vecX) idxI)
    rw [hEq]
    exact complex_ofReal_nonneg (Finset.sum_nonneg fun idxI _ => sq_nonneg _)

private lemma posSemidef_diagonal_real {dimA : Type*} [Fintype dimA] [DecidableEq dimA]
    (diagF : dimA → ℝ) (hF : ∀ idxI, 0 ≤ diagF idxI) :
    (diagonal fun idxI => (diagF idxI : ℂ)).PosSemidef := by
  refine posSemidef_of_dotProduct ?_ fun vecX => ?_
  · show (diagonal fun idxI => (diagF idxI : ℂ))ᴴ = diagonal fun idxI => (diagF idxI : ℂ)
    ext rowI colJ
    by_cases hEq : rowI = colJ
    · subst hEq
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hEq, Ne.symm hEq]
  · have hEq : star vecX ⬝ᵥ (diagonal fun idxI => (diagF idxI : ℂ)) *ᵥ vecX =
        ((∑ idxI, diagF idxI * ‖vecX idxI‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun idxI _ => ?_
      rw [← star_mul_self_eq_norm_sq (vecX idxI)]
      ring
    rw [hEq]
    exact complex_ofReal_nonneg
      (Finset.sum_nonneg fun idxI _ => mul_nonneg (hF idxI) (sq_nonneg _))

private lemma posSemidef_bound_sub_conjTranspose_mul_self {dimM dimA : Type*}
    [Fintype dimM] [DecidableEq dimM] [Fintype dimA] [DecidableEq dimA]
    (matK : Matrix dimM dimA ℂ) {valBound : ℝ} (hBound : 0 ≤ valBound)
    (hOp : ∀ vecX : EuclideanSpace ℂ dimA, ‖Matrix.toEuclideanLin matK vecX‖ ≤ valBound * ‖vecX‖) :
    (((valBound ^ 2 : ℝ) : ℂ) • (1 : Matrix dimA dimA ℂ) - matKᴴ * matK).PosSemidef := by
  refine posSemidef_of_dotProduct ?_ fun vecX => ?_
  · show (((valBound ^ 2 : ℝ) : ℂ) • (1 : Matrix dimA dimA ℂ) - matKᴴ * matK)ᴴ =
        ((valBound ^ 2 : ℝ) : ℂ) • 1 - matKᴴ * matK
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  · set vecE : EuclideanSpace ℂ dimA := WithLp.toLp 2 vecX
    have hLeft : star vecX ⬝ᵥ (((valBound ^ 2 : ℝ) : ℂ) • (1 : Matrix dimA dimA ℂ)) *ᵥ vecX =
        ((valBound ^ 2 * ‖vecE‖ ^ 2 : ℝ) : ℂ) := by
      have hNorm : star vecX ⬝ᵥ vecX = ((‖vecE‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun idxI _ => star_mul_self_eq_norm_sq (vecX idxI)
      have hMul : (((valBound ^ 2 : ℝ) : ℂ) • (1 : Matrix dimA dimA ℂ)) *ᵥ vecX =
          ((valBound ^ 2 : ℝ) : ℂ) • vecX := by
        funext idxI
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      rw [hMul, dotProduct_smul, smul_eq_mul, hNorm, Complex.ofReal_mul]
    have hRight : star vecX ⬝ᵥ (matKᴴ * matK) *ᵥ vecX =
        ((‖Matrix.toEuclideanLin matK vecE‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← star_mulVec_eq,
        EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun idxI _ => ?_
      rw [toEuclideanLin_coord]
      exact star_mul_self_eq_norm_sq ((matK *ᵥ vecX) idxI)
    rw [Matrix.sub_mulVec, dotProduct_sub, hLeft, hRight, ← Complex.ofReal_sub]
    apply complex_ofReal_nonneg
    have hLe : ‖Matrix.toEuclideanLin matK vecE‖ ≤ valBound * ‖vecE‖ := hOp vecE
    have hSq : ‖Matrix.toEuclideanLin matK vecE‖ ^ 2 ≤ (valBound * ‖vecE‖) ^ 2 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanLin matK vecE), norm_nonneg vecE]
    nlinarith

private lemma damping_lower_bound {dimA : Type*} [Fintype dimA] [DecidableEq dimA]
    (matB matM : Matrix dimA dimA ℂ) (hHerm : matB.IsHermitian) {valC : ℝ} (hC : 0 < valC)
    (hIm : ∀ vecY : EuclideanSpace ℂ dimA,
      valC * ‖vecY‖ ^ 2 ≤ (⟪vecY, Matrix.toEuclideanLin matM vecY⟫_ℂ).im)
    (vecX : EuclideanSpace ℂ dimA) :
    valC * ‖Matrix.toEuclideanLin matB vecX‖ ≤
      ‖Matrix.toEuclideanLin (1 - matM * matB) vecX‖ := by
  set vecY : EuclideanSpace ℂ dimA := Matrix.toEuclideanLin matB vecX
  set vecZ : EuclideanSpace ℂ dimA := Matrix.toEuclideanLin (1 - matM * matB) vecX
  have hZ : vecZ = vecX - Matrix.toEuclideanLin matM vecY :=
    toEuclideanLin_one_sub_mul matM matB vecX
  have hReal : (⟪vecY, vecX⟫_ℂ).im = 0 := by
    have hSym := elementary_isSymmetric matB hHerm vecX vecX
    have hConj : (starRingEnd ℂ) ⟪vecY, vecX⟫_ℂ = ⟪vecX, vecY⟫_ℂ := inner_conj_symm _ _
    have hEqIm := congrArg Complex.im (hConj.trans hSym.symm)
    simp only [Complex.conj_im] at hEqIm
    linarith
  have hInnerZ : ⟪vecY, vecZ⟫_ℂ = ⟪vecY, vecX⟫_ℂ - ⟪vecY, Matrix.toEuclideanLin matM vecY⟫_ℂ := by
    rw [hZ, inner_sub_right]
  have hImZ : (⟪vecY, Matrix.toEuclideanLin matM vecY⟫_ℂ).im = -(⟪vecY, vecZ⟫_ℂ).im := by
    rw [hInnerZ, Complex.sub_im, hReal, zero_sub, neg_neg]
  have hLeCS : valC * ‖vecY‖ ^ 2 ≤ ‖vecY‖ * ‖vecZ‖ := by
    calc
      valC * ‖vecY‖ ^ 2 ≤ (⟪vecY, Matrix.toEuclideanLin matM vecY⟫_ℂ).im := hIm vecY
      _ = -(⟪vecY, vecZ⟫_ℂ).im := hImZ
      _ ≤ |(⟪vecY, vecZ⟫_ℂ).im| := neg_le_abs _
      _ ≤ ‖⟪vecY, vecZ⟫_ℂ‖ := Complex.abs_im_le_norm _
      _ ≤ ‖vecY‖ * ‖vecZ‖ := norm_inner_le_norm vecY vecZ
  by_cases hYZero : ‖vecY‖ = 0
  · rw [hYZero, mul_zero]
    exact norm_nonneg vecZ
  · have hYPos : 0 < ‖vecY‖ := lt_of_le_of_ne (norm_nonneg vecY) (Ne.symm hYZero)
    have hMul : ‖vecY‖ * (valC * ‖vecY‖) ≤ ‖vecY‖ * ‖vecZ‖ := by linarith
    exact le_of_mul_le_mul_left hMul hYPos

private lemma damping_isUnit_det {dimA : Type*} [Fintype dimA] [DecidableEq dimA]
    (matB matM : Matrix dimA dimA ℂ) (hHerm : matB.IsHermitian) {valC : ℝ} (hC : 0 < valC)
    (hIm : ∀ vecY : EuclideanSpace ℂ dimA,
      valC * ‖vecY‖ ^ 2 ≤ (⟪vecY, Matrix.toEuclideanLin matM vecY⟫_ℂ).im) :
    IsUnit (1 - matM * matB).det := by
  rw [isUnit_iff_ne_zero]
  intro hDetZero
  obtain ⟨vecV, hVNe, hVMul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDetZero
  set vecE : EuclideanSpace ℂ dimA := WithLp.toLp 2 vecV
  have hZZero : Matrix.toEuclideanLin (1 - matM * matB) vecE = 0 := by
    ext idxI
    rw [toEuclideanLin_coord]
    simpa [Matrix.mulVec, dotProduct, vecE] using congrFun hVMul idxI
  have hBound := damping_lower_bound matB matM hHerm hC hIm vecE
  rw [hZZero, norm_zero] at hBound
  have hBYNorm : ‖Matrix.toEuclideanLin matB vecE‖ = 0 := by
    have hNonneg : 0 ≤ ‖Matrix.toEuclideanLin matB vecE‖ := norm_nonneg _
    nlinarith
  have hBYZero : Matrix.toEuclideanLin matB vecE = 0 := norm_eq_zero.mp hBYNorm
  have hEZero : vecE = 0 := by
    have hSub := toEuclideanLin_one_sub_mul matM matB vecE
    rw [hZZero, hBYZero, map_zero, sub_zero] at hSub
    exact hSub.symm
  apply hVNe
  funext idxI
  have hAt := congrArg (fun vecW : EuclideanSpace ℂ dimA => vecW idxI) hEZero
  simpa [vecE] using hAt

private lemma damping_op_bound {dimA : Type*} [Fintype dimA] [DecidableEq dimA]
    (matB matM : Matrix dimA dimA ℂ) (hHerm : matB.IsHermitian) {valC : ℝ} (hC : 0 < valC)
    (hIm : ∀ vecY : EuclideanSpace ℂ dimA,
      valC * ‖vecY‖ ^ 2 ≤ (⟪vecY, Matrix.toEuclideanLin matM vecY⟫_ℂ).im)
    (vecU : EuclideanSpace ℂ dimA) :
    ‖Matrix.toEuclideanLin (matB * (1 - matM * matB)⁻¹) vecU‖ ≤ valC⁻¹ * ‖vecU‖ := by
  have hDet := damping_isUnit_det matB matM hHerm hC hIm
  set vecX : EuclideanSpace ℂ dimA := Matrix.toEuclideanLin (1 - matM * matB)⁻¹ vecU
  have hSolve : Matrix.toEuclideanLin (1 - matM * matB) vecX = vecU := by
    rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ hDet, toEuclideanLin_one_apply]
  have hApply : Matrix.toEuclideanLin (matB * (1 - matM * matB)⁻¹) vecU =
      Matrix.toEuclideanLin matB vecX := by
    rw [toEuclideanLin_mul_apply]
  have hLow := damping_lower_bound matB matM hHerm hC hIm vecX
  rw [hSolve, ← hApply] at hLow
  have hMul : valC * ‖Matrix.toEuclideanLin (matB * (1 - matM * matB)⁻¹) vecU‖ ≤
      valC * (valC⁻¹ * ‖vecU‖) := by
    rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
    exact hLow
  exact le_of_mul_le_mul_left hMul hC

private lemma im_inner_diagonal_ge {dimA : Type*} [Fintype dimA] [DecidableEq dimA]
    (diagR : dimA → ℂ) {valP : ℝ} (hRim : ∀ idxI, valP ≤ (diagR idxI).im)
    (vecY : EuclideanSpace ℂ dimA) :
    valP * ‖vecY‖ ^ 2 ≤ (⟪vecY, Matrix.toEuclideanLin (diagonal diagR) vecY⟫_ℂ).im := by
  have hInner : ⟪vecY, Matrix.toEuclideanLin (diagonal diagR) vecY⟫_ℂ =
      ∑ idxI, diagR idxI * ((‖vecY idxI‖ ^ 2 : ℝ) : ℂ) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun idxI _ => ?_
    rw [RCLike.inner_apply, mul_comm, ← Complex.star_def, toEuclideanLin_coord]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [← star_mul_self_eq_norm_sq (vecY idxI)]
    ring
  rw [hInner, Complex.im_sum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun idxI _ => ?_
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  exact mul_le_mul_of_nonneg_right (hRim idxI) (sq_nonneg _)

private lemma im_inner_i_gram_ge {dimN dimA : Type*} [Fintype dimN] [Fintype dimA]
    [DecidableEq dimA] (matL : Matrix dimN dimA ℂ) (hLpos : (matLᴴ * matL - 1).PosSemidef)
    (vecY : EuclideanSpace ℂ dimA) :
    1 * ‖vecY‖ ^ 2 ≤
      (⟪vecY, Matrix.toEuclideanLin (Complex.I • (matLᴴ * matL)) vecY⟫_ℂ).im := by
  have hDiff := posSemidef_quadForm_nonneg hLpos vecY.ofLp
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.le_def] at hDiff
  simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im] at hDiff
  have hSelf : star vecY.ofLp ⬝ᵥ vecY.ofLp = ((‖vecY‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun idxI _ => star_mul_self_eq_norm_sq (vecY idxI)
  have hInner : ⟪vecY, Matrix.toEuclideanLin (Complex.I • (matLᴴ * matL)) vecY⟫_ℂ =
      Complex.I * (star vecY.ofLp ⬝ᵥ (matLᴴ * matL) *ᵥ vecY.ofLp) := by
    rw [inner_eq_star_dotProduct]
    have hVec : (Matrix.toEuclideanLin (Complex.I • (matLᴴ * matL)) vecY).ofLp =
        Complex.I • ((matLᴴ * matL) *ᵥ vecY.ofLp) := by
      funext idxI
      change Matrix.toEuclideanLin (Complex.I • (matLᴴ * matL)) vecY idxI = _
      rw [toEuclideanLin_coord]
      simp only [Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum, mul_assoc]
    rw [hVec, dotProduct_smul, smul_eq_mul]
  rw [hInner, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  rw [hSelf, Complex.ofReal_re] at hDiff
  linarith

private lemma im_damped_diagonal {dimA : Type*} [Fintype dimA] [DecidableEq dimA]
    (matB : Matrix dimA dimA ℂ) (diagR : dimA → ℂ) (hHerm : matB.IsHermitian)
    (hDet : IsUnit (1 - diagonal diagR * matB).det) :
    let matS := matB * (1 - diagonal diagR * matB)⁻¹
    (2 * Complex.I)⁻¹ • (matS - matSᴴ) =
      matSᴴ * diagonal (fun idxI => ((diagR idxI).im : ℂ)) * matS := by
  intro matS
  set denS : Matrix dimA dimA ℂ := 1 - diagonal diagR * matB
  have hMatS : matS = matB * denS⁻¹ := rfl
  have hMulInv : denS * denS⁻¹ = 1 := Matrix.mul_nonsing_inv denS hDet
  have hInvMul : denS⁻¹ * denS = 1 := Matrix.nonsing_inv_mul denS hDet
  have hMulInvH : (denS⁻¹)ᴴ * denSᴴ = 1 := by
    rw [← conjTranspose_mul, hMulInv, conjTranspose_one]
  have hSA : matS * denS = matB := by
    rw [hMatS, Matrix.mul_assoc, hInvMul, Matrix.mul_one]
  have hSH : matSᴴ = (denS⁻¹)ᴴ * matB := by
    rw [hMatS, conjTranspose_mul, hHerm.eq]
  have hAS : denSᴴ * matSᴴ = matB := by
    rw [hSH, ← Matrix.mul_assoc, ← conjTranspose_mul, hInvMul, conjTranspose_one, Matrix.one_mul]
  have hMid : denSᴴ * (matS - matSᴴ) * denS =
      matB * (diagonal diagR - (diagonal diagR)ᴴ) * matB := by
    have hDenH : denSᴴ = 1 - matB * (diagonal diagR)ᴴ := by
      simp only [denS, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, hHerm.eq]
    calc
      denSᴴ * (matS - matSᴴ) * denS
        = denSᴴ * (matS * denS) - (denSᴴ * matSᴴ) * denS := by
            rw [Matrix.mul_sub denSᴴ matS matSᴴ,
              Matrix.sub_mul (denSᴴ * matS) (denSᴴ * matSᴴ) denS,
              Matrix.mul_assoc denSᴴ matS denS]
      _ = denSᴴ * matB - matB * denS := by rw [hSA, hAS]
      _ = (1 - matB * (diagonal diagR)ᴴ) * matB - matB * (1 - diagonal diagR * matB) := by
            rw [hDenH]
      _ = matB * (diagonal diagR - (diagonal diagR)ᴴ) * matB := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
              Matrix.mul_assoc]
            abel
  have hDiff : matS - matSᴴ = matSᴴ * (diagonal diagR - (diagonal diagR)ᴴ) * matS := by
    calc
      matS - matSᴴ
        = ((denS⁻¹)ᴴ * denSᴴ) * (matS - matSᴴ) * (denS * denS⁻¹) := by
            rw [hMulInvH, hMulInv, Matrix.one_mul, Matrix.mul_one]
      _ = (denS⁻¹)ᴴ * (denSᴴ * (matS - matSᴴ) * denS) * denS⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (denS⁻¹)ᴴ * (matB * (diagonal diagR - (diagonal diagR)ᴴ) * matB) * denS⁻¹ := by
            rw [hMid]
      _ = ((denS⁻¹)ᴴ * matB) * (diagonal diagR - (diagonal diagR)ᴴ) * (matB * denS⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = matSᴴ * (diagonal diagR - (diagonal diagR)ᴴ) * matS := by rw [← hSH, ← hMatS]
  have hDiag : (2 * Complex.I)⁻¹ • (diagonal diagR - (diagonal diagR)ᴴ) =
      diagonal (fun idxI => ((diagR idxI).im : ℂ)) := by
    ext rowI colJ
    by_cases hEq : rowI = colJ
    · subst hEq
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
        conjTranspose_apply, smul_eq_mul, Complex.star_def]
      have hTwoI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      apply mul_left_cancel₀ hTwoI
      rw [← mul_assoc, mul_inv_cancel₀ hTwoI, one_mul]
      apply Complex.ext
      · simp
      · simp
        ring
    · simp [Matrix.diagonal, hEq, Ne.symm hEq]
  rw [hDiff, ← Matrix.smul_mul, ← Matrix.mul_smul, hDiag]

private lemma resolvent_link {dimA : Type*} [Fintype dimA] [DecidableEq dimA]
    (matB matM1 matM2 : Matrix dimA dimA ℂ)
    (hDet1 : IsUnit (1 - matM1 * matB).det)
    (hDet2 : IsUnit (1 - matM2 * matB).det) :
    let matT := matB * (1 - matM1 * matB)⁻¹
    let matS := matB * (1 - matM2 * matB)⁻¹
    matT = (1 + matT * (matM1 - matM2)) * matS := by
  intro matT matS
  set den1 : Matrix dimA dimA ℂ := 1 - matM1 * matB
  set den2 : Matrix dimA dimA ℂ := 1 - matM2 * matB
  have hMatT : matT = matB * den1⁻¹ := rfl
  have hMatS : matS = matB * den2⁻¹ := rfl
  have hInv1 : den1⁻¹ * den1 = 1 := Matrix.nonsing_inv_mul den1 hDet1
  have hMul2 : den2 * den2⁻¹ = 1 := Matrix.mul_nonsing_inv den2 hDet2
  have hTDen1 : matT * den1 = matB := by
    rw [hMatT, Matrix.mul_assoc, hInv1, Matrix.mul_one]
  have hDiffDen : den2 = den1 + (matM1 - matM2) * matB := by
    simp only [den1, den2, Matrix.sub_mul]
    abel
  have hTDen2 : matT * den2 = (1 + matT * (matM1 - matM2)) * matB := by
    calc
      matT * den2 = matT * (den1 + (matM1 - matM2) * matB) := by rw [hDiffDen]
      _ = matT * den1 + matT * ((matM1 - matM2) * matB) := Matrix.mul_add _ _ _
      _ = matB + (matT * (matM1 - matM2)) * matB := by
            rw [hTDen1, ← Matrix.mul_assoc matT (matM1 - matM2) matB]
      _ = (1 + matT * (matM1 - matM2)) * matB := by rw [Matrix.add_mul, Matrix.one_mul]
  calc
    matT = matT * (den2 * den2⁻¹) := by rw [hMul2, Matrix.mul_one]
    _ = (matT * den2) * den2⁻¹ := (Matrix.mul_assoc matT den2 den2⁻¹).symm
    _ = ((1 + matT * (matM1 - matM2)) * matB) * den2⁻¹ := by rw [hTDen2]
    _ = (1 + matT * (matM1 - matM2)) * matS := by
          rw [Matrix.mul_assoc (1 + matT * (matM1 - matM2)) matB den2⁻¹, ← hMatS]

private lemma op_bound_gram {dimN dimA : Type*}
    [Fintype dimN] [DecidableEq dimN] [Fintype dimA] [DecidableEq dimA]
    (matL : Matrix dimN dimA ℂ) {valLam : ℝ} (hLam : 0 ≤ valLam)
    (hOpL : ∀ vecX : EuclideanSpace ℂ dimA, ‖Matrix.toEuclideanLin matL vecX‖ ≤ valLam * ‖vecX‖)
    (vecX : EuclideanSpace ℂ dimA) :
    ‖Matrix.toEuclideanLin (matLᴴ * matL) vecX‖ ≤ valLam ^ 2 * ‖vecX‖ := by
  set vecY : EuclideanSpace ℂ dimA := Matrix.toEuclideanLin (matLᴴ * matL) vecX
  have hAdj : ⟪vecY, vecY⟫_ℂ =
      ⟪Matrix.toEuclideanLin matL vecY, Matrix.toEuclideanLin matL vecX⟫_ℂ := by
    have h1 : vecY.ofLp = (matLᴴ * matL) *ᵥ vecX.ofLp := by
      funext idxI
      exact toEuclideanLin_coord (matLᴴ * matL) vecX idxI
    have h2 : (Matrix.toEuclideanLin matL vecY).ofLp = matL *ᵥ vecY.ofLp := by
      funext idxI
      exact toEuclideanLin_coord matL vecY idxI
    have h3 : (Matrix.toEuclideanLin matL vecX).ofLp = matL *ᵥ vecX.ofLp := by
      funext idxI
      exact toEuclideanLin_coord matL vecX idxI
    rw [inner_eq_star_dotProduct, inner_eq_star_dotProduct, h2, h3]
    calc
      star vecY.ofLp ⬝ᵥ vecY.ofLp
        = star vecY.ofLp ⬝ᵥ (matLᴴ * matL) *ᵥ vecX.ofLp := congrArg (star vecY.ofLp ⬝ᵥ ·) h1
      _ = star vecY.ofLp ⬝ᵥ matLᴴ *ᵥ (matL *ᵥ vecX.ofLp) := by rw [← Matrix.mulVec_mulVec]
      _ = (star vecY.ofLp ᵥ* matLᴴ) ⬝ᵥ (matL *ᵥ vecX.ofLp) := by rw [Matrix.dotProduct_mulVec]
      _ = star (matL *ᵥ vecY.ofLp) ⬝ᵥ (matL *ᵥ vecX.ofLp) := by rw [← star_mulVec_eq]
  have hSq : ‖vecY‖ ^ 2 ≤ valLam ^ 2 * ‖vecY‖ * ‖vecX‖ := by
    have hNormY : ‖⟪vecY, vecY⟫_ℂ‖ = ‖vecY‖ ^ 2 := by
      rw [inner_eq_star_dotProduct]
      have hSelf : star vecY.ofLp ⬝ᵥ vecY.ofLp = ((‖vecY‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun idxI _ => star_mul_self_eq_norm_sq (vecY idxI)
      rw [hSelf, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    calc
      ‖vecY‖ ^ 2 = ‖⟪vecY, vecY⟫_ℂ‖ := hNormY.symm
      _ = ‖⟪Matrix.toEuclideanLin matL vecY, Matrix.toEuclideanLin matL vecX⟫_ℂ‖ := by rw [hAdj]
      _ ≤ ‖Matrix.toEuclideanLin matL vecY‖ * ‖Matrix.toEuclideanLin matL vecX‖ :=
            norm_inner_le_norm _ _
      _ ≤ (valLam * ‖vecY‖) * (valLam * ‖vecX‖) :=
            mul_le_mul (hOpL vecY) (hOpL vecX) (norm_nonneg _) (mul_nonneg hLam (norm_nonneg _))
      _ = valLam ^ 2 * ‖vecY‖ * ‖vecX‖ := by ring
  by_cases hYZero : ‖vecY‖ = 0
  · rw [hYZero]
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  · have hYPos : 0 < ‖vecY‖ := lt_of_le_of_ne (norm_nonneg vecY) (Ne.symm hYZero)
    have hMul : ‖vecY‖ * ‖vecY‖ ≤ ‖vecY‖ * (valLam ^ 2 * ‖vecX‖) := by linarith
    exact le_of_mul_le_mul_left hMul hYPos

private lemma op_bound_diagonal {dimA : Type*} [Fintype dimA] [DecidableEq dimA]
    (diagR : dimA → ℂ) {valBound : ℝ} (hBound : 0 ≤ valBound)
    (hRnorm : ∀ idxI, ‖diagR idxI‖ ≤ valBound) (vecX : EuclideanSpace ℂ dimA) :
    ‖Matrix.toEuclideanLin (diagonal diagR) vecX‖ ≤ valBound * ‖vecX‖ := by
  have hSq : ‖Matrix.toEuclideanLin (diagonal diagR) vecX‖ ^ 2 ≤ (valBound * ‖vecX‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun idxI _ => ?_
    rw [toEuclideanLin_coord]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, norm_mul, mul_pow]
    have hRsq : ‖diagR idxI‖ ^ 2 ≤ valBound ^ 2 := by
      nlinarith [hRnorm idxI, norm_nonneg (diagR idxI)]
    exact mul_le_mul_of_nonneg_right hRsq (sq_nonneg _)
  have hNonneg : 0 ≤ valBound * ‖vecX‖ := mul_nonneg hBound (norm_nonneg _)
  have hSqrt := Real.sqrt_le_sqrt hSq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hNonneg] at hSqrt

private lemma hsSq_conjTranspose_rect {dimM dimN : Type*} [Fintype dimM] [Fintype dimN]
    (matM : Matrix dimM dimN ℂ) : hsSq matMᴴ = hsSq matM := by
  unfold hsSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun rowI _ => Finset.sum_congr rfl fun colJ _ => ?_
  simp [conjTranspose_apply]

private lemma hsSq_smul_real_rect {dimM dimN : Type*} [Fintype dimM] [Fintype dimN]
    (valC : ℝ) (matM : Matrix dimM dimN ℂ) :
    hsSq ((valC : ℂ) • matM) = valC ^ 2 * hsSq matM := by
  unfold hsSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun rowI _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun colJ _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]

private lemma hsSq_mul_left_le {dimM dimA dimB : Type*}
    [Fintype dimM] [DecidableEq dimM] [Fintype dimA] [DecidableEq dimA] [Fintype dimB]
    (matW : Matrix dimM dimA ℂ) (matM : Matrix dimA dimB ℂ)
    {valLam : ℝ} (hLam : 0 ≤ valLam)
    (hOpW : ∀ vecX : EuclideanSpace ℂ dimA, ‖Matrix.toEuclideanLin matW vecX‖ ≤ valLam * ‖vecX‖) :
    hsSq (matW * matM) ≤ valLam ^ 2 * hsSq matM := by
  unfold hsSq
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hRhs : valLam ^ 2 * ∑ idxK, ∑ colJ, ‖matM idxK colJ‖ ^ 2 =
      ∑ colJ, valLam ^ 2 * ∑ idxK, ‖matM idxK colJ‖ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hRhs]
  refine Finset.sum_le_sum fun colJ _ => ?_
  set colVec : EuclideanSpace ℂ dimA := WithLp.toLp 2 (fun idxK => matM idxK colJ)
  have hColL : ∑ rowI, ‖(matW * matM) rowI colJ‖ ^ 2 =
      ‖Matrix.toEuclideanLin matW colVec‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun rowI _ => ?_
    rw [toEuclideanLin_coord, Matrix.mul_apply]
  have hColR : ∑ idxK, ‖matM idxK colJ‖ ^ 2 = ‖colVec‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [hColL, hColR]
  have hLe := hOpW colVec
  have hSq : ‖Matrix.toEuclideanLin matW colVec‖ ^ 2 ≤ (valLam * ‖colVec‖) ^ 2 := by
    nlinarith [norm_nonneg (Matrix.toEuclideanLin matW colVec), norm_nonneg colVec]
  linarith [mul_pow valLam ‖colVec‖ 2]

private lemma hsSq_conj_rect_le {dimM dimA : Type*}
    [Fintype dimM] [DecidableEq dimM] [Fintype dimA] [DecidableEq dimA]
    (matW : Matrix dimM dimA ℂ) (matN : Matrix dimA dimA ℂ)
    {valLam : ℝ} (hLam : 0 ≤ valLam)
    (hOpW : ∀ vecX : EuclideanSpace ℂ dimA, ‖Matrix.toEuclideanLin matW vecX‖ ≤ valLam * ‖vecX‖) :
    hsSq (matW * matN * matWᴴ) ≤ valLam ^ 4 * hsSq matN := by
  have h1 : hsSq (matW * matN * matWᴴ) ≤ valLam ^ 2 * hsSq (matN * matWᴴ) := by
    rw [Matrix.mul_assoc]
    exact hsSq_mul_left_le matW (matN * matWᴴ) hLam hOpW
  have h2 : hsSq (matN * matWᴴ) ≤ valLam ^ 2 * hsSq matN := by
    calc
      hsSq (matN * matWᴴ) = hsSq ((matN * matWᴴ)ᴴ) := (hsSq_conjTranspose_rect _).symm
      _ = hsSq (matW * matNᴴ) := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ ≤ valLam ^ 2 * hsSq matNᴴ := hsSq_mul_left_le matW matNᴴ hLam hOpW
      _ = valLam ^ 2 * hsSq matN := by rw [hsSq_conjTranspose_rect]
  calc
    hsSq (matW * matN * matWᴴ) ≤ valLam ^ 2 * hsSq (matN * matWᴴ) := h1
    _ ≤ valLam ^ 2 * (valLam ^ 2 * hsSq matN) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = valLam ^ 4 * hsSq matN := by ring

private lemma sum_im_part_le {dimA : Type*} [Fintype dimA] [DecidableEq dimA]
    (matS : Matrix dimA dimA ℂ) (setQ' : Finset dimA) :
    ∑ rowI ∈ setQ', ∑ colJ ∈ setQ', ‖(((2 * Complex.I)⁻¹ • (matS - matSᴴ)) rowI colJ)‖ ^ 2 ≤
      ∑ rowI ∈ setQ', ∑ colJ ∈ setQ', ‖matS rowI colJ‖ ^ 2 := by
  have hPointwise : ∀ rowI colJ : dimA,
      ‖(((2 * Complex.I)⁻¹ • (matS - matSᴴ)) rowI colJ)‖ ^ 2 ≤
        (‖matS rowI colJ‖ ^ 2 + ‖matS colJ rowI‖ ^ 2) / 2 := by
    intro rowI colJ
    have hNormHalf : ‖(2 * Complex.I : ℂ)⁻¹‖ = 1 / 2 := by
      simp [one_div]
    have hStep : ‖(((2 * Complex.I)⁻¹ • (matS - matSᴴ)) rowI colJ)‖ ≤
        (‖matS rowI colJ‖ + ‖matS colJ rowI‖) / 2 := by
      simp only [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
        norm_mul, hNormHalf]
      have hSub : ‖matS rowI colJ - star (matS colJ rowI)‖ ≤
          ‖matS rowI colJ‖ + ‖matS colJ rowI‖ := by
        calc
          ‖matS rowI colJ - star (matS colJ rowI)‖
            ≤ ‖matS rowI colJ‖ + ‖star (matS colJ rowI)‖ := norm_sub_le _ _
          _ = ‖matS rowI colJ‖ + ‖matS colJ rowI‖ := by rw [norm_star]
      linarith
    have hSq : ‖(((2 * Complex.I)⁻¹ • (matS - matSᴴ)) rowI colJ)‖ ^ 2 ≤
        ((‖matS rowI colJ‖ + ‖matS colJ rowI‖) / 2) ^ 2 := by
      nlinarith [norm_nonneg (((2 * Complex.I)⁻¹ • (matS - matSᴴ)) rowI colJ),
        norm_nonneg (matS rowI colJ), norm_nonneg (matS colJ rowI)]
    nlinarith [sq_nonneg (‖matS rowI colJ‖ - ‖matS colJ rowI‖)]
  calc
    ∑ rowI ∈ setQ', ∑ colJ ∈ setQ', ‖(((2 * Complex.I)⁻¹ • (matS - matSᴴ)) rowI colJ)‖ ^ 2
      ≤ ∑ rowI ∈ setQ', ∑ colJ ∈ setQ', (‖matS rowI colJ‖ ^ 2 + ‖matS colJ rowI‖ ^ 2) / 2 :=
          Finset.sum_le_sum fun rowI _ => Finset.sum_le_sum fun colJ _ => hPointwise rowI colJ
    _ = (∑ rowI ∈ setQ', ∑ colJ ∈ setQ', ‖matS rowI colJ‖ ^ 2) / 2 +
        (∑ rowI ∈ setQ', ∑ colJ ∈ setQ', ‖matS colJ rowI‖ ^ 2) / 2 := by
          simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
    _ = ∑ rowI ∈ setQ', ∑ colJ ∈ setQ', ‖matS rowI colJ‖ ^ 2 := by
          rw [Finset.sum_comm (s := setQ') (t := setQ') (f := fun rowI colJ => ‖matS colJ rowI‖ ^ 2)]
          ring

private def projMask {dimN : Type*} [DecidableEq dimN] (setQ : Finset dimN) :
    Matrix dimN dimN ℂ :=
  diagonal fun idxI => if idxI ∈ setQ then (1 : ℂ) else 0

private lemma projMask_conjTranspose {dimN : Type*} [DecidableEq dimN] (setQ : Finset dimN) :
    (projMask setQ)ᴴ = projMask setQ := by
  ext rowI colJ
  by_cases hEq : rowI = colJ
  · subst hEq
    by_cases hMem : rowI ∈ setQ <;> simp [projMask, hMem]
  · simp [projMask, Matrix.diagonal, hEq, Ne.symm hEq]

private lemma projMask_mul_mul_apply {dimN : Type*} [Fintype dimN] [DecidableEq dimN]
    (setQ : Finset dimN) (matM : Matrix dimN dimN ℂ) (rowI colJ : dimN) :
    (projMask setQ * matM * projMask setQ) rowI colJ =
      if rowI ∈ setQ ∧ colJ ∈ setQ then matM rowI colJ else 0 := by
  simp only [projMask, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hI : rowI ∈ setQ <;> by_cases hJ : colJ ∈ setQ <;> simp [hI, hJ]

private lemma hsSq_projMask {dimN : Type*} [Fintype dimN] [DecidableEq dimN]
    (setQ : Finset dimN) (matM : Matrix dimN dimN ℂ) :
    hsSq (projMask setQ * matM * projMask setQ) =
      ∑ rowI ∈ setQ, ∑ colJ ∈ setQ, ‖matM rowI colJ‖ ^ 2 := by
  unfold hsSq
  simp_rw [projMask_mul_mul_apply]
  calc
    ∑ rowI : dimN, ∑ colJ : dimN, ‖if rowI ∈ setQ ∧ colJ ∈ setQ then matM rowI colJ else 0‖ ^ 2
      = ∑ rowI : dimN, if rowI ∈ setQ then ∑ colJ ∈ setQ, ‖matM rowI colJ‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun rowI _ => ?_
          by_cases hI : rowI ∈ setQ
          · have hRow : ∀ colJ : dimN,
                ‖if rowI ∈ setQ ∧ colJ ∈ setQ then matM rowI colJ else 0‖ ^ 2 =
                  if colJ ∈ setQ then ‖matM rowI colJ‖ ^ 2 else 0 := fun colJ => by
              by_cases hJ : colJ ∈ setQ <;> simp [hI, hJ]
            simp_rw [hRow]
            rw [if_pos hI, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          · simp [hI]
    _ = ∑ rowI ∈ setQ, ∑ colJ ∈ setQ, ‖matM rowI colJ‖ ^ 2 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma projMask_mul_eq_mul_projMask {dimN dimA : Type*}
    [Fintype dimN] [DecidableEq dimN] [Fintype dimA] [DecidableEq dimA]
    (matL : Matrix dimN dimA ℂ) (setQ : Finset dimN) (setQ' : Finset dimA)
    (hZero : ∀ rowI ∈ setQ, ∀ idxK, idxK ∉ setQ' → matL rowI idxK = 0) :
    projMask setQ * matL = projMask setQ * matL * projMask setQ' := by
  ext rowI idxK
  simp only [projMask, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hI : rowI ∈ setQ
  · by_cases hK : idxK ∈ setQ'
    · simp [hI, hK]
    · simp [hI, hK, hZero rowI hI idxK hK]
  · simp [hI]

private lemma op_bound_projMask_mul {dimN dimA : Type*}
    [Fintype dimN] [DecidableEq dimN] [Fintype dimA] [DecidableEq dimA]
    (setQ : Finset dimN) (matL : Matrix dimN dimA ℂ) {valLam : ℝ} (hLam : 0 ≤ valLam)
    (hOpL : ∀ vecX : EuclideanSpace ℂ dimA, ‖Matrix.toEuclideanLin matL vecX‖ ≤ valLam * ‖vecX‖)
    (vecX : EuclideanSpace ℂ dimA) :
    ‖Matrix.toEuclideanLin (projMask setQ * matL) vecX‖ ≤ valLam * ‖vecX‖ := by
  have hSq : ‖Matrix.toEuclideanLin (projMask setQ * matL) vecX‖ ^ 2 ≤
      ‖Matrix.toEuclideanLin matL vecX‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun rowI _ => ?_
    rw [toEuclideanLin_mul_apply, toEuclideanLin_coord]
    simp only [projMask, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    by_cases hI : rowI ∈ setQ <;> simp [hI, sq_nonneg]
  have hLe : ‖Matrix.toEuclideanLin (projMask setQ * matL) vecX‖ ≤
      ‖Matrix.toEuclideanLin matL vecX‖ := by
    have hSqrt := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hSqrt
  exact hLe.trans (hOpL vecX)

private lemma im_conj_right {dimN dimA : Type*} [Fintype dimN] [Fintype dimA]
    (matL : Matrix dimN dimA ℂ) (matT : Matrix dimA dimA ℂ) :
    (2 * Complex.I)⁻¹ • (matL * matT * matLᴴ - (matL * matT * matLᴴ)ᴴ) =
      matL * ((2 * Complex.I)⁻¹ • (matT - matTᴴ)) * matLᴴ := by
  have hDiff : matL * matT * matLᴴ - (matL * matT * matLᴴ)ᴴ =
      matL * (matT - matTᴴ) * matLᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  rw [hDiff, ← Matrix.smul_mul, ← Matrix.mul_smul]

private lemma op_bound_perturbation {dimN dimA : Type*}
    [Fintype dimN] [DecidableEq dimN] [Fintype dimA] [DecidableEq dimA]
    (matL : Matrix dimN dimA ℂ) (diagR : dimA → ℂ) (matT : Matrix dimA dimA ℂ)
    {valLam valP : ℝ} (hLam : 0 ≤ valLam)
    (hOpL : ∀ vecX : EuclideanSpace ℂ dimA, ‖Matrix.toEuclideanLin matL vecX‖ ≤ valLam * ‖vecX‖)
    (hRnorm : ∀ idxI, ‖diagR idxI‖ ≤ valP)
    (hOpT : ∀ vecU : EuclideanSpace ℂ dimA, ‖Matrix.toEuclideanLin matT vecU‖ ≤ 1 * ‖vecU‖)
    (vecX : EuclideanSpace ℂ dimA) :
    ‖Matrix.toEuclideanLin
        (1 + matT * (Complex.I • (matLᴴ * matL) - diagonal diagR)) vecX‖ ≤
      (1 + valLam ^ 2 + |valP|) * ‖vecX‖ := by
  have hOpGram : ‖Matrix.toEuclideanLin (matLᴴ * matL) vecX‖ ≤ valLam ^ 2 * ‖vecX‖ :=
    op_bound_gram matL hLam hOpL vecX
  have hOpR : ‖Matrix.toEuclideanLin (diagonal diagR) vecX‖ ≤ |valP| * ‖vecX‖ :=
    op_bound_diagonal diagR (abs_nonneg valP)
      (fun idxI => (hRnorm idxI).trans (le_abs_self valP)) vecX
  have hOpV :
      ‖Matrix.toEuclideanLin (Complex.I • (matLᴴ * matL) - diagonal diagR) vecX‖ ≤
        (valLam ^ 2 + |valP|) * ‖vecX‖ := by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply]
    calc
      ‖Complex.I • Matrix.toEuclideanLin (matLᴴ * matL) vecX -
          Matrix.toEuclideanLin (diagonal diagR) vecX‖
        ≤ ‖Complex.I • Matrix.toEuclideanLin (matLᴴ * matL) vecX‖ +
            ‖Matrix.toEuclideanLin (diagonal diagR) vecX‖ := norm_sub_le _ _
      _ = ‖Matrix.toEuclideanLin (matLᴴ * matL) vecX‖ +
            ‖Matrix.toEuclideanLin (diagonal diagR) vecX‖ := by
              rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ valLam ^ 2 * ‖vecX‖ + |valP| * ‖vecX‖ := add_le_add hOpGram hOpR
      _ = (valLam ^ 2 + |valP|) * ‖vecX‖ := by ring
  rw [map_add, LinearMap.add_apply, toEuclideanLin_one_apply, toEuclideanLin_mul_apply]
  have hTstep := hOpT (Matrix.toEuclideanLin (Complex.I • (matLᴴ * matL) - diagonal diagR) vecX)
  have hTri := norm_add_le vecX
    (Matrix.toEuclideanLin matT
      (Matrix.toEuclideanLin (Complex.I • (matLᴴ * matL) - diagonal diagR) vecX))
  calc
    ‖vecX + Matrix.toEuclideanLin matT
        (Matrix.toEuclideanLin (Complex.I • (matLᴴ * matL) - diagonal diagR) vecX)‖
      ≤ ‖vecX‖ + ‖Matrix.toEuclideanLin matT
          (Matrix.toEuclideanLin (Complex.I • (matLᴴ * matL) - diagonal diagR) vecX)‖ := hTri
    _ ≤ ‖vecX‖ + 1 * ‖Matrix.toEuclideanLin
          (Complex.I • (matLᴴ * matL) - diagonal diagR) vecX‖ := by linarith [hTstep]
    _ ≤ ‖vecX‖ + 1 * ((valLam ^ 2 + |valP|) * ‖vecX‖) := by linarith [hOpV]
    _ = (1 + valLam ^ 2 + |valP|) * ‖vecX‖ := by ring

private lemma posSemidef_imT_le_imS {dimN dimA : Type*}
    [Fintype dimN] [DecidableEq dimN] [Fintype dimA] [DecidableEq dimA]
    (matL : Matrix dimN dimA ℂ) (matT matS matK imT imS : Matrix dimA dimA ℂ)
    (diagR : dimA → ℂ) {valP valLam valCK : ℝ}
    (hp : 0 < valP) (hLam : 0 ≤ valLam) (hCK : 0 ≤ valCK)
    (hRim : ∀ idxI, valP ≤ (diagR idxI).im)
    (hOpL : ∀ vecX : EuclideanSpace ℂ dimA, ‖Matrix.toEuclideanLin matL vecX‖ ≤ valLam * ‖vecX‖)
    (hOpK : ∀ vecX : EuclideanSpace ℂ dimA, ‖Matrix.toEuclideanLin matK vecX‖ ≤ valCK * ‖vecX‖)
    (hLink : matT = matK * matS)
    (hImTeq : imT = matTᴴ * (matLᴴ * matL) * matT)
    (hImSeq : imS = matSᴴ * diagonal (fun idxI => ((diagR idxI).im : ℂ)) * matS) :
    imT.PosSemidef ∧ (((valLam ^ 2 * valCK ^ 2 / valP : ℝ) : ℂ) • imS - imT).PosSemidef := by
  have hPosImT : imT.PosSemidef := by
    rw [hImTeq]
    exact posSemidef_conj_left (posSemidef_conjTranspose_mul_self_aux matL) matT
  have hPos1 : (((valLam ^ 2 : ℝ) : ℂ) • (matTᴴ * matT) - imT).PosSemidef := by
    have hPosL := posSemidef_bound_sub_conjTranspose_mul_self matL hLam hOpL
    have hP1 := posSemidef_conj_left hPosL matT
    have hEq1 : matTᴴ * (((valLam ^ 2 : ℝ) : ℂ) • (1 : Matrix dimA dimA ℂ) - matLᴴ * matL) * matT =
        ((valLam ^ 2 : ℝ) : ℂ) • (matTᴴ * matT) - imT := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        ← hImTeq]
    rwa [hEq1] at hP1
  have hPos2 : (((valCK ^ 2 : ℝ) : ℂ) • (matSᴴ * matS) - matTᴴ * matT).PosSemidef := by
    have hPosK := posSemidef_bound_sub_conjTranspose_mul_self matK hCK hOpK
    have hP2 := posSemidef_conj_left hPosK matS
    have hEq2 : matSᴴ * (((valCK ^ 2 : ℝ) : ℂ) • (1 : Matrix dimA dimA ℂ) - matKᴴ * matK) * matS =
        ((valCK ^ 2 : ℝ) : ℂ) • (matSᴴ * matS) - matTᴴ * matT := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hLink, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rwa [hEq2] at hP2
  have hPos3 : (((valP⁻¹ : ℝ) : ℂ) • imS - matSᴴ * matS).PosSemidef := by
    have hPosDiag := posSemidef_diagonal_real (fun idxI => (diagR idxI).im - valP)
      (fun idxI => sub_nonneg.mpr (hRim idxI))
    have hDiagSub : diagonal (fun idxI => (((diagR idxI).im - valP : ℝ) : ℂ)) =
        diagonal (fun idxI => ((diagR idxI).im : ℂ)) - (valP : ℂ) • (1 : Matrix dimA dimA ℂ) := by
      ext rowI colJ
      by_cases hEq : rowI = colJ
      · subst hEq
        simp [Matrix.diagonal]
      · simp [Matrix.diagonal, hEq]
    have hP3 := posSemidef_conj_left hPosDiag matS
    have hEq3 : matSᴴ * diagonal (fun idxI => (((diagR idxI).im - valP : ℝ) : ℂ)) * matS =
        imS - (valP : ℂ) • (matSᴴ * matS) := by
      rw [hDiagSub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, ← hImSeq]
    rw [hEq3] at hP3
    have hScaled := posSemidef_smul_real (inv_nonneg.mpr hp.le) hP3
    have hEq3' : ((valP⁻¹ : ℝ) : ℂ) • (imS - (valP : ℂ) • (matSᴴ * matS)) =
        ((valP⁻¹ : ℝ) : ℂ) • imS - matSᴴ * matS := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne',
        Complex.ofReal_one, one_smul]
    rwa [hEq3'] at hScaled
  refine ⟨hPosImT, ?_⟩
  have hComb := posSemidef_add_aux
    (posSemidef_add_aux hPos1 (posSemidef_smul_real (sq_nonneg valLam) hPos2))
    (posSemidef_smul_real (mul_nonneg (sq_nonneg valLam) (sq_nonneg valCK)) hPos3)
  have hAlg :
      (((valLam ^ 2 : ℝ) : ℂ) • (matTᴴ * matT) - imT) +
        ((valLam ^ 2 : ℝ) : ℂ) • (((valCK ^ 2 : ℝ) : ℂ) • (matSᴴ * matS) - matTᴴ * matT) +
        ((valLam ^ 2 * valCK ^ 2 : ℝ) : ℂ) • (((valP⁻¹ : ℝ) : ℂ) • imS - matSᴴ * matS) =
      ((valLam ^ 2 * valCK ^ 2 / valP : ℝ) : ℂ) • imS - imT := by
    simp only [smul_sub, smul_smul, ← Complex.ofReal_mul]
    rw [div_eq_mul_inv]
    abel
  rwa [hAlg] at hComb

private lemma block_hsSq_bound {dimN dimA : Type*}
    [Fintype dimN] [DecidableEq dimN] [Fintype dimA] [DecidableEq dimA]
    (matL : Matrix dimN dimA ℂ) (imG : Matrix dimN dimN ℂ)
    (imT imS matS : Matrix dimA dimA ℂ) (setQ : Finset dimN) (setQ' : Finset dimA)
    {valC1 valLam : ℝ} (hLam : 0 ≤ valLam)
    (hOpL : ∀ vecX : EuclideanSpace ℂ dimA, ‖Matrix.toEuclideanLin matL vecX‖ ≤ valLam * ‖vecX‖)
    (hLzero : ∀ rowI ∈ setQ, ∀ idxK, idxK ∉ setQ' → matL rowI idxK = 0)
    (hImGeq : imG = matL * imT * matLᴴ)
    (hImSdef : imS = (2 * Complex.I)⁻¹ • (matS - matSᴴ))
    (hPosImT : imT.PosSemidef)
    (hPosDiff : ((valC1 : ℂ) • imS - imT).PosSemidef) :
    ∑ rowI ∈ setQ, ∑ colJ ∈ setQ, ‖imG rowI colJ‖ ^ 2 ≤
      (valC1 ^ 2 * valLam ^ 4) * ∑ rowI ∈ setQ', ∑ colJ ∈ setQ', ‖matS rowI colJ‖ ^ 2 := by
  set matW : Matrix dimN dimA ℂ := projMask setQ * matL
  set imT' : Matrix dimA dimA ℂ := projMask setQ' * imT * projMask setQ'
  set imS' : Matrix dimA dimA ℂ := projMask setQ' * imS * projMask setQ'
  have hWProj : matW = matW * projMask setQ' :=
    projMask_mul_eq_mul_projMask matL setQ setQ' hLzero
  have hBlockEq : projMask setQ * imG * projMask setQ = matW * imT' * matWᴴ := by
    calc
      projMask setQ * imG * projMask setQ
        = projMask setQ * (matL * imT * matLᴴ) * (projMask setQ)ᴴ := by
            rw [hImGeq, projMask_conjTranspose]
      _ = matW * imT * matWᴴ := by
            simp only [matW, conjTranspose_mul, Matrix.mul_assoc]
      _ = (matW * projMask setQ') * imT * (matW * projMask setQ')ᴴ := by
            rw [← hWProj]
      _ = matW * imT' * matWᴴ := by
            simp only [imT', conjTranspose_mul, projMask_conjTranspose, Matrix.mul_assoc]
  set matB : Matrix dimN dimN ℂ := matW * imT' * matWᴴ
  set matD : Matrix dimN dimN ℂ := (valC1 : ℂ) • (matW * imS' * matWᴴ)
  have hPosImT' : imT'.PosSemidef := by
    have hP := posSemidef_conj_left hPosImT (projMask setQ')
    rwa [projMask_conjTranspose] at hP
  have hPosDiff' : ((valC1 : ℂ) • imS' - imT').PosSemidef := by
    have hP := posSemidef_conj_left hPosDiff (projMask setQ')
    rw [projMask_conjTranspose] at hP
    have hEq : projMask setQ' * ((valC1 : ℂ) • imS - imT) * projMask setQ' =
        (valC1 : ℂ) • imS' - imT' := by
      simp only [imS', imT', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rwa [hEq] at hP
  have hPosB : matB.PosSemidef := posSemidef_conj_right hPosImT' matW
  have hPosDSubB : (matD - matB).PosSemidef := by
    have hP := posSemidef_conj_right hPosDiff' matW
    have hEq : matW * ((valC1 : ℂ) • imS' - imT') * matWᴴ = matD - matB := by
      simp only [matD, matB, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rwa [hEq] at hP
  have hPosDAddB : (matD + matB).PosSemidef := by
    have hP := posSemidef_add_aux hPosDSubB (posSemidef_add_aux hPosB hPosB)
    have hEq : (matD - matB) + (matB + matB) = matD + matB := by abel
    rwa [hEq] at hP
  have hOpW : ∀ vecX : EuclideanSpace ℂ dimA,
      ‖Matrix.toEuclideanLin matW vecX‖ ≤ valLam * ‖vecX‖ :=
    op_bound_projMask_mul setQ matL hLam hOpL
  have hImBound : ∑ rowI ∈ setQ', ∑ colJ ∈ setQ', ‖imS rowI colJ‖ ^ 2 ≤
      ∑ rowI ∈ setQ', ∑ colJ ∈ setQ', ‖matS rowI colJ‖ ^ 2 := by
    rw [hImSdef]
    exact sum_im_part_le matS setQ'
  have hConstNonneg : 0 ≤ valC1 ^ 2 * valLam ^ 4 := by positivity
  calc
    ∑ rowI ∈ setQ, ∑ colJ ∈ setQ, ‖imG rowI colJ‖ ^ 2
      = hsSq (projMask setQ * imG * projMask setQ) := (hsSq_projMask setQ imG).symm
    _ = hsSq matB := by rw [hBlockEq]
    _ ≤ hsSq matD := prop_5_4_hs_comparison matB matD hPosDSubB hPosDAddB
    _ = valC1 ^ 2 * hsSq (matW * imS' * matWᴴ) := hsSq_smul_real_rect valC1 _
    _ ≤ valC1 ^ 2 * (valLam ^ 4 * hsSq imS') :=
          mul_le_mul_of_nonneg_left (hsSq_conj_rect_le matW imS' hLam hOpW) (sq_nonneg _)
    _ = (valC1 ^ 2 * valLam ^ 4) * ∑ rowI ∈ setQ', ∑ colJ ∈ setQ', ‖imS rowI colJ‖ ^ 2 := by
          rw [hsSq_projMask setQ' imS]
          ring
    _ ≤ (valC1 ^ 2 * valLam ^ 4) * ∑ rowI ∈ setQ', ∑ colJ ∈ setQ', ‖matS rowI colJ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hImBound hConstNonneg

/-- The block of `Im 𝒢` on `Q` is bounded in the Hilbert--Schmidt norm by the block of `S` on `Q'`,
if `L` connects `Q` only with `Q'`. -/
theorem damping_imaginary (p P Λ : ℝ) (hp : 0 < p) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n a : Type) [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
      (BA : Matrix a a ℂ) (R : a → ℂ) (L : Matrix n a ℂ) (Q : Finset n) (Q' : Finset a),
      BA.IsHermitian → (∀ i, p ≤ (R i).im) → (∀ i, ‖R i‖ ≤ P) → (Lᴴ * L - 1).PosSemidef →
      ‖L‖ ≤ Λ → (∀ i ∈ Q, ∀ k, k ∉ Q' → L i k = 0) →
      let S := BA * (1 - diagonal R * BA)⁻¹
      let G := cayley Complex.I (L * BA * Lᴴ)
      ∑ i ∈ Q, ∑ j ∈ Q, ‖((2 * Complex.I)⁻¹ • (G - Gᴴ)) i j‖ ^ 2 ≤
        C * ∑ i ∈ Q', ∑ j ∈ Q', ‖S i j‖ ^ 2 := by
  set valCK : ℝ := 1 + Λ ^ 2 + |P|
  set valC1 : ℝ := Λ ^ 2 * valCK ^ 2 / p
  set valC : ℝ := valC1 ^ 2 * Λ ^ 4
  have hLamPos : 0 < Λ := by linarith
  have hLamNonneg : 0 ≤ Λ := hLamPos.le
  have hCKPos : 0 < valCK := by
    dsimp [valCK]
    positivity
  have hC1Pos : 0 < valC1 := by
    dsimp [valC1]
    positivity
  have hCPos : 0 < valC := by
    dsimp [valC]
    positivity
  refine ⟨valC, hCPos, ?_⟩
  intro dimN dimA _ _ _ _ matBA diagR matL setQ setQ' hBA hRim hRnorm hLpos hLnorm hLzero
  dsimp only
  have hM1Mul : (Complex.I • (matLᴴ * matL)) * matBA = Complex.I • (matLᴴ * matL * matBA) :=
    Matrix.smul_mul Complex.I (matLᴴ * matL) matBA
  have hDamp := prop_5_4_damping matBA matL hBA
  have hImGeq :
      (2 * Complex.I)⁻¹ • (cayley Complex.I (matL * matBA * matLᴴ) -
          (cayley Complex.I (matL * matBA * matLᴴ))ᴴ) =
        matL * ((2 * Complex.I)⁻¹ • (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹ -
          (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹)ᴴ)) * matLᴴ := by
    rw [hDamp.1]
    exact im_conj_right matL (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹)
  have hIm1 := im_inner_i_gram_ge matL hLpos
  have hIm2 := im_inner_diagonal_ge diagR hRim
  have hDet1 : IsUnit (1 - (Complex.I • (matLᴴ * matL)) * matBA).det :=
    damping_isUnit_det matBA (Complex.I • (matLᴴ * matL)) hBA zero_lt_one hIm1
  have hDet2 : IsUnit (1 - diagonal diagR * matBA).det :=
    damping_isUnit_det matBA (diagonal diagR) hBA hp hIm2
  have hOpT : ∀ vecU : EuclideanSpace ℂ dimA,
      ‖Matrix.toEuclideanLin (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹) vecU‖ ≤
        1 * ‖vecU‖ := by
    intro vecU
    have hBd := damping_op_bound matBA (Complex.I • (matLᴴ * matL)) hBA zero_lt_one hIm1 vecU
    rw [inv_one, hM1Mul] at hBd
    exact hBd
  have hOpL : ∀ vecX : EuclideanSpace ℂ dimA,
      ‖Matrix.toEuclideanLin matL vecX‖ ≤ Λ * ‖vecX‖ := fun vecX =>
    (norm_toEuclideanLin_le matL vecX).trans
      (mul_le_mul_of_nonneg_right hLnorm (norm_nonneg vecX))
  have hOpK := op_bound_perturbation matL diagR
    (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹) hLamNonneg hOpL hRnorm hOpT
  have hLink :
      matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹ =
        (1 + (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹) *
          (Complex.I • (matLᴴ * matL) - diagonal diagR)) *
          (matBA * (1 - diagonal diagR * matBA)⁻¹) := by
    have hRes := resolvent_link matBA (Complex.I • (matLᴴ * matL)) (diagonal diagR) hDet1 hDet2
    dsimp only at hRes
    rwa [hM1Mul] at hRes
  have hImSeq := im_damped_diagonal matBA diagR hBA hDet2
  dsimp only at hImSeq
  have hPosBoth := posSemidef_imT_le_imS matL
    (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹)
    (matBA * (1 - diagonal diagR * matBA)⁻¹)
    (1 + (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹) *
      (Complex.I • (matLᴴ * matL) - diagonal diagR))
    ((2 * Complex.I)⁻¹ • (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹ -
      (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹)ᴴ))
    ((2 * Complex.I)⁻¹ • (matBA * (1 - diagonal diagR * matBA)⁻¹ -
      (matBA * (1 - diagonal diagR * matBA)⁻¹)ᴴ))
    diagR hp hLamNonneg hCKPos.le hRim hOpL hOpK hLink hDamp.2 hImSeq
  exact block_hsSq_bound matL
    ((2 * Complex.I)⁻¹ • (cayley Complex.I (matL * matBA * matLᴴ) -
      (cayley Complex.I (matL * matBA * matLᴴ))ᴴ))
    ((2 * Complex.I)⁻¹ • (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹ -
      (matBA * (1 - Complex.I • (matLᴴ * matL * matBA))⁻¹)ᴴ))
    ((2 * Complex.I)⁻¹ • (matBA * (1 - diagonal diagR * matBA)⁻¹ -
      (matBA * (1 - diagonal diagR * matBA)⁻¹)ᴴ))
    (matBA * (1 - diagonal diagR * matBA)⁻¹)
    setQ setQ' hLamNonneg hOpL hLzero hImGeq rfl hPosBoth.1 hPosBoth.2

end AndersonDiffusion.Fixed
