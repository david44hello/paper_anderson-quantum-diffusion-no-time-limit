-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Fixed.Recovery
public import AndersonDiffusion.Defs.Finite
public import Mathlib.Tactic.Abel
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Tactic

/-!
# The approximation after the recovery, in the proof of Lemma 5.2

`Π` is the projection to the active sites `A` together with the terminal sites `K` that can be
recovered. The compression of `s (H - E)⁻¹` to `Π` is `Lam B_A Lamᴴ` up to an error of size `s`,
where `B_A` is the compression to `A` and `Lam` is the recovery map of Lemma 5.1.
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The recovered terminal sites `K`: none of them is active, their rank is at most `n`, and every
successor of a site in `K` is active or lies in `K` and has a smaller rank. -/
structure Recoverable {d L : ℕ} (j₀ : Fin d) (n : ℕ) (A K : Finset (Fin d → ZMod L))
    (rank : (Fin d → ZMod L) → ℕ) : Prop where
  disjoint : Disjoint A K
  bounded : ∀ x ∈ K, rank x ≤ n
  closed : ∀ x ∈ K, ∀ y ∈ successors j₀ x, y ∈ A ∨ (y ∈ K ∧ rank y < rank x)

/-- The coordinate projection to a set of sites. -/
noncomputable def siteMask {d L : ℕ} (T : Finset (Fin d → ZMod L)) : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ :=
  diagonal fun i => if i ∈ T then 1 else 0

/-- The compression of `s (H - E)⁻¹` to the active sites, for invertible `H - E`. Here `H - E` is `torusMatrix v`. -/
noncomputable def activeInverse {d L : ℕ} [NeZero L] (v : (Fin d → ZMod L) → ℝ) (A : Finset (Fin d → ZMod L)) (s : ℝ) :
    Matrix A A ℂ :=
  ((s : ℂ) • (torusMatrix v)⁻¹).submatrix Subtype.val Subtype.val

private theorem siteMask_conjTranspose {d L : ℕ}
    (sites : Finset (Fin d → ZMod L)) :
    (siteMask sites)ᴴ = siteMask sites := by
  classical
  ext row column
  by_cases hsame : row = column
  · subst column
    by_cases hrow : row ∈ sites <;>
      simp [siteMask, Matrix.conjTranspose_apply, Matrix.diagonal_apply, hrow]
  · simp [siteMask, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      hsame, Ne.symm hsame]

private theorem recovery_mul_siteMask {d L : ℕ} [NeZero L]
    (active : Finset (Fin d → ZMod L))
    (recovery : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ)
    (hcolumns : ∀ row column, column ∉ active → recovery row column = 0) :
    recovery * siteMask active = recovery := by
  classical
  ext row column
  by_cases hcolumn : column ∈ active
  · simp [siteMask, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, hcolumn]
  · simp [siteMask, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, hcolumn,
      hcolumns row column hcolumn]

private theorem recovery_active_block {d L : ℕ} [NeZero L]
    (active : Finset (Fin d → ZMod L))
    (recovery : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ)
    (hrows : ∀ row ∈ active, ∀ column,
      recovery row column = if row = column then 1 else 0) :
    recovery.submatrix Subtype.val Subtype.val = (1 : Matrix active active ℂ) := by
  classical
  ext activeRow activeColumn
  change recovery activeRow.val activeColumn.val =
    (1 : Matrix active active ℂ) activeRow activeColumn
  rw [hrows activeRow.val activeRow.property activeColumn.val]
  by_cases hsame : activeRow = activeColumn
  · subst activeColumn
    simp
  · have hvalues : activeRow.val ≠ activeColumn.val := by
      intro hequal
      exact hsame (Subtype.ext hequal)
    simp [Matrix.one_apply, hsame, hvalues]

private theorem torusMatrix_isHermitian {dimension sideLength : ℕ}
    (potential : (Fin dimension → ZMod sideLength) → ℝ) :
    (torusMatrix potential).IsHermitian := by
  classical
  have hstar (rowSite columnSite : Fin dimension → ZMod sideLength) :
      star (torusMatrix potential rowSite columnSite) =
        torusMatrix potential rowSite columnSite := by
    change (starRingEnd ℂ) (torusMatrix potential rowSite columnSite) =
      torusMatrix potential rowSite columnSite
    unfold torusMatrix
    rw [map_add, map_neg, map_sum]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro direction _hdirection
      rw [map_add]
      congr 1 <;> split_ifs <;> simp
    · split_ifs <;> simp
  change (torusMatrix potential)ᴴ = torusMatrix potential
  ext row column
  have hplus (direction : Fin dimension) :
      (row = column + Pi.single direction 1) ↔
        (column = row - Pi.single direction 1) := by
    rw [eq_sub_iff_add_eq]
    exact eq_comm
  have hminus (direction : Fin dimension) :
      (row = column - Pi.single direction 1) ↔
        (column = row + Pi.single direction 1) := by
    rw [eq_sub_iff_add_eq]
    exact eq_comm
  have hsum :
      (∑ direction : Fin dimension,
        ((if row = column + Pi.single direction 1 then (1 : ℂ) else 0) +
          (if row = column - Pi.single direction 1 then (1 : ℂ) else 0))) =
      (∑ direction : Fin dimension,
        ((if column = row + Pi.single direction 1 then (1 : ℂ) else 0) +
          (if column = row - Pi.single direction 1 then (1 : ℂ) else 0))) := by
    apply Finset.sum_congr rfl
    intro direction _hdirection
    simp only [hplus direction, hminus direction]
    exact add_comm _ _
  change star (torusMatrix potential column row) = torusMatrix potential row column
  rw [hstar]
  unfold torusMatrix
  rw [hsum]
  by_cases hsame : row = column
  · subst column
    rfl
  · simp only [hsame, Ne.symm hsame, if_false]

private theorem hsSq_real_smul {rows columns : Type*}
    [Fintype rows] [Fintype columns]
    (scale : ℝ) (matrixValue : Matrix rows columns ℂ) :
    hsSq ((scale : ℂ) • matrixValue) = scale ^ 2 * hsSq matrixValue := by
  simp only [hsSq, Matrix.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum]

private theorem activeInverse_real_smul {dimension sideLength : ℕ} [NeZero sideLength]
    (potential : (Fin dimension → ZMod sideLength) → ℝ)
    (active : Finset (Fin dimension → ZMod sideLength)) (scale : ℝ) :
    activeInverse potential active scale =
      (scale : ℂ) • activeInverse potential active 1 := by
  ext activeRow activeColumn
  simp [activeInverse, Matrix.submatrix, Matrix.smul_apply]

private theorem recovery_error_real_smul {dimension sideLength : ℕ} [NeZero sideLength]
    (potential : (Fin dimension → ZMod sideLength) → ℝ)
    (active kept : Finset (Fin dimension → ZMod sideLength))
    (restricted : Matrix (Fin dimension → ZMod sideLength) active ℂ)
    (scale : ℝ) :
    siteMask (active ∪ kept) *
        ((scale : ℂ) • (torusMatrix potential)⁻¹) *
        siteMask (active ∪ kept) -
      restricted * activeInverse potential active scale * restrictedᴴ =
    (scale : ℂ) •
      (siteMask (active ∪ kept) * (torusMatrix potential)⁻¹ *
          siteMask (active ∪ kept) -
        restricted * activeInverse potential active 1 * restrictedᴴ) := by
  rw [activeInverse_real_smul potential active scale]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private noncomputable def coordinateInclusion {siteIndex : Type*} [DecidableEq siteIndex]
    (active : Finset siteIndex) : Matrix siteIndex active ℂ :=
  fun row column => if row = column.val then 1 else 0

private theorem coordinateInclusion_conjTranspose_mul
    {siteIndex columnIndex : Type*} [Fintype siteIndex] [DecidableEq siteIndex]
    (active : Finset siteIndex) (matrixValue : Matrix siteIndex columnIndex ℂ) :
    (coordinateInclusion active)ᴴ * matrixValue =
      matrixValue.submatrix Subtype.val id := by
  classical
  ext activeRow column
  simp [coordinateInclusion, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix, apply_ite, ite_mul]

private theorem mul_coordinateInclusion
    {rowIndex siteIndex : Type*} [Fintype siteIndex] [DecidableEq siteIndex]
    (active : Finset siteIndex) (matrixValue : Matrix rowIndex siteIndex ℂ) :
    matrixValue * coordinateInclusion active =
      matrixValue.submatrix id Subtype.val := by
  classical
  ext row activeColumn
  simp [coordinateInclusion, Matrix.mul_apply, Matrix.submatrix, mul_ite]

private theorem coordinateInclusion_conjTranspose_mul_self
    {siteIndex : Type*} [Fintype siteIndex] [DecidableEq siteIndex]
    (active : Finset siteIndex) :
    (coordinateInclusion active)ᴴ * coordinateInclusion active =
      (1 : Matrix active active ℂ) := by
  classical
  rw [coordinateInclusion_conjTranspose_mul]
  ext activeRow activeColumn
  change (if activeRow.val = activeColumn.val then (1 : ℂ) else 0) =
    (1 : Matrix active active ℂ) activeRow activeColumn
  by_cases hsame : activeRow = activeColumn
  · subst activeColumn
    simp
  · have hvalues : activeRow.val ≠ activeColumn.val := by
      intro hequal
      exact hsame (Subtype.ext hequal)
    simp [Matrix.one_apply, hsame, hvalues]

private theorem coordinateInclusion_mul_conjTranspose
    {siteIndex : Type*} [Fintype siteIndex] [DecidableEq siteIndex]
    (active : Finset siteIndex) :
    coordinateInclusion active * (coordinateInclusion active)ᴴ =
      diagonal (fun row => if row ∈ active then (1 : ℂ) else 0) := by
  classical
  ext row column
  by_cases hrow : row ∈ active
  · rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨row, hrow⟩ : active)]
    · simp [coordinateInclusion, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, hrow, eq_comm]
    · intro activeIndex _hindex hindex
      have hdistinct : row ≠ activeIndex.val := by
        intro hequal
        apply hindex
        exact Subtype.ext hequal.symm
      simp [coordinateInclusion, hdistinct]
    · simp
  · have hzero (activeIndex : active) : row ≠ activeIndex.val := by
      intro hequal
      apply hrow
      rw [hequal]
      exact activeIndex.property
    simp [Matrix.mul_apply, coordinateInclusion, hzero,
      Matrix.diagonal_apply, hrow]

private theorem recovery_restriction_posSemidef
    {siteIndex : Type*} [Fintype siteIndex] [DecidableEq siteIndex]
    (active : Finset siteIndex) (recovery : Matrix siteIndex siteIndex ℂ)
    (hblock :
      recovery.submatrix Subtype.val Subtype.val = (1 : Matrix active active ℂ)) :
    ((recovery.submatrix id (Subtype.val : active → siteIndex))ᴴ *
        recovery.submatrix id (Subtype.val : active → siteIndex) - 1).PosSemidef := by
  classical
  let restricted : Matrix siteIndex active ℂ :=
    recovery.submatrix id Subtype.val
  let inclusion : Matrix siteIndex active ℂ := coordinateInclusion active
  have hleft : inclusionᴴ * restricted = (1 : Matrix active active ℂ) := by
    dsimp only [inclusion, restricted]
    rw [coordinateInclusion_conjTranspose_mul]
    exact hblock
  have hright : restrictedᴴ * inclusion = (1 : Matrix active active ℂ) := by
    have hadjoint :=
      congrArg (fun matrixValue : Matrix active active ℂ => matrixValueᴴ) hleft
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one] using hadjoint
  have hinclusion : inclusionᴴ * inclusion = (1 : Matrix active active ℂ) :=
    coordinateInclusion_conjTranspose_mul_self active
  have hgram :
      (restricted - inclusion)ᴴ * (restricted - inclusion) =
        restrictedᴴ * restricted - 1 := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
      hleft, hright, hinclusion, sub_self, sub_zero]
  change (restrictedᴴ * restricted - 1).PosSemidef
  rw [← hgram]
  exact posSemidef_conjTranspose_mul_self _

private theorem recovery_compressed_inverse
    {dimension sideLength : ℕ} [NeZero sideLength]
    (potential : (Fin dimension → ZMod sideLength) → ℝ)
    (active : Finset (Fin dimension → ZMod sideLength))
    (recovery :
      Matrix (Fin dimension → ZMod sideLength) (Fin dimension → ZMod sideLength) ℂ)
    (hmask : recovery * siteMask active = recovery) :
    recovery.submatrix id (Subtype.val : active → (Fin dimension → ZMod sideLength)) *
        activeInverse potential active 1 *
        (recovery.submatrix id
          (Subtype.val : active → (Fin dimension → ZMod sideLength)))ᴴ =
      recovery * (torusMatrix potential)⁻¹ * recoveryᴴ := by
  classical
  let restricted : Matrix (Fin dimension → ZMod sideLength) active ℂ :=
    recovery.submatrix id Subtype.val
  let inclusion : Matrix (Fin dimension → ZMod sideLength) active ℂ :=
    coordinateInclusion active
  have hrestricted : restricted = recovery * inclusion :=
    (mul_coordinateInclusion active recovery).symm
  have hprojection : inclusion * inclusionᴴ = siteMask active :=
    coordinateInclusion_mul_conjTranspose active
  have hcolumns : recovery * inclusion * inclusionᴴ = recovery := by
    rw [Matrix.mul_assoc, hprojection, hmask]
  have hactive :
      activeInverse potential active 1 =
        inclusionᴴ * (torusMatrix potential)⁻¹ * inclusion := by
    dsimp only [inclusion]
    rw [coordinateInclusion_conjTranspose_mul, mul_coordinateInclusion]
    ext activeRow activeColumn
    simp [activeInverse, Matrix.submatrix]
  change restricted * activeInverse potential active 1 * restrictedᴴ =
    recovery * (torusMatrix potential)⁻¹ * recoveryᴴ
  rw [hrestricted, hactive]
  calc
    _ = (recovery * inclusion * inclusionᴴ) * (torusMatrix potential)⁻¹ *
        (recovery * inclusion * inclusionᴴ)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    _ = recovery * (torusMatrix potential)⁻¹ * recoveryᴴ := by
      rw [hcolumns]

private theorem recovery_unit_error_identity
    {dimension sideLength : ℕ} [NeZero sideLength]
    (potential : (Fin dimension → ZMod sideLength) → ℝ)
    (active kept : Finset (Fin dimension → ZMod sideLength))
    (recovery correction :
      Matrix (Fin dimension → ZMod sideLength) (Fin dimension → ZMod sideLength) ℂ)
    (hinvertible : IsUnit (torusMatrix potential))
    (hhermitian : (torusMatrix potential).IsHermitian)
    (hidentity :
      siteMask (active ∪ kept) = recovery + correction * torusMatrix potential)
    (hmask : recovery * siteMask active = recovery) :
    siteMask (active ∪ kept) * (torusMatrix potential)⁻¹ *
        siteMask (active ∪ kept) -
      recovery.submatrix id (Subtype.val : active → (Fin dimension → ZMod sideLength)) *
        activeInverse potential active 1 *
        (recovery.submatrix id
          (Subtype.val : active → (Fin dimension → ZMod sideLength)))ᴴ =
      recovery * correctionᴴ + correction * recoveryᴴ +
        correction * torusMatrix potential * correctionᴴ := by
  classical
  have hself : (torusMatrix potential)ᴴ = torusMatrix potential := hhermitian
  have hadjoint :
      siteMask (active ∪ kept) =
        recoveryᴴ + torusMatrix potential * correctionᴴ := by
    have hconjugate := congrArg
      (fun matrixValue :
        Matrix (Fin dimension → ZMod sideLength) (Fin dimension → ZMod sideLength) ℂ =>
          matrixValueᴴ) hidentity
    simpa only [siteMask_conjTranspose, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, hself] using hconjugate
  have hdet := (Matrix.isUnit_iff_isUnit_det (torusMatrix potential)).mp hinvertible
  have hleft : torusMatrix potential * (torusMatrix potential)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (torusMatrix potential) hdet
  have hright : (torusMatrix potential)⁻¹ * torusMatrix potential = 1 :=
    Matrix.nonsing_inv_mul (torusMatrix potential) hdet
  have hcancel :
      correction * torusMatrix potential * (torusMatrix potential)⁻¹ = correction := by
    rw [Matrix.mul_assoc, hleft, Matrix.mul_one]
  have hmixed :
      recovery * (torusMatrix potential)⁻¹ *
          (torusMatrix potential * correctionᴴ) =
        recovery * correctionᴴ := by
    rw [← Matrix.mul_assoc,
      Matrix.mul_assoc recovery (torusMatrix potential)⁻¹ (torusMatrix potential),
      hright, Matrix.mul_one]
  rw [recovery_compressed_inverse potential active recovery hmask]
  calc
    _ = (recovery + correction * torusMatrix potential) *
          (torusMatrix potential)⁻¹ *
          (recoveryᴴ + torusMatrix potential * correctionᴴ) -
        recovery * (torusMatrix potential)⁻¹ * recoveryᴴ := by
      rw [← hidentity, ← hadjoint]
    _ = (recovery * (torusMatrix potential)⁻¹ + correction) *
          (recoveryᴴ + torusMatrix potential * correctionᴴ) -
        recovery * (torusMatrix potential)⁻¹ * recoveryᴴ := by
      rw [Matrix.add_mul, hcancel]
    _ = recovery * correctionᴴ + correction * recoveryᴴ +
        correction * torusMatrix potential * correctionᴴ := by
      simp only [Matrix.add_mul, Matrix.mul_add, hmixed]
      simp only [← Matrix.mul_assoc]
      abel

private theorem coordinateInclusion_norm_le
    {siteIndex : Type*} [Fintype siteIndex] [DecidableEq siteIndex]
    (active : Finset siteIndex) :
    ‖coordinateInclusion active‖ ≤ 1 := by
  classical
  have hidentityNorm : ‖(1 : Matrix active active ℂ)‖ ≤ 1 := by
    have hdiagonal : (1 : Matrix active active ℂ) =
        diagonal (fun _ : active => (1 : ℂ)) := by
      ext row column
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [hdiagonal, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2
      (fun _ => by simp)
  have hgram :=
    Matrix.l2_opNorm_conjTranspose_mul_self (coordinateInclusion active)
  rw [coordinateInclusion_conjTranspose_mul_self] at hgram
  nlinarith [norm_nonneg (coordinateInclusion active)]

private theorem recovery_restriction_norm_le
    {siteIndex : Type*} [Fintype siteIndex] [DecidableEq siteIndex]
    (active : Finset siteIndex) (recovery : Matrix siteIndex siteIndex ℂ) :
    ‖recovery.submatrix id (Subtype.val : active → siteIndex)‖ ≤ ‖recovery‖ := by
  classical
  rw [← mul_coordinateInclusion active recovery]
  calc
    ‖recovery * coordinateInclusion active‖ ≤
        ‖recovery‖ * ‖coordinateInclusion active‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ ‖recovery‖ * 1 :=
      mul_le_mul_of_nonneg_left (coordinateInclusion_norm_le active) (norm_nonneg _)
    _ = ‖recovery‖ := mul_one _

private theorem hsSq_le_opNorm_sq_mul_card
    {siteIndex : Type*} [Fintype siteIndex] [DecidableEq siteIndex]
    (matrixValue : Matrix siteIndex siteIndex ℂ) :
    hsSq matrixValue ≤ ‖matrixValue‖ ^ 2 * (Fintype.card siteIndex : ℝ) := by
  classical
  have hcolumn (column : siteIndex) :
      (∑ row, ‖matrixValue row column‖ ^ 2) ≤ ‖matrixValue‖ ^ 2 := by
    let basisVector : EuclideanSpace ℂ siteIndex :=
      WithLp.toLp 2 (Pi.single column (1 : ℂ))
    have hunit : ‖basisVector‖ = 1 := by
      simp [basisVector, EuclideanSpace.norm_eq, Pi.single, Function.update]
    have hmul :
        matrixValue *ᵥ basisVector = fun row => matrixValue row column := by
      ext row
      simp [basisVector, Matrix.mulVec, dotProduct, Pi.single, Function.update,
        mul_ite]
    have hbound := Matrix.l2_opNorm_mulVec matrixValue basisVector
    rw [hunit, mul_one, hmul] at hbound
    change ‖(WithLp.toLp 2 (fun row => matrixValue row column) :
      EuclideanSpace ℂ siteIndex)‖ ≤ ‖matrixValue‖ at hbound
    have hsquared :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hbound
    simpa [EuclideanSpace.norm_sq_eq] using hsquared
  unfold hsSq
  rw [Finset.sum_comm]
  calc
    (∑ column, ∑ row, ‖matrixValue row column‖ ^ 2) ≤
        ∑ _column : siteIndex, ‖matrixValue‖ ^ 2 :=
      Finset.sum_le_sum (fun column _hcolumn => hcolumn column)
    _ = ‖matrixValue‖ ^ 2 * (Fintype.card siteIndex : ℝ) := by
      simp [mul_comm]

private theorem permutation_entry
    {siteIndex : Type*} [Fintype siteIndex] [DecidableEq siteIndex]
    (permutation : Equiv.Perm siteIndex) (row column : siteIndex) :
    permutation.permMatrix ℂ row column =
      if column = permutation row then 1 else 0 := by
  classical
  have hsingle := congrFun
    (Matrix.permMatrix_mulVec permutation (v := Pi.single column (1 : ℂ))) row
  simpa [Matrix.mulVec, dotProduct, Pi.single, Function.update, mul_ite,
    Function.comp_def, eq_comm] using hsingle

private def siteTranslation {dimension sideLength : ℕ}
    (displacement : Fin dimension → ZMod sideLength) :
    Equiv.Perm (Fin dimension → ZMod sideLength) where
  toFun := fun site => site + displacement
  invFun := fun site => site - displacement
  left_inv site := by simp
  right_inv site := by simp

private theorem torusMatrix_norm_le
    {dimension sideLength : ℕ} [NeZero sideLength]
    (potentialBound : ℝ) (hPotentialBound : 1 ≤ potentialBound)
    (potential : (Fin dimension → ZMod sideLength) → ℝ)
    (hpotential : ∀ site, |potential site| ≤ potentialBound) :
    ‖torusMatrix potential‖ ≤ 2 * (dimension : ℝ) + potentialBound := by
  classical
  let forward : Fin dimension →
      Matrix (Fin dimension → ZMod sideLength) (Fin dimension → ZMod sideLength) ℂ :=
    fun direction =>
      (siteTranslation (Pi.single direction (1 : ZMod sideLength))).permMatrix ℂ
  let backward : Fin dimension →
      Matrix (Fin dimension → ZMod sideLength) (Fin dimension → ZMod sideLength) ℂ :=
    fun direction =>
      (siteTranslation (-Pi.single direction (1 : ZMod sideLength))).permMatrix ℂ
  have hdecomposition :
      torusMatrix potential =
        -(∑ direction, (forward direction + backward direction)) +
          diagonal (fun site => (potential site : ℂ)) := by
    ext row column
    simp [torusMatrix, forward, backward, permutation_entry, siteTranslation,
      Matrix.diagonal_apply, Matrix.sum_apply, sub_eq_add_neg, eq_comm]
  have hforward (direction : Fin dimension) : ‖forward direction‖ ≤ 1 :=
    Matrix.permMatrix_l2_opNorm_le _
  have hbackward (direction : Fin dimension) : ‖backward direction‖ ≤ 1 :=
    Matrix.permMatrix_l2_opNorm_le _
  have hfree :
      ‖∑ direction, (forward direction + backward direction)‖ ≤
        2 * (dimension : ℝ) := by
    calc
      _ ≤ ∑ direction, ‖forward direction + backward direction‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _direction : Fin dimension, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro direction _hdirection
        have htriangle := norm_add_le (forward direction) (backward direction)
        linarith [hforward direction, hbackward direction]
      _ = 2 * (dimension : ℝ) := by
        simp [mul_comm]
  have hdiagonal :
      ‖diagonal (fun site => (potential site : ℂ))‖ ≤ potentialBound := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (le_trans zero_le_one hPotentialBound)).2
    intro site
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hpotential site
  rw [hdecomposition]
  calc
    _ ≤ ‖-(∑ direction, (forward direction + backward direction))‖ +
        ‖diagonal (fun site => (potential site : ℂ))‖ :=
      norm_add_le _ _
    _ ≤ 2 * (dimension : ℝ) + potentialBound := by
      rw [norm_neg]
      exact add_le_add hfree hdiagonal

/-- On tori of side at least 3: if the potential, `‖Lam‖` and `‖J‖` are bounded, so is the norm of `Lam` on
the active columns, and the squared Hilbert--Schmidt norm of `Lam Jᴴ + J Lamᴴ + J (H - E) Jᴴ` is at most a
constant times the volume. -/
private theorem recovery_polynomial_estimate
    (dimension : ℕ) (potentialBound recoveryBound : ℝ)
    (hPotentialBound : 1 ≤ potentialBound) (hRecoveryBound : 0 < recoveryBound) :
    ∃ constant : ℝ, 1 ≤ constant ∧
      ∀ (sideLength : ℕ) [NeZero sideLength], 3 ≤ sideLength →
      ∀ (potential : (Fin dimension → ZMod sideLength) → ℝ),
      (∀ site, |potential site| ≤ potentialBound) →
      ∀ (active : Finset (Fin dimension → ZMod sideLength))
        (recovery correction :
          Matrix (Fin dimension → ZMod sideLength) (Fin dimension → ZMod sideLength) ℂ),
      ‖recovery‖ ≤ recoveryBound →
      ‖correction‖ ≤ recoveryBound →
      ‖recovery.submatrix id
        (Subtype.val : active → (Fin dimension → ZMod sideLength))‖ ≤ constant ∧
        hsSq (recovery * correctionᴴ + correction * recoveryᴴ +
          correction * torusMatrix potential * correctionᴴ) ≤
            constant * (sideLength : ℝ) ^ dimension := by
  classical
  let operatorBound : ℝ := 2 * (dimension : ℝ) + potentialBound
  let polynomialBound : ℝ :=
    2 * recoveryBound ^ 2 + recoveryBound ^ 2 * operatorBound
  let constant : ℝ := 1 + recoveryBound + polynomialBound ^ 2
  have hpotentialNonneg : 0 ≤ potentialBound :=
    le_trans zero_le_one hPotentialBound
  have hoperatorNonneg : 0 ≤ operatorBound := by
    dsimp [operatorBound]
    positivity
  have hpolynomialNonneg : 0 ≤ polynomialBound := by
    dsimp [polynomialBound]
    positivity
  have hconstant : 1 ≤ constant := by
    dsimp [constant]
    nlinarith [sq_nonneg polynomialBound]
  have hconstantRecovery : recoveryBound ≤ constant := by
    dsimp [constant]
    nlinarith [sq_nonneg polynomialBound]
  have hconstantPolynomial : polynomialBound ^ 2 ≤ constant := by
    dsimp [constant]
    linarith
  refine ⟨constant, hconstant, ?_⟩
  intro sideLength sideLengthNeZero _hside potential hpotential
    active recovery correction hnorm hcorrectionNorm
  refine ⟨(recovery_restriction_norm_le active recovery).trans
    (hnorm.trans hconstantRecovery), ?_⟩
  have htorusNorm : ‖torusMatrix potential‖ ≤ operatorBound :=
    torusMatrix_norm_le potentialBound hPotentialBound potential hpotential
  have hRecoveryAdjoint : ‖recoveryᴴ‖ ≤ recoveryBound := by
    change ‖star recovery‖ ≤ recoveryBound
    simpa only [norm_star] using hnorm
  have hCorrectionAdjoint : ‖correctionᴴ‖ ≤ recoveryBound := by
    change ‖star correction‖ ≤ recoveryBound
    simpa only [norm_star] using hcorrectionNorm
  have hfirst : ‖recovery * correctionᴴ‖ ≤ recoveryBound ^ 2 := by
    calc
      _ ≤ ‖recovery‖ * ‖correctionᴴ‖ := norm_mul_le _ _
      _ ≤ recoveryBound * recoveryBound :=
        mul_le_mul hnorm hCorrectionAdjoint (norm_nonneg _) hRecoveryBound.le
      _ = recoveryBound ^ 2 := by ring
  have hsecond : ‖correction * recoveryᴴ‖ ≤ recoveryBound ^ 2 := by
    calc
      _ ≤ ‖correction‖ * ‖recoveryᴴ‖ := norm_mul_le _ _
      _ ≤ recoveryBound * recoveryBound :=
        mul_le_mul hcorrectionNorm hRecoveryAdjoint (norm_nonneg _) hRecoveryBound.le
      _ = recoveryBound ^ 2 := by ring
  have hcorrectionOperator :
      ‖correction * torusMatrix potential‖ ≤ recoveryBound * operatorBound := by
    exact (norm_mul_le _ _).trans
      (mul_le_mul hcorrectionNorm htorusNorm (norm_nonneg _) hRecoveryBound.le)
  have hthird :
      ‖correction * torusMatrix potential * correctionᴴ‖ ≤
        recoveryBound ^ 2 * operatorBound := by
    calc
      _ ≤ ‖correction * torusMatrix potential‖ * ‖correctionᴴ‖ :=
        norm_mul_le _ _
      _ ≤ (recoveryBound * operatorBound) * recoveryBound :=
        mul_le_mul hcorrectionOperator hCorrectionAdjoint (norm_nonneg _)
          (mul_nonneg hRecoveryBound.le hoperatorNonneg)
      _ = recoveryBound ^ 2 * operatorBound := by ring
  let errorMatrix :
      Matrix (Fin dimension → ZMod sideLength) (Fin dimension → ZMod sideLength) ℂ :=
    recovery * correctionᴴ + correction * recoveryᴴ +
      correction * torusMatrix potential * correctionᴴ
  have hnormError : ‖errorMatrix‖ ≤ polynomialBound := by
    have hpair := norm_add_le (recovery * correctionᴴ) (correction * recoveryᴴ)
    have htriple := norm_add_le
      (recovery * correctionᴴ + correction * recoveryᴴ)
      (correction * torusMatrix potential * correctionᴴ)
    dsimp only [errorMatrix, polynomialBound]
    linarith
  have hnormSquare : ‖errorMatrix‖ ^ 2 ≤ polynomialBound ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hpolynomialNonneg).2 hnormError
  have hcard :
      (Fintype.card (Fin dimension → ZMod sideLength) : ℝ) =
        (sideLength : ℝ) ^ dimension := by
    simp [Fintype.card_fun]
  have hfiniteBound := hsSq_le_opNorm_sq_mul_card errorMatrix
  rw [hcard] at hfiniteBound
  change hsSq errorMatrix ≤ constant * (sideLength : ℝ) ^ dimension
  calc
    hsSq errorMatrix ≤ ‖errorMatrix‖ ^ 2 * (sideLength : ℝ) ^ dimension :=
      hfiniteBound
    _ ≤ polynomialBound ^ 2 * (sideLength : ℝ) ^ dimension :=
      mul_le_mul_of_nonneg_right hnormSquare (by positivity)
    _ ≤ constant * (sideLength : ℝ) ^ dimension :=
      mul_le_mul_of_nonneg_right hconstantPolynomial (by positivity)

/-- The approximation of `recovery_matrix_estimate` at the scale `s = 1`. -/
private theorem recovery_unit_scale_estimate
    (dimension : ℕ) (potentialBound recoveryBound : ℝ)
    (hPotentialBound : 1 ≤ potentialBound) (hRecoveryBound : 0 < recoveryBound) :
    ∃ constant : ℝ, 1 ≤ constant ∧
      ∀ (sideLength : ℕ) [NeZero sideLength], 3 ≤ sideLength →
      ∀ (potential : (Fin dimension → ZMod sideLength) → ℝ),
      (∀ site, |potential site| ≤ potentialBound) →
      IsUnit (torusMatrix potential) →
      (torusMatrix potential).IsHermitian →
      ∀ (active kept : Finset (Fin dimension → ZMod sideLength))
        (recovery correction :
          Matrix (Fin dimension → ZMod sideLength) (Fin dimension → ZMod sideLength) ℂ),
      siteMask (active ∪ kept) = recovery + correction * torusMatrix potential →
      recovery * siteMask active = recovery →
      recovery.submatrix Subtype.val Subtype.val = (1 : Matrix active active ℂ) →
      ‖recovery‖ ≤ recoveryBound →
      ‖correction‖ ≤ recoveryBound →
      let restricted : Matrix (Fin dimension → ZMod sideLength) active ℂ :=
        recovery.submatrix id Subtype.val
      (restrictedᴴ * restricted - 1).PosSemidef ∧
        ‖restricted‖ ≤ constant ∧
        hsSq (siteMask (active ∪ kept) * (torusMatrix potential)⁻¹ *
              siteMask (active ∪ kept) -
            restricted * activeInverse potential active 1 * restrictedᴴ) ≤
          constant * (sideLength : ℝ) ^ dimension := by
  classical
  obtain ⟨constant, hconstant, hbound⟩ :=
    recovery_polynomial_estimate dimension potentialBound recoveryBound
      hPotentialBound hRecoveryBound
  refine ⟨constant, hconstant, ?_⟩
  intro sideLength sideLengthNeZero hside potential hpotential hinvertible hhermitian
    active kept recovery correction hidentity hmask hblock hnorm hcorrectionNorm
  obtain ⟨hnormBound, herror⟩ :=
    hbound sideLength hside potential hpotential active recovery correction
      hnorm hcorrectionNorm
  refine ⟨recovery_restriction_posSemidef active recovery hblock, hnormBound, ?_⟩
  rw [recovery_unit_error_identity potential active kept recovery correction
    hinvertible hhermitian hidentity hmask]
  exact herror

/-- The approximation at every scale `s`, for any pair `Lam`, `J` of bounded matrices with
`Π = Lam + J (H - E)`, such that `Lam` has active columns only and is the identity on the active
sites. -/
private theorem recovery_matrix_estimate (d : ℕ) (M recoveryBound : ℝ)
    (hM : 1 ≤ M) (hRecoveryBound : 0 < recoveryBound) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ∀ (potential : (Fin d → ZMod L) → ℝ),
      (∀ site, |potential site| ≤ M) →
      IsUnit (torusMatrix potential) →
      ∀ (active kept : Finset (Fin d → ZMod L))
        (recovery correction : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ),
      siteMask (active ∪ kept) = recovery + correction * torusMatrix potential →
      recovery * siteMask active = recovery →
      recovery.submatrix Subtype.val Subtype.val = (1 : Matrix active active ℂ) →
      ‖recovery‖ ≤ recoveryBound →
      ‖correction‖ ≤ recoveryBound →
      let restricted : Matrix (Fin d → ZMod L) active ℂ :=
        recovery.submatrix id Subtype.val
      (restrictedᴴ * restricted - 1).PosSemidef ∧
        ‖restricted‖ ≤ C ∧
        ∀ scale : ℝ, 0 < scale →
          hsSq (siteMask (active ∪ kept) *
              ((scale : ℂ) • (torusMatrix potential)⁻¹) *
              siteMask (active ∪ kept) -
            restricted * activeInverse potential active scale * restrictedᴴ) ≤
            C * scale ^ 2 * (L : ℝ) ^ d := by
  classical
  obtain ⟨approxBound, hApproxBound, hApprox⟩ :=
    recovery_unit_scale_estimate d M recoveryBound hM hRecoveryBound
  refine ⟨approxBound, hApproxBound, ?_⟩
  intro sideLength sideLengthNeZero hside potential hpotential hinvertible
    active kept recovery correction hidentity hmask hblock hnorm hcorrectionNorm
  obtain ⟨hpositive, hnormBound, herror⟩ :=
    hApprox sideLength hside potential hpotential hinvertible
      (torusMatrix_isHermitian potential) active kept recovery correction
      hidentity hmask hblock hnorm hcorrectionNorm
  refine ⟨hpositive, hnormBound, ?_⟩
  intro scale _hscale
  rw [recovery_error_real_smul, hsSq_real_smul]
  calc
    _ ≤ scale ^ 2 * (approxBound * (sideLength : ℝ) ^ d) :=
      mul_le_mul_of_nonneg_left herror (sq_nonneg scale)
    _ = approxBound * scale ^ 2 * (sideLength : ℝ) ^ d := by
      exact
        (mul_left_comm (scale ^ 2) approxBound ((sideLength : ℝ) ^ d)).trans
          (mul_assoc approxBound (scale ^ 2) ((sideLength : ℝ) ^ d)).symm

/-- The approximation in the proof of Lemma 5.2: the compression of `s (H - E)⁻¹` to the active and
the recovered sites is `Lam B_A Lamᴴ`, up to an error with squared Hilbert--Schmidt norm at most
`C s² L^d`. -/
theorem recovery_approx (d : ℕ) (j₀ : Fin d) (M : ℝ) (hM : 1 ≤ M) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (v : (Fin d → ZMod L) → ℝ), (∀ x, |v x| ≤ M) →
      IsUnit (torusMatrix v) → ∀ (A K : Finset (Fin d → ZMod L)) (rank : (Fin d → ZMod L) → ℕ),
      Recoverable j₀ n A K rank → ∃ Lam : Matrix (Fin d → ZMod L) A ℂ,
        (Lamᴴ * Lam - 1).PosSemidef ∧ ‖Lam‖ ≤ C ∧ (∀ i k, Lam i k ≠ 0 → within (2 * n + 2) i k) ∧
        ∀ s : ℝ, 0 < s → hsSq (siteMask (A ∪ K) * ((s : ℂ) • (torusMatrix v)⁻¹) * siteMask (A ∪ K) -
          Lam * activeInverse v A s * Lamᴴ) ≤ C * s ^ 2 * (L : ℝ) ^ d := by
  classical
  obtain ⟨recoveryBound, hRecoveryBound, hRecovery⟩ :=
    local_recovery d j₀ M hM n
  obtain ⟨approxBound, hApproxBound, hApprox⟩ :=
    recovery_matrix_estimate d M recoveryBound hM hRecoveryBound
  refine ⟨approxBound, hApproxBound, ?_⟩
  intro sideLength sideLengthNeZero hside potential hpotential hinvertible
    active kept rank hrecoverable
  obtain ⟨recovery, correction, hidentity, hcolumns, _houtside,
      hrows, hrange, _hcorrectionRange, hnorm, hcorrectionNorm⟩ :=
    hRecovery sideLength hside potential hpotential active kept rank
      hrecoverable.disjoint hrecoverable.bounded hrecoverable.closed
  have hmask : recovery * siteMask active = recovery :=
    recovery_mul_siteMask active recovery hcolumns
  have hdecomposition :
      siteMask (active ∪ kept) =
        recovery + correction * torusMatrix potential := by
    change siteMask (active ∪ kept) =
      recovery * siteMask active + correction * torusMatrix potential at hidentity
    simpa only [hmask] using hidentity
  have hblock :
      recovery.submatrix Subtype.val Subtype.val = (1 : Matrix active active ℂ) :=
    recovery_active_block active recovery hrows
  obtain ⟨hpositive, hnormBound, herror⟩ :=
    hApprox sideLength hside potential hpotential hinvertible active kept
      recovery correction hdecomposition hmask hblock hnorm hcorrectionNorm
  refine ⟨recovery.submatrix id Subtype.val, hpositive, hnormBound, ?_, herror⟩
  intro site activeSite hnonzero
  exact hrange site activeSite.val hnonzero

end AndersonDiffusion.Fixed
