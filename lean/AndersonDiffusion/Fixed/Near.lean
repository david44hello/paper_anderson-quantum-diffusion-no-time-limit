-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Fixed.Tails

/-!
# The near tail of the true resolvent on the torus

For one potential, `fixed_near` bounds the mass of the squared resolvent at small distances. The
torus is covered by overlapping cubes, the matrix `Y` after the recovery is split at `|Y| = h`, and
the large part is bounded by the active matrix in enlarged cubes. This is the near tail in the proof
of Proposition 5.4.
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 4000000

variable {d L : ℕ}

private theorem near_norm_add_sq_le (firstEntry secondEntry : ℂ) :
    ‖firstEntry + secondEntry‖ ^ 2 ≤
      2 * ‖firstEntry‖ ^ 2 + 2 * ‖secondEntry‖ ^ 2 := by
  have hTriangle := norm_add_le firstEntry secondEntry
  have hNonnegative :
      0 ≤ ‖firstEntry‖ + ‖secondEntry‖ + ‖firstEntry + secondEntry‖ := by
    positivity
  have hProduct := mul_nonneg (sub_nonneg.mpr hTriangle) hNonnegative
  nlinarith [sq_nonneg (‖firstEntry‖ - ‖secondEntry‖)]

private theorem near_hsSq_add_le
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (firstMatrix secondMatrix : Matrix rowIndex columnIndex ℂ) :
    hsSq (firstMatrix + secondMatrix) ≤
      2 * hsSq firstMatrix + 2 * hsSq secondMatrix := by
  classical
  unfold hsSq
  calc
    (∑ row, ∑ column, ‖(firstMatrix + secondMatrix) row column‖ ^ 2) ≤
        ∑ row, ∑ column,
          (2 * ‖firstMatrix row column‖ ^ 2 +
            2 * ‖secondMatrix row column‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro row hRow
      apply Finset.sum_le_sum
      intro column hColumn
      exact near_norm_add_sq_le (firstMatrix row column) (secondMatrix row column)
    _ = 2 * (∑ row, ∑ column, ‖firstMatrix row column‖ ^ 2) +
        2 * (∑ row, ∑ column, ‖secondMatrix row column‖ ^ 2) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem near_hsSq_le_two
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (targetMatrix referenceMatrix : Matrix rowIndex columnIndex ℂ) :
    hsSq targetMatrix ≤
      2 * hsSq (referenceMatrix - targetMatrix) +
        2 * hsSq referenceMatrix := by
  have hDecomposition :
      targetMatrix = -(referenceMatrix - targetMatrix) + referenceMatrix := by
    abel
  calc
    hsSq targetMatrix =
        hsSq (-(referenceMatrix - targetMatrix) + referenceMatrix) :=
      congrArg hsSq hDecomposition
    _ ≤ 2 * hsSq (-(referenceMatrix - targetMatrix)) +
        2 * hsSq referenceMatrix :=
      near_hsSq_add_le _ _
    _ = _ := by
      have hNeg :
          hsSq (-(referenceMatrix - targetMatrix)) =
            hsSq (referenceMatrix - targetMatrix) := by
        unfold hsSq
        apply Finset.sum_congr rfl
        intro row hRow
        apply Finset.sum_congr rfl
        intro column hColumn
        change ‖-((referenceMatrix - targetMatrix) row column)‖ ^ 2 =
          ‖(referenceMatrix - targetMatrix) row column‖ ^ 2
        rw [norm_neg]
      rw [hNeg]

private theorem near_selected_real_smul
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (entrySelector : rowIndex → columnIndex → Prop)
    (coefficient : ℝ) (baseMatrix : Matrix rowIndex columnIndex ℂ) :
    (∑ row, ∑ column,
      if entrySelector row column then
        ‖((coefficient : ℂ) • baseMatrix) row column‖ ^ 2 else 0) =
      coefficient ^ 2 *
        ∑ row, ∑ column,
          if entrySelector row column then ‖baseMatrix row column‖ ^ 2 else 0 := by
  classical
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Finset.mul_sum, mul_ite, mul_zero]

private theorem near_hsSq_real_smul
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (coefficient : ℝ) (baseMatrix : Matrix rowIndex columnIndex ℂ) :
    hsSq ((coefficient : ℂ) • baseMatrix) =
      coefficient ^ 2 * hsSq baseMatrix := by
  simpa only [if_true, hsSq] using
    near_selected_real_smul (fun _ _ => True) coefficient baseMatrix

private theorem near_hsSq_eq_zero
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (baseMatrix : Matrix rowIndex columnIndex ℂ)
    (hZero : hsSq baseMatrix = 0) :
    baseMatrix = 0 := by
  classical
  ext row column
  have hEntry : ‖baseMatrix row column‖ ^ 2 ≤ hsSq baseMatrix := by
    unfold hsSq
    calc
      ‖baseMatrix row column‖ ^ 2 ≤
          ∑ otherColumn, ‖baseMatrix row otherColumn‖ ^ 2 :=
        Finset.single_le_sum
          (fun otherColumn hColumn => sq_nonneg ‖baseMatrix row otherColumn‖)
          (Finset.mem_univ column)
      _ ≤ ∑ otherRow, ∑ otherColumn, ‖baseMatrix otherRow otherColumn‖ ^ 2 :=
        Finset.single_le_sum
          (fun otherRow hRow =>
            Finset.sum_nonneg
              (fun otherColumn hColumn =>
                sq_nonneg ‖baseMatrix otherRow otherColumn‖))
          (Finset.mem_univ row)
  rw [hZero] at hEntry
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (baseMatrix row column)]

/-- Two triangle inequalities for the sum of the squared entries over a set of pairs. -/
private theorem near_entry_mass_three_le
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (entrySelector : rowIndex → columnIndex → Prop)
    (targetMatrix firstMatrix secondMatrix : Matrix rowIndex columnIndex ℂ) :
    (∑ row, ∑ column,
      if entrySelector row column then ‖targetMatrix row column‖ ^ 2 else 0) ≤
      2 * hsSq (targetMatrix - firstMatrix) +
        4 * hsSq (firstMatrix - secondMatrix) +
        4 * ∑ row, ∑ column,
          if entrySelector row column then ‖secondMatrix row column‖ ^ 2 else 0 := by
  classical
  calc
    _ ≤ ∑ row, ∑ column,
        (2 * ‖(targetMatrix - firstMatrix) row column‖ ^ 2 +
          4 * ‖(firstMatrix - secondMatrix) row column‖ ^ 2 +
          4 * (if entrySelector row column then
            ‖secondMatrix row column‖ ^ 2 else 0)) := by
      apply Finset.sum_le_sum
      intro row hRow
      apply Finset.sum_le_sum
      intro column hColumn
      by_cases hSelected : entrySelector row column
      · simp only [if_pos hSelected, Matrix.sub_apply]
        have hFirst :=
          near_norm_add_sq_le
            (targetMatrix row column - firstMatrix row column)
            (firstMatrix row column)
        have hSecond :=
          near_norm_add_sq_le
            (firstMatrix row column - secondMatrix row column)
            (secondMatrix row column)
        rw [sub_add_cancel] at hFirst hSecond
        nlinarith
      · simp only [if_neg hSelected]
        positivity
    _ = _ := by
      simp only [hsSq, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The same two triangle inequalities for `s G`, divided by `s`. -/
private theorem near_rescaled_entry_mass_three_le
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (entrySelector : rowIndex → columnIndex → Prop)
    (targetMatrix firstMatrix secondMatrix : Matrix rowIndex columnIndex ℂ)
    (scale : ℝ) (hScale : 0 < scale) :
    scale *
        (∑ row, ∑ column,
          if entrySelector row column then ‖targetMatrix row column‖ ^ 2 else 0) ≤
      (2 / scale) * hsSq ((scale : ℂ) • targetMatrix - firstMatrix) +
        (4 / scale) * hsSq (firstMatrix - secondMatrix) +
        (4 / scale) *
          ∑ row, ∑ column,
            if entrySelector row column then ‖secondMatrix row column‖ ^ 2 else 0 := by
  classical
  have hComparison :=
    near_entry_mass_three_le entrySelector
      ((scale : ℂ) • targetMatrix) firstMatrix secondMatrix
  rw [near_selected_real_smul] at hComparison
  apply (mul_le_mul_iff_right₀ hScale).mp
  calc
    scale *
        (scale *
          (∑ row, ∑ column,
            if entrySelector row column then ‖targetMatrix row column‖ ^ 2 else 0)) =
      scale ^ 2 *
        (∑ row, ∑ column,
          if entrySelector row column then ‖targetMatrix row column‖ ^ 2 else 0) := by
      ring
    _ ≤ 2 * hsSq ((scale : ℂ) • targetMatrix - firstMatrix) +
        4 * hsSq (firstMatrix - secondMatrix) +
        4 * (∑ row, ∑ column,
          if entrySelector row column then ‖secondMatrix row column‖ ^ 2 else 0) :=
      hComparison
    _ =
        scale *
          ((2 / scale) * hsSq ((scale : ℂ) • targetMatrix - firstMatrix) +
            (4 / scale) * hsSq (firstMatrix - secondMatrix) +
            (4 / scale) *
              (∑ row, ∑ column,
                if entrySelector row column then ‖secondMatrix row column‖ ^ 2 else 0)) := by
      field_simp [hScale.ne'] <;> ring

private theorem near_cayley_hsSq_le
    {indexType : Type*} [Fintype indexType] [DecidableEq indexType]
    (firstMatrix secondMatrix : Matrix indexType indexType ℂ)
    (hFirst : firstMatrix.IsHermitian) (hSecond : secondMatrix.IsHermitian) :
    hsSq (cayley Complex.I firstMatrix - cayley Complex.I secondMatrix) ≤
      hsSq (firstMatrix - secondMatrix) := by
  simpa using
    (AndersonDiffusion.eq_2_11 Complex.I (by simp)
      firstMatrix secondMatrix hFirst hSecond).1

private theorem near_torusMatrix_isHermitian
    (potential : (Fin d → ZMod L) → ℝ) :
    (torusMatrix potential).IsHermitian := by
  classical
  change (torusMatrix potential)ᴴ = torusMatrix potential
  ext firstSite secondSite
  have hForward (coordinate : Fin d) :
      firstSite = secondSite + Pi.single coordinate (1 : ZMod L) ↔
        secondSite = firstSite - Pi.single coordinate (1 : ZMod L) := by
    constructor
    · intro hEquality
      rw [hEquality]
      abel
    · intro hEquality
      rw [hEquality]
      abel
  have hBackward (coordinate : Fin d) :
      firstSite = secondSite - Pi.single coordinate (1 : ZMod L) ↔
        secondSite = firstSite + Pi.single coordinate (1 : ZMod L) := by
    constructor
    · intro hEquality
      rw [hEquality]
      abel
    · intro hEquality
      rw [hEquality]
      abel
  have hAdjacency :
      (∑ coordinate : Fin d,
        ((if firstSite = secondSite + Pi.single coordinate (1 : ZMod L)
          then (1 : ℂ) else 0) +
         (if firstSite = secondSite - Pi.single coordinate (1 : ZMod L)
          then (1 : ℂ) else 0))) =
      ∑ coordinate : Fin d,
        ((if secondSite = firstSite + Pi.single coordinate (1 : ZMod L)
          then (1 : ℂ) else 0) +
         (if secondSite = firstSite - Pi.single coordinate (1 : ZMod L)
          then (1 : ℂ) else 0)) := by
    apply Finset.sum_congr rfl
    intro coordinate hCoordinate
    simp only [hForward coordinate, hBackward coordinate]
    exact add_comm _ _
  have hSymmetry :
      torusMatrix potential secondSite firstSite =
        torusMatrix potential firstSite secondSite := by
    unfold torusMatrix
    rw [hAdjacency]
    by_cases hEquality : firstSite = secondSite
    · subst secondSite
      rfl
    · simp [hEquality, Ne.symm hEquality]
  change star (torusMatrix potential secondSite firstSite) =
    torusMatrix potential firstSite secondSite
  rw [hSymmetry]
  by_cases hEquality : firstSite = secondSite <;>
    simp [torusMatrix, hEquality]

private theorem near_inverse_isHermitian
    {indexType : Type*} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ)
    (hBase : baseMatrix.IsHermitian) :
    baseMatrix⁻¹.IsHermitian := by
  exact hBase.inv

private theorem near_real_smul_isHermitian
    {indexType : Type*} [Fintype indexType] [DecidableEq indexType]
    (coefficient : ℝ) (baseMatrix : Matrix indexType indexType ℂ)
    (hBase : baseMatrix.IsHermitian) :
    ((coefficient : ℂ) • baseMatrix).IsHermitian := by
  change baseMatrixᴴ = baseMatrix at hBase
  change ((coefficient : ℂ) • baseMatrix)ᴴ =
    (coefficient : ℂ) • baseMatrix
  ext rowIndex columnIndex
  have hEntry :
      star (baseMatrix columnIndex rowIndex) = baseMatrix rowIndex columnIndex :=
    congrFun (congrFun hBase rowIndex) columnIndex
  change star ((coefficient : ℂ) * baseMatrix columnIndex rowIndex) =
    (coefficient : ℂ) * baseMatrix rowIndex columnIndex
  simp [star_mul, hEntry, mul_comm]

private theorem near_sandwich_isHermitian
    {spatialType activeType : Type*}
    [Fintype spatialType] [DecidableEq spatialType]
    [Fintype activeType] [DecidableEq activeType]
    (recovery : Matrix spatialType activeType ℂ)
    (baseMatrix : Matrix activeType activeType ℂ)
    (hBase : baseMatrix.IsHermitian) :
    (recovery * baseMatrix * recoveryᴴ).IsHermitian := by
  change baseMatrixᴴ = baseMatrix at hBase
  change (recovery * baseMatrix * recoveryᴴ)ᴴ =
    recovery * baseMatrix * recoveryᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hBase, Matrix.mul_assoc]

private theorem near_siteMask_isHermitian
    (sites : Finset (Fin d → ZMod L)) :
    (siteMask sites).IsHermitian := by
  classical
  change (siteMask sites)ᴴ = siteMask sites
  ext spatialIndex spatialOther
  by_cases hSame : spatialIndex = spatialOther
  · subst spatialOther
    by_cases hMember : spatialIndex ∈ sites <;>
      simp [siteMask, Matrix.conjTranspose_apply, hMember]
  · simp [siteMask, Matrix.conjTranspose_apply, hSame, Ne.symm hSame]

private theorem near_activeInverse_isHermitian [NeZero L]
    (potential : (Fin d → ZMod L) → ℝ)
    (activeSites : Finset (Fin d → ZMod L)) (scale : ℝ) :
    (activeInverse potential activeSites scale).IsHermitian := by
  classical
  have hFull :=
    near_real_smul_isHermitian scale (torusMatrix potential)⁻¹
      (near_inverse_isHermitian _ (near_torusMatrix_isHermitian potential))
  change (((scale : ℂ) • (torusMatrix potential)⁻¹)ᴴ) =
    (scale : ℂ) • (torusMatrix potential)⁻¹ at hFull
  change (activeInverse potential activeSites scale)ᴴ =
    activeInverse potential activeSites scale
  ext activeIndex activeOther
  exact congrFun (congrFun hFull activeIndex.1) activeOther.1

private theorem near_compression_isHermitian [NeZero L]
    (potential : (Fin d → ZMod L) → ℝ)
    (sites : Finset (Fin d → ZMod L)) (scale : ℝ) :
    (siteMask sites * ((scale : ℂ) • (torusMatrix potential)⁻¹) *
      siteMask sites).IsHermitian := by
  classical
  have hMask : (siteMask sites)ᴴ = siteMask sites :=
    near_siteMask_isHermitian sites
  have hFull :=
    near_real_smul_isHermitian scale (torusMatrix potential)⁻¹
      (near_inverse_isHermitian _ (near_torusMatrix_isHermitian potential))
  simpa only [hMask] using
    (near_sandwich_isHermitian (siteMask sites)
      ((scale : ℂ) • (torusMatrix potential)⁻¹) hFull)

private theorem near_physical_hs_eq_hsSq
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ) :
    IV.Compression.hs baseMatrix = hsSq baseMatrix := by
  unfold IV.Compression.hs hsSq
  exact Finset.sum_comm

private theorem near_hsSq_trace
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ) :
    hsSq baseMatrix = (baseMatrixᴴ * baseMatrix).trace.re := by
  rw [← near_physical_hs_eq_hsSq]
  exact IV.Compression.hs_trace baseMatrix

/-- `Im f_i(K) = f_i(K)* f_i(K)` for Hermitian `K`. -/
private theorem near_cayley_imaginary_identity
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ)
    (hBase : baseMatrix.IsHermitian) :
    (2 * Complex.I)⁻¹ •
        (cayley Complex.I baseMatrix - (cayley Complex.I baseMatrix)ᴴ) =
      (cayley Complex.I baseMatrix)ᴴ * cayley Complex.I baseMatrix := by
  simpa only [cayley, Matrix.conjTranspose_one, one_mul, mul_one] using
    (AndersonDiffusion.prop_5_4_damping baseMatrix
      (1 : Matrix indexType indexType ℂ) hBase).2

private theorem near_cayley_trace_im_eq_hsSq
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ)
    (hBase : baseMatrix.IsHermitian) :
    (cayley Complex.I baseMatrix).trace.im =
      hsSq (cayley Complex.I baseMatrix) := by
  have hCoefficient : (2 * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hWard :=
    congrArg
      (fun matrixValue : Matrix indexType indexType ℂ =>
        (2 * Complex.I) • matrixValue)
      (near_cayley_imaginary_identity baseMatrix hBase)
  rw [smul_smul, mul_inv_cancel₀ hCoefficient, one_smul] at hWard
  have hTrace :=
    congrArg
      (fun matrixValue : Matrix indexType indexType ℂ => matrixValue.trace.im)
      hWard
  have hTraceReduced :
      (cayley Complex.I baseMatrix).trace.im -
          -(cayley Complex.I baseMatrix).trace.im =
        2 * ((cayley Complex.I baseMatrix)ᴴ *
          cayley Complex.I baseMatrix).trace.re := by
    simpa [Matrix.trace_sub, Matrix.trace_conjTranspose, Matrix.trace_smul,
      Complex.mul_im, Complex.mul_re, Complex.star_def] using hTrace
  rw [← near_hsSq_trace] at hTraceReduced
  linarith

private theorem near_cayley_trace_im_nonneg
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ)
    (hBase : baseMatrix.IsHermitian) :
    0 ≤ (cayley Complex.I baseMatrix).trace.im := by
  rw [near_cayley_trace_im_eq_hsSq baseMatrix hBase]
  exact AndersonDiffusion.elementary_hsSq_nonneg _

private theorem near_cayley_real_smul
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (parameter : ℝ) (baseMatrix : Matrix indexType indexType ℂ) :
    cayley Complex.I ((parameter : ℂ) • baseMatrix) =
      (parameter : ℂ) • IV.Compression.F parameter baseMatrix := by
  have hScalar : Complex.I * (parameter : ℂ) = (parameter : ℂ) * Complex.I :=
    mul_comm _ _
  simp only [cayley, IV.Compression.F, smul_smul, smul_mul_assoc, hScalar]

/-- For `s > 0` and an invertible `H - E`: the resolvent `(H - E - is)⁻¹` and `K (1 - isK)⁻¹`, with the
compression `K` of `(H - E)⁻¹` to a set of sites, differ in the squared Hilbert--Schmidt norm by at most `2/s`
times the spectral weight outside the set. -/
private theorem near_physical_compression [NeZero L]
    (potential : (Fin d → ZMod L) → ℝ)
    (hInvertible : IsUnit (torusMatrix potential))
    (parameter : ℝ) (hParameter : 0 < parameter)
    (sites : Finset (Fin d → ZMod L)) :
    parameter *
        hsSq (torusGreen potential parameter -
          IV.Compression.F parameter
            (siteMask sites * (torusMatrix potential)⁻¹ * siteMask sites)) ≤
      2 * lossSum potential parameter sites := by
  classical
  have hPhysical :=
    (IV.Compression.physical (torusMatrix potential)
      (near_torusMatrix_isHermitian potential) hInvertible
      parameter hParameter sites (fun _ => (1 : ℂ))
      (by intro spatialIndex; simp)).1
  simpa only [near_physical_hs_eq_hsSq, torusGreen, lossSum,
    siteMask, IV.Compression.mask] using hPhysical

/-- For `s > 0` and an invertible `H - E`: `s G` and `f_i` of the compression of `s (H - E)⁻¹` differ in the
squared Hilbert--Schmidt norm by at most `2s` times the spectral weight outside the set. -/
private theorem near_scaled_physical_compression [NeZero L]
    (potential : (Fin d → ZMod L) → ℝ)
    (hInvertible : IsUnit (torusMatrix potential))
    (parameter : ℝ) (hParameter : 0 < parameter)
    (sites : Finset (Fin d → ZMod L)) :
    hsSq
        ((parameter : ℂ) • torusGreen potential parameter -
          cayley Complex.I
            (siteMask sites * ((parameter : ℂ) • (torusMatrix potential)⁻¹) *
              siteMask sites)) ≤
      2 * parameter * lossSum potential parameter sites := by
  have hCompression :
      siteMask sites * ((parameter : ℂ) • (torusMatrix potential)⁻¹) *
          siteMask sites =
        (parameter : ℂ) •
          (siteMask sites * (torusMatrix potential)⁻¹ * siteMask sites) := by
    simp only [mul_smul_comm, smul_mul_assoc]
  rw [hCompression, near_cayley_real_smul, ← smul_sub, near_hsSq_real_smul]
  have hPhysical :=
    mul_le_mul_of_nonneg_left
      (near_physical_compression potential hInvertible parameter hParameter sites)
      hParameter.le
  nlinarith only [hPhysical]

/-- `s G = f_i(s (H - E)⁻¹)` for `s > 0` and an invertible `H - E`. -/
private theorem near_scaled_torusGreen_eq_cayley [NeZero L]
    (potential : (Fin d → ZMod L) → ℝ)
    (hInvertible : IsUnit (torusMatrix potential))
    (parameter : ℝ) (hParameter : 0 < parameter) :
    (parameter : ℂ) • torusGreen potential parameter =
      cayley Complex.I ((parameter : ℂ) • (torusMatrix potential)⁻¹) := by
  classical
  have hMask :
      siteMask (Finset.univ : Finset (Fin d → ZMod L)) =
        (1 : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ) := by
    ext spatialIndex spatialOther
    by_cases hSame : spatialIndex = spatialOther <;>
      simp [siteMask, Matrix.one_apply, hSame]
  have hPhysical :=
    near_scaled_physical_compression potential hInvertible parameter hParameter
      (Finset.univ : Finset (Fin d → ZMod L))
  have hNonpositive :
      hsSq ((parameter : ℂ) • torusGreen potential parameter -
        cayley Complex.I ((parameter : ℂ) • (torusMatrix potential)⁻¹)) ≤ 0 := by
    simpa [hMask, lossSum] using hPhysical
  apply sub_eq_zero.mp
  exact near_hsSq_eq_zero _
    (le_antisymm hNonpositive (AndersonDiffusion.elementary_hsSq_nonneg _))

/-- The Ward identity `‖s G‖²_HS = s Im tr G`. -/
private theorem near_scaled_torusGreen_hsSq [NeZero L]
    (potential : (Fin d → ZMod L) → ℝ)
    (hInvertible : IsUnit (torusMatrix potential))
    (parameter : ℝ) (hParameter : 0 < parameter) :
    hsSq ((parameter : ℂ) • torusGreen potential parameter) =
      parameter * (torusGreen potential parameter).trace.im := by
  have hBase :=
    near_real_smul_isHermitian parameter (torusMatrix potential)⁻¹
      (near_inverse_isHermitian _ (near_torusMatrix_isHermitian potential))
  have hWard :=
    near_cayley_trace_im_eq_hsSq
      ((parameter : ℂ) • (torusMatrix potential)⁻¹) hBase
  rw [← near_scaled_torusGreen_eq_cayley
    potential hInvertible parameter hParameter] at hWard
  simpa [Matrix.trace_smul, smul_eq_mul, Complex.mul_im] using hWard.symm

/-- At a positive height, and for an invertible `H - E`, the diagonal entries of `Im G` are nonnegative. -/
private theorem near_torusGreen_diagonal_im_nonneg [NeZero L]
    (potential : (Fin d → ZMod L) → ℝ)
    (hInvertible : IsUnit (torusMatrix potential))
    (parameter : ℝ) (hParameter : 0 < parameter)
    (spatialIndex : Fin d → ZMod L) :
    0 ≤ (torusGreen potential parameter spatialIndex spatialIndex).im := by
  classical
  have hPhysical :=
    near_physical_compression potential hInvertible parameter hParameter
      ({spatialIndex}ᶜ)
  have hLeft :=
    mul_nonneg hParameter.le
      (AndersonDiffusion.elementary_hsSq_nonneg
        (torusGreen potential parameter -
          IV.Compression.F parameter
            (siteMask ({spatialIndex}ᶜ) * (torusMatrix potential)⁻¹ *
              siteMask ({spatialIndex}ᶜ))))
  have hDiagonal :
      0 ≤ 2 * (torusGreen potential parameter spatialIndex spatialIndex).im := by
    simpa [lossSum] using hLeft.trans hPhysical
  linarith

private theorem near_lossSum_le_trace_im [NeZero L]
    (potential : (Fin d → ZMod L) → ℝ)
    (hInvertible : IsUnit (torusMatrix potential))
    (parameter : ℝ) (hParameter : 0 < parameter)
    (sites : Finset (Fin d → ZMod L)) :
    lossSum potential parameter sites ≤
      (torusGreen potential parameter).trace.im := by
  classical
  unfold lossSum
  calc
    (∑ spatialIndex ∈ sitesᶜ,
        (torusGreen potential parameter spatialIndex spatialIndex).im) ≤
        ∑ spatialIndex,
          (torusGreen potential parameter spatialIndex spatialIndex).im := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro spatialIndex hUniv hOutside
      exact near_torusGreen_diagonal_im_nonneg
        potential hInvertible parameter hParameter spatialIndex
    _ = (torusGreen potential parameter).trace.im := by
      simp [Matrix.trace]

private theorem near_abs_valMinAbs_le {torusSize : ℕ} [NeZero torusSize] (shift : ℤ) (residue : ZMod torusSize)
    (equal : (shift : ZMod torusSize) = residue) : |residue.valMinAbs| ≤ |shift| := by
  have minimal := ZMod.natAbs_min_of_le_div_two torusSize residue.valMinAbs shift
    (by rw [ZMod.coe_valMinAbs, equal]) (ZMod.natAbs_valMinAbs_le residue)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast minimal

/-- At most fifteen of the centers `0, ρ, 2ρ, …` are within `2ρ` of a given residue. -/
private theorem near_centers_card {torusSize radius : ℕ} [NeZero torusSize] (hRadius : 1 ≤ radius) (residue : ZMod torusSize) :
    (Finset.univ.filter fun label : Fin (torusSize / radius + 1) =>
      |(residue - ((radius * label.val : ℕ) : ZMod torusSize)).valMinAbs| ≤ 2 * (radius : ℤ)).card ≤ 15 := by
  classical
  have hSizePos : (0 : ℤ) < torusSize := by exact_mod_cast NeZero.pos torusSize
  have hRadiusPos : (0 : ℤ) < radius := by exact_mod_cast hRadius
  set selected := Finset.univ.filter fun label : Fin (torusSize / radius + 1) =>
      |(residue - ((radius * label.val : ℕ) : ZMod torusSize)).valMinAbs| ≤ 2 * (radius : ℤ)
  let box : ℤ → Finset ℤ := fun wrap =>
    Finset.Icc (((residue.val : ℤ) - torusSize * wrap) / radius - 2) (((residue.val : ℤ) - torusSize * wrap) / radius + 2)
  have hSubset : selected.image (fun label => (label.val : ℤ)) ⊆ (Finset.Icc (-1 : ℤ) 1).biUnion box := by
    intro value hValue
    obtain ⟨label, hLabel, rfl⟩ := Finset.mem_image.1 hValue
    have hClose := (Finset.mem_filter.1 hLabel).2
    set shift := (residue - ((radius * label.val : ℕ) : ZMod torusSize)).valMinAbs with hShift
    have hCast : (shift : ZMod torusSize) = residue - ((radius * label.val : ℕ) : ZMod torusSize) := ZMod.coe_valMinAbs _
    have hDvd : (torusSize : ℤ) ∣ (residue.val : ℤ) - radius * label.val - shift := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hCast, ZMod.natCast_zmod_val]
      push_cast
      ring
    obtain ⟨wrap, hWrap⟩ := hDvd
    have hVal : (residue.val : ℤ) < torusSize := by exact_mod_cast ZMod.val_lt residue
    have hVal0 : (0 : ℤ) ≤ residue.val := by positivity
    have hLabelBound : (radius : ℤ) * label.val ≤ torusSize := by
      have h1 : label.val ≤ torusSize / radius := Nat.lt_succ_iff.1 label.isLt
      exact_mod_cast (Nat.mul_le_mul_left radius h1).trans (Nat.mul_div_le torusSize radius)
    have hLabel0 : (0 : ℤ) ≤ radius * label.val := by positivity
    have hHalf : 2 * |shift| ≤ torusSize := by
      have h1 := ZMod.natAbs_valMinAbs_le (residue - ((radius * label.val : ℕ) : ZMod torusSize))
      rw [← hShift] at h1
      rw [Int.abs_eq_natAbs]
      omega
    have hTwo := abs_le.1 hClose
    have hShiftBounds := abs_le.1 (show |shift| ≤ |shift| from le_rfl)
    have hWrapUpper : wrap ≤ 1 := by
      by_contra hLarge
      have : (torusSize : ℤ) * 2 ≤ torusSize * wrap := mul_le_mul_of_nonneg_left (by omega) hSizePos.le
      omega
    have hWrapLower : -1 ≤ wrap := by
      by_contra hSmall
      have : (torusSize : ℤ) * wrap ≤ torusSize * (-2) := mul_le_mul_of_nonneg_left (by omega) hSizePos.le
      omega
    refine Finset.mem_biUnion.2 ⟨wrap, Finset.mem_Icc.2 ⟨hWrapLower, hWrapUpper⟩, Finset.mem_Icc.2 ⟨?_, ?_⟩⟩
    · have h1 : ((residue.val : ℤ) - torusSize * wrap) / radius < label.val + 3 := by
        rw [Int.ediv_lt_iff_lt_mul hRadiusPos]
        nlinarith [hTwo.1, hTwo.2]
      omega
    · have h1 : (label.val : ℤ) - 2 ≤ ((residue.val : ℤ) - torusSize * wrap) / radius := by
        rw [Int.le_ediv_iff_mul_le hRadiusPos]
        nlinarith [hTwo.1, hTwo.2]
      omega
  have hInjective : Function.Injective fun label : Fin (torusSize / radius + 1) => (label.val : ℤ) := by
    intro first second equal
    have equal' : ((first.val : ℕ) : ℤ) = (second.val : ℕ) := equal
    exact Fin.ext (by exact_mod_cast equal')
  calc selected.card = (selected.image fun label => (label.val : ℤ)).card := (Finset.card_image_of_injective _ hInjective).symm
    _ ≤ ((Finset.Icc (-1 : ℤ) 1).biUnion box).card := Finset.card_le_card hSubset
    _ ≤ ∑ wrap ∈ Finset.Icc (-1 : ℤ) 1, (box wrap).card := Finset.card_biUnion_le
    _ = ∑ _wrap ∈ Finset.Icc (-1 : ℤ) 1, 5 := by
        refine Finset.sum_congr rfl fun wrap _ => ?_
        rw [Int.card_Icc]
        omega
    _ = 15 := by simp

/-- For `1 ≤ ρ ≤ L` there are boxes such that every pair at distance at most `ρ` in each coordinate lies in
one box, no site is in more than `15 ^ d` boxes, there are at most `(2L/ρ)^d` of them, and the sites that can
be reached from a box are few. The proof takes boxes of size `2ρ` around the centers `ρ ℤ^d`. -/
private theorem near_box_cover (dimension steps torusSize radius : ℕ) [NeZero torusSize] (hRadius : 1 ≤ radius)
    (hRadiusSize : radius ≤ torusSize) :
    ∃ (label : Type) (_ : Fintype label) (box reach : label → Finset (Fin dimension → ZMod torusSize)),
      (∀ first second : Fin dimension → ZMod torusSize,
        (∀ coordinate, |((first coordinate - second coordinate).valMinAbs : ℝ)| ≤ radius) →
          ∃ index, first ∈ box index ∧ second ∈ box index) ∧
      (∀ site, (Finset.univ.filter fun index => site ∈ box index).card ≤ 15 ^ dimension) ∧
      ((Fintype.card label : ℝ) ≤ (2 * ((torusSize : ℝ) / radius)) ^ dimension) ∧
      (∀ index, ((reach index).card : ℝ) ≤ ((4 * steps + 9) * radius : ℝ) ^ dimension) ∧
      ∀ index, ∀ site ∈ box index, ∀ target, within (2 * steps + 2) site target → target ∈ reach index := by
  classical
  let center : (Fin dimension → Fin (torusSize / radius + 1)) → Fin dimension → ZMod torusSize :=
    fun index coordinate => ((radius * (index coordinate).val : ℕ) : ZMod torusSize)
  let box : (Fin dimension → Fin (torusSize / radius + 1)) → Finset (Fin dimension → ZMod torusSize) := fun index =>
    Finset.univ.filter fun site => ∀ coordinate, |(site coordinate - center index coordinate).valMinAbs| ≤ 2 * (radius : ℤ)
  let reach : (Fin dimension → Fin (torusSize / radius + 1)) → Finset (Fin dimension → ZMod torusSize) := fun index =>
    (Fintype.piFinset fun _ : Fin dimension => Finset.Icc (-(2 * (radius : ℤ) + 2 * steps + 2)) (2 * radius + 2 * steps + 2)).image
      fun shift coordinate => center index coordinate + ((shift coordinate : ℤ) : ZMod torusSize)
  refine ⟨Fin dimension → Fin (torusSize / radius + 1), inferInstance, box, reach, ?_, ?_, ?_, ?_, ?_⟩
  · intro first second hClose
    have hInt : ∀ coordinate, |(first coordinate - second coordinate).valMinAbs| ≤ (radius : ℤ) := fun coordinate => by
      exact_mod_cast hClose coordinate
    refine ⟨fun coordinate => ⟨(first coordinate).val / radius,
      Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt _).le)⟩, ?_, ?_⟩
    all_goals refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun coordinate => ?_⟩
    all_goals
      have hRemainder : (((first coordinate).val % radius : ℕ) : ZMod torusSize) =
          first coordinate - ((radius * ((first coordinate).val / radius) : ℕ) : ZMod torusSize) := by
        rw [eq_sub_iff_add_eq, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]
      have hSmall : ((first coordinate).val % radius : ℤ) < radius := by exact_mod_cast Nat.mod_lt _ hRadius
      have hNonneg : (0 : ℤ) ≤ ((first coordinate).val % radius : ℤ) := by
        have := Int.natCast_nonneg ((first coordinate).val % radius)
        exact_mod_cast this
    · refine (near_abs_valMinAbs_le ((first coordinate).val % radius : ℕ) _ (by rw [← hRemainder]; norm_cast)).trans ?_
      rw [abs_of_nonneg (by positivity)]
      push_cast
      omega
    · refine (near_abs_valMinAbs_le (((first coordinate).val % radius : ℕ) - (first coordinate - second coordinate).valMinAbs) _ ?_).trans ?_
      · rw [Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_natCast, hRemainder]
        change _ = second coordinate - ((radius * ((first coordinate).val / radius) : ℕ) : ZMod torusSize)
        ring
      · have hBound := abs_le.1 (hInt coordinate)
        push_cast
        rw [abs_le]
        constructor <;> omega
  · intro site
    have hSubset : (Finset.univ.filter fun index => site ∈ box index) ⊆ Fintype.piFinset fun coordinate =>
        Finset.univ.filter fun label : Fin (torusSize / radius + 1) =>
          |(site coordinate - ((radius * label.val : ℕ) : ZMod torusSize)).valMinAbs| ≤ 2 * (radius : ℤ) := by
      intro index hIndex
      have hMember := (Finset.mem_filter.1 (Finset.mem_filter.1 hIndex).2).2
      exact Fintype.mem_piFinset.2 fun coordinate => Finset.mem_filter.2 ⟨Finset.mem_univ _, hMember coordinate⟩
    refine (Finset.card_le_card hSubset).trans ?_
    rw [Fintype.card_piFinset]
    exact (Finset.prod_le_prod fun coordinate _ => near_centers_card hRadius (site coordinate)).trans (by simp)
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hRadiusReal : (0 : ℝ) < radius := by exact_mod_cast hRadius
    have h1 : ((torusSize / radius : ℕ) : ℝ) ≤ (torusSize : ℝ) / radius := Nat.cast_div_le
    have h2 : (1 : ℝ) ≤ (torusSize : ℝ) / radius := by
      rw [one_le_div hRadiusReal]
      exact_mod_cast hRadiusSize
    push_cast
    linarith
  · intro index
    have hCard : (reach index).card ≤ (4 * radius + 4 * steps + 5) ^ dimension := by
      refine Finset.card_image_le.trans ?_
      rw [Fintype.card_piFinset_const, Int.card_Icc]
      refine Nat.pow_le_pow_left ?_ _
      omega
    have hRadiusReal : (1 : ℝ) ≤ radius := by exact_mod_cast hRadius
    calc ((reach index).card : ℝ) ≤ (4 * radius + 4 * steps + 5 : ℝ) ^ dimension := by exact_mod_cast hCard
      _ ≤ _ := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have : (0 : ℝ) ≤ steps := by positivity
        nlinarith
  · intro index site hSite target hWithin
    obtain ⟨shift, hShift, rfl⟩ := hWithin
    have hMember := (Finset.mem_filter.1 hSite).2
    refine Finset.mem_image.2 ⟨fun coordinate => (site coordinate - center index coordinate).valMinAbs + shift coordinate, ?_, ?_⟩
    · refine Fintype.mem_piFinset.2 fun coordinate => Finset.mem_Icc.2 ?_
      have h1 := abs_le.1 (hMember coordinate)
      have h2 : |shift coordinate| ≤ ∑ other, |shift other| :=
        Finset.single_le_sum (f := fun other => |shift other|) (fun other _ => abs_nonneg _) (Finset.mem_univ coordinate)
      have h3 := abs_le.1 (h2.trans hShift)
      push_cast at h3
      constructor <;> omega
    · funext coordinate
      rw [Int.cast_add, ZMod.coe_valMinAbs, Pi.add_apply]
      ring

private noncomputable def nearConstant
    (dimension : ℕ) (recoveryBound imaginaryBound : ℝ) : ℝ :=
  1024 * (15 : ℝ) ^ dimension *
    (1 + recoveryBound + imaginaryBound * (2 : ℝ) ^ dimension)

private theorem nearConstant_pos
    (dimension : ℕ) (recoveryBound imaginaryBound : ℝ)
    (hRecoveryBound : 1 ≤ recoveryBound) (hImaginaryBound : 0 < imaginaryBound) :
    0 < nearConstant dimension recoveryBound imaginaryBound := by
  have hRecoveryPositive : 0 < recoveryBound :=
    lt_of_lt_of_le zero_lt_one hRecoveryBound
  unfold nearConstant
  positivity

/-- The near tail for any matrix `Lam` of finite range such that `f_i(Lam B_A Lamᴴ)` approximates
`f_i` of the compression at the two heights `s` and `s/h`, and its imaginary part is bounded by the
active matrix. -/
private theorem near_pointwise_from_cayley
    (dimension steps : ℕ) (recoveryBound imaginaryBound : ℝ)
    (hRecoveryBound : 1 ≤ recoveryBound) (hImaginaryBound : 0 < imaginaryBound)
    (torusSize : ℕ) [NeZero torusSize] (hSize : 3 ≤ torusSize)
    (potential : (Fin dimension → ZMod torusSize) → ℝ)
    (hInvertible : IsUnit (torusMatrix potential))
    (activeSites keptSites : Finset (Fin dimension → ZMod torusSize))
    (damping : (Fin dimension → ZMod torusSize) → ℂ)
    (recovery : Matrix (Fin dimension → ZMod torusSize) activeSites ℂ)
    (hLocal : ∀ spatialIndex activeIndex,
      recovery spatialIndex activeIndex ≠ 0 →
        within (2 * steps + 2) spatialIndex activeIndex)
    (scale : ℝ) (hScale : 0 < scale)
    (fraction : ℝ) (hFraction : 0 < fraction) (hFractionOne : fraction < 1)
    (hCayleyScale :
      hsSq
        (cayley Complex.I
            (siteMask (activeSites ∪ keptSites) *
              ((scale : ℂ) • (torusMatrix potential)⁻¹) *
              siteMask (activeSites ∪ keptSites)) -
          cayley Complex.I
            (recovery * activeInverse potential activeSites scale * recoveryᴴ)) ≤
        recoveryBound * scale ^ 2 * (torusSize : ℝ) ^ dimension)
    (hCayleyLargeScale :
      hsSq
        (cayley Complex.I
            (siteMask (activeSites ∪ keptSites) *
              (((scale / fraction : ℝ) : ℂ) • (torusMatrix potential)⁻¹) *
              siteMask (activeSites ∪ keptSites)) -
          cayley Complex.I
            (recovery * activeInverse potential activeSites (scale / fraction) *
              recoveryᴴ)) ≤
        recoveryBound * (scale / fraction) ^ 2 * (torusSize : ℝ) ^ dimension)
    (hImaginary : ∀
        (spatialBlock : Finset (Fin dimension → ZMod torusSize))
        (activeBlock : Finset activeSites),
      (∀ spatialIndex ∈ spatialBlock, ∀ activeIndex,
        activeIndex ∉ activeBlock → recovery spatialIndex activeIndex = 0) →
      ∑ spatialIndex ∈ spatialBlock, ∑ spatialOther ∈ spatialBlock,
        ‖((2 * Complex.I)⁻¹ •
          (cayley Complex.I
              (recovery * activeInverse potential activeSites scale * recoveryᴴ) -
            (cayley Complex.I
              (recovery * activeInverse potential activeSites scale * recoveryᴴ))ᴴ))
            spatialIndex spatialOther‖ ^ 2 ≤
        imaginaryBound *
          ∑ activeIndex ∈ activeBlock, ∑ activeOther ∈ activeBlock,
            ‖activeMatrix potential activeSites damping scale activeIndex activeOther‖ ^ 2)
    (radius : ℕ) (hRadius : 1 ≤ radius) (hRadiusSize : radius ≤ torusSize)
    (tolerance : ℝ)
    (hLocalMass : ∀ spatialBlock : Finset (Fin dimension → ZMod torusSize),
      (spatialBlock.card : ℝ) ≤ ((4 * steps + 9) * radius : ℝ) ^ dimension →
      ∑ activeIndex : activeSites, ∑ activeOther : activeSites,
        (if activeIndex.1 ∈ spatialBlock ∧ activeOther.1 ∈ spatialBlock then
          ‖activeMatrix potential activeSites damping scale activeIndex activeOther‖ ^ 2
        else 0) ≤ tolerance) :
    scale * ∑ spatialIndex, ∑ spatialOther,
      (if ∀ coordinate,
          |((spatialIndex coordinate - spatialOther coordinate).valMinAbs : ℝ)| ≤ radius
        then ‖torusGreen potential scale spatialIndex spatialOther‖ ^ 2 else 0) ≤
      4 * lossSum potential scale (activeSites ∪ keptSites) +
        nearConstant dimension recoveryBound imaginaryBound * fraction *
          (torusGreen potential (scale / fraction)).trace.im +
        nearConstant dimension recoveryBound imaginaryBound * scale *
          (torusSize : ℝ) ^ dimension +
        nearConstant dimension recoveryBound imaginaryBound / (fraction ^ 2 * scale) *
          ((torusSize : ℝ) / radius) ^ dimension * tolerance := by
  classical
  let compressedBase :=
    siteMask (activeSites ∪ keptSites) *
      ((scale : ℂ) • (torusMatrix potential)⁻¹) *
      siteMask (activeSites ∪ keptSites)
  let recoveredBase :=
    recovery * activeInverse potential activeSites scale * recoveryᴴ
  let compressedGreen := cayley Complex.I compressedBase
  let recoveredGreen := cayley Complex.I recoveredBase
  let entrySelector :
      (Fin dimension → ZMod torusSize) →
        (Fin dimension → ZMod torusSize) → Prop :=
    fun spatialIndex spatialOther =>
      ∀ coordinate,
        |((spatialIndex coordinate - spatialOther coordinate).valMinAbs : ℝ)| ≤ radius
  have hEntryComparison :=
    near_rescaled_entry_mass_three_le entrySelector
      (torusGreen potential scale) compressedGreen recoveredGreen scale hScale
  have hCayleyError :
      hsSq (compressedGreen - recoveredGreen) ≤
        recoveryBound * scale ^ 2 * (torusSize : ℝ) ^ dimension :=
    hCayleyScale
  have hCayleyContribution :
      (4 / scale) * hsSq (compressedGreen - recoveredGreen) ≤
        4 * recoveryBound * scale * (torusSize : ℝ) ^ dimension := by
    calc
      _ ≤ (4 / scale) *
          (recoveryBound * scale ^ 2 * (torusSize : ℝ) ^ dimension) :=
        mul_le_mul_of_nonneg_left hCayleyError (by positivity)
      _ = _ := by
        field_simp [hScale.ne'] <;> ring
  have hPhysicalScale :=
    near_physical_compression potential hInvertible scale hScale
      (activeSites ∪ keptSites)
  have hScaledPhysical :
      hsSq ((scale : ℂ) • torusGreen potential scale - compressedGreen) ≤
        2 * scale * lossSum potential scale (activeSites ∪ keptSites) := by
    simpa only [compressedGreen, compressedBase] using
      near_scaled_physical_compression potential hInvertible scale hScale
        (activeSites ∪ keptSites)
  have hPhysicalContribution :
      (2 / scale) *
          hsSq ((scale : ℂ) • torusGreen potential scale - compressedGreen) ≤
        4 * lossSum potential scale (activeSites ∪ keptSites) := by
    calc
      _ ≤ (2 / scale) *
          (2 * scale * lossSum potential scale (activeSites ∪ keptSites)) :=
        mul_le_mul_of_nonneg_left hScaledPhysical (by positivity)
      _ = _ := by
        field_simp [hScale.ne'] <;> ring
  have hLargeScale : 0 < scale / fraction := div_pos hScale hFraction
  have hPhysicalLargeScale :=
    near_physical_compression potential hInvertible (scale / fraction) hLargeScale
      (activeSites ∪ keptSites)
  have hScaledPhysicalLargeScale :=
    near_scaled_physical_compression potential hInvertible
      (scale / fraction) hLargeScale (activeSites ∪ keptSites)
  suffices hRecoveredContribution :
      (4 / scale) *
          (∑ spatialIndex, ∑ spatialOther,
            if entrySelector spatialIndex spatialOther then
              ‖recoveredGreen spatialIndex spatialOther‖ ^ 2 else 0) ≤
        nearConstant dimension recoveryBound imaginaryBound * fraction *
            (torusGreen potential (scale / fraction)).trace.im +
          (nearConstant dimension recoveryBound imaginaryBound - 4 * recoveryBound) *
            scale * (torusSize : ℝ) ^ dimension +
          nearConstant dimension recoveryBound imaginaryBound / (fraction ^ 2 * scale) *
            ((torusSize : ℝ) / radius) ^ dimension * tolerance by
    have hSameSum : (4 / scale) * (∑ spatialIndex, ∑ spatialOther,
          @ite ℝ (entrySelector spatialIndex spatialOther) (Classical.propDecidable _)
            (‖recoveredGreen spatialIndex spatialOther‖ ^ 2) 0) =
        (4 / scale) * (∑ spatialIndex, ∑ spatialOther,
          if entrySelector spatialIndex spatialOther then ‖recoveredGreen spatialIndex spatialOther‖ ^ 2 else 0) := by
      congr 1
      refine Finset.sum_congr rfl fun spatialIndex _ => Finset.sum_congr rfl fun spatialOther _ => ?_
      by_cases hSelected : entrySelector spatialIndex spatialOther
      · exact (if_pos hSelected).trans (if_pos hSelected).symm
      · exact (if_neg hSelected).trans (if_neg hSelected).symm
    have hRecoveredClassical := (le_of_eq hSameSum).trans hRecoveredContribution
    have hCombined := hEntryComparison.trans
      (add_le_add (add_le_add hPhysicalContribution hCayleyContribution) hRecoveredClassical)
    refine le_trans (le_of_eq ?_) (hCombined.trans (le_of_eq ?_))
    · congr 1
      refine Finset.sum_congr rfl fun spatialIndex _ => Finset.sum_congr rfl fun spatialOther _ => ?_
      by_cases hSelected : entrySelector spatialIndex spatialOther
      · exact (if_pos hSelected).trans (if_pos hSelected).symm
      · exact (if_neg hSelected).trans (if_neg hSelected).symm
    · ring
  have hRecoveredHermitian : recoveredBase.IsHermitian :=
    near_sandwich_isHermitian recovery _
      (near_activeInverse_isHermitian potential activeSites scale)
  have hRecoveredWard :
      recoveredGreen.trace.im = hsSq recoveredGreen :=
    near_cayley_trace_im_eq_hsSq recoveredBase hRecoveredHermitian
  have hRecoveredTraceNonnegative : 0 ≤ recoveredGreen.trace.im :=
    near_cayley_trace_im_nonneg recoveredBase hRecoveredHermitian
  have hLargeRecoveredHermitian :
      (recovery * activeInverse potential activeSites (scale / fraction) *
        recoveryᴴ).IsHermitian :=
    near_sandwich_isHermitian recovery _
      (near_activeInverse_isHermitian potential activeSites (scale / fraction))
  have hLargeRecoveredWard :=
    near_cayley_trace_im_eq_hsSq
      (recovery * activeInverse potential activeSites (scale / fraction) * recoveryᴴ)
      hLargeRecoveredHermitian
  let largeCompressedGreen :=
    cayley Complex.I
      (siteMask (activeSites ∪ keptSites) *
        (((scale / fraction : ℝ) : ℂ) • (torusMatrix potential)⁻¹) *
        siteMask (activeSites ∪ keptSites))
  let largeRecoveredGreen :=
    cayley Complex.I
      (recovery * activeInverse potential activeSites (scale / fraction) * recoveryᴴ)
  have hLargeGreenWard :=
    near_scaled_torusGreen_hsSq
      potential hInvertible (scale / fraction) hLargeScale
  have hLargeLoss :=
    near_lossSum_le_trace_im
      potential hInvertible (scale / fraction) hLargeScale (activeSites ∪ keptSites)
  have hLargePhysicalTrace :
      hsSq
        ((((scale / fraction : ℝ) : ℂ) •
            torusGreen potential (scale / fraction)) - largeCompressedGreen) ≤
        2 * (scale / fraction) *
          (torusGreen potential (scale / fraction)).trace.im := by
    exact hScaledPhysicalLargeScale.trans
      (mul_le_mul_of_nonneg_left hLargeLoss (by positivity))
  have hLargeCompressionBound :
      hsSq largeCompressedGreen ≤
        6 * (scale / fraction) *
          (torusGreen potential (scale / fraction)).trace.im := by
    calc
      _ ≤
          2 * hsSq
            ((((scale / fraction : ℝ) : ℂ) •
                torusGreen potential (scale / fraction)) - largeCompressedGreen) +
            2 * hsSq
              (((scale / fraction : ℝ) : ℂ) •
                torusGreen potential (scale / fraction)) :=
        near_hsSq_le_two _ _
      _ ≤
          2 * (2 * (scale / fraction) *
            (torusGreen potential (scale / fraction)).trace.im) +
            2 * hsSq
              (((scale / fraction : ℝ) : ℂ) •
                torusGreen potential (scale / fraction)) :=
        add_le_add (mul_le_mul_of_nonneg_left hLargePhysicalTrace (by norm_num)) le_rfl
      _ = _ := by
        rw [hLargeGreenWard]
        ring
  have hLargeTraceBound :
      largeRecoveredGreen.trace.im ≤
        12 * (scale / fraction) *
            (torusGreen potential (scale / fraction)).trace.im +
          2 * recoveryBound * (scale / fraction) ^ 2 *
            (torusSize : ℝ) ^ dimension := by
    calc
      largeRecoveredGreen.trace.im = hsSq largeRecoveredGreen :=
        hLargeRecoveredWard
      _ ≤ 2 * hsSq (largeCompressedGreen - largeRecoveredGreen) +
          2 * hsSq largeCompressedGreen :=
        near_hsSq_le_two _ _
      _ ≤
          2 * (recoveryBound * (scale / fraction) ^ 2 *
            (torusSize : ℝ) ^ dimension) +
            2 * (6 * (scale / fraction) *
              (torusGreen potential (scale / fraction)).trace.im) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hCayleyLargeScale (by norm_num))
          (mul_le_mul_of_nonneg_left hLargeCompressionBound (by norm_num))
      _ = _ := by
        ring
  have hActiveRescale :
      activeInverse potential activeSites (scale / fraction) =
        (fraction⁻¹ : ℂ) • activeInverse potential activeSites scale := by
    ext activeIndex activeOther
    change
      ((scale / fraction : ℝ) : ℂ) *
          (torusMatrix potential)⁻¹ activeIndex.1 activeOther.1 =
        (fraction⁻¹ : ℂ) *
          ((scale : ℂ) * (torusMatrix potential)⁻¹ activeIndex.1 activeOther.1)
    push_cast
    ring
  have hRecoveredRescale :
      (fraction⁻¹ : ℂ) • recoveredBase =
        recovery * activeInverse potential activeSites (scale / fraction) *
          recoveryᴴ := by
    rw [hActiveRescale, Matrix.mul_smul, Matrix.smul_mul]
  have hSplitTraceBound :
      (cayley Complex.I ((fraction⁻¹ : ℂ) • recoveredBase)).trace.im ≤
        12 * (scale / fraction) *
            (torusGreen potential (scale / fraction)).trace.im +
          2 * recoveryBound * (scale / fraction) ^ 2 *
            (torusSize : ℝ) ^ dimension := by
    rw [hRecoveredRescale]
    exact hLargeTraceBound
  have hToleranceNonnegative : 0 ≤ tolerance := by
    have hEmpty :=
      hLocalMass (∅ : Finset (Fin dimension → ZMod torusSize)) (by
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity)
    simpa using hEmpty
  obtain ⟨label, labelFintype, box, reach, hPairs, hMultiplicity, hLabelCard, hReachCard, hReach⟩ :=
    near_box_cover dimension steps torusSize radius hRadius hRadiusSize
  have hSplit := near_split recoveredBase hRecoveredHermitian fraction hFraction hFractionOne box (15 ^ dimension)
    (fun site => by convert hMultiplicity site)
  have hSelectedCover :
      (∑ spatialIndex, ∑ spatialOther,
        if entrySelector spatialIndex spatialOther then ‖recoveredGreen spatialIndex spatialOther‖ ^ 2 else 0) ≤
      ∑ index, ∑ spatialIndex ∈ box index, ∑ spatialOther ∈ box index, ‖recoveredGreen spatialIndex spatialOther‖ ^ 2 := by
    calc _ ≤ ∑ spatialIndex, ∑ spatialOther, ∑ index,
          (if spatialIndex ∈ box index ∧ spatialOther ∈ box index then ‖recoveredGreen spatialIndex spatialOther‖ ^ 2 else 0) := by
          refine Finset.sum_le_sum fun spatialIndex _ => Finset.sum_le_sum fun spatialOther _ => ?_
          have hNonneg : ∀ index ∈ (Finset.univ : Finset label),
              0 ≤ (if spatialIndex ∈ box index ∧ spatialOther ∈ box index then
                ‖recoveredGreen spatialIndex spatialOther‖ ^ 2 else 0) := fun index _ => by
            split_ifs
            · exact sq_nonneg _
            · exact le_rfl
          by_cases hNearPair : entrySelector spatialIndex spatialOther
          · obtain ⟨index, hFirst, hSecond⟩ := hPairs spatialIndex spatialOther hNearPair
            rw [if_pos hNearPair]
            refine le_trans (le_of_eq ?_) (Finset.single_le_sum hNonneg (Finset.mem_univ index))
            rw [if_pos ⟨hFirst, hSecond⟩]
          · rw [if_neg hNearPair]
            exact Finset.sum_nonneg hNonneg
      _ = ∑ spatialIndex, ∑ index, ∑ spatialOther,
          (if spatialIndex ∈ box index ∧ spatialOther ∈ box index then ‖recoveredGreen spatialIndex spatialOther‖ ^ 2 else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ index, ∑ spatialIndex, ∑ spatialOther,
          (if spatialIndex ∈ box index ∧ spatialOther ∈ box index then ‖recoveredGreen spatialIndex spatialOther‖ ^ 2 else 0) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun index _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (box index))
            (fun spatialIndex _ hOutside => Finset.sum_eq_zero fun spatialOther _ => if_neg fun hBoth => hOutside hBoth.1)]
          refine Finset.sum_congr rfl fun spatialIndex hFirst => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (box index))
            (fun spatialOther _ hOutside => if_neg fun hBoth => hOutside hBoth.2)]
          exact Finset.sum_congr rfl fun spatialOther hSecond => if_pos ⟨hFirst, hSecond⟩
  have hBlocks : ∀ index, ∑ spatialIndex ∈ box index, ∑ spatialOther ∈ box index,
      ‖((2 * Complex.I)⁻¹ • (cayley Complex.I recoveredBase - (cayley Complex.I recoveredBase)ᴴ)) spatialIndex spatialOther‖ ^ 2 ≤
        imaginaryBound * tolerance := by
    intro index
    refine (hImaginary (box index) (Finset.univ.filter fun active : activeSites => active.1 ∈ reach index) ?_).trans
      (mul_le_mul_of_nonneg_left ?_ hImaginaryBound.le)
    · intro spatialIndex hSpatial active hOutside
      by_contra hNonzero
      exact hOutside (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hReach index spatialIndex hSpatial active (hLocal spatialIndex active hNonzero)⟩)
    · refine le_trans (le_of_eq ?_) (hLocalMass (reach index) (hReachCard index))
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun active _ => ?_
      by_cases hActive : active.1 ∈ reach index
      · rw [if_pos hActive, Finset.sum_filter]
        exact Finset.sum_congr rfl fun other _ => by simp only [hActive, true_and]
      · rw [if_neg hActive]
        exact (Finset.sum_eq_zero fun other _ => if_neg fun hBoth => hActive hBoth.1).symm
  have hImaginaryTotal : ∑ index, ∑ spatialIndex ∈ box index, ∑ spatialOther ∈ box index,
      ‖((2 * Complex.I)⁻¹ • (cayley Complex.I recoveredBase - (cayley Complex.I recoveredBase)ᴴ)) spatialIndex spatialOther‖ ^ 2 ≤
        (2 : ℝ) ^ dimension * ((torusSize : ℝ) / radius) ^ dimension * (imaginaryBound * tolerance) := by
    refine (Finset.sum_le_sum fun index _ => hBlocks index).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_pow]
    exact mul_le_mul_of_nonneg_right hLabelCard (mul_nonneg hImaginaryBound.le hToleranceNonnegative)
  have hTraceNonnegative : 0 ≤ (torusGreen potential (scale / fraction)).trace.im := by
    have hMass : (0 : ℝ) ≤ hsSq ((((scale / fraction : ℝ) : ℂ) • torusGreen potential (scale / fraction)) - largeCompressedGreen) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hProduct := hMass.trans hLargePhysicalTrace
    exact nonneg_of_mul_nonneg_right hProduct (by positivity)
  have hWeight : (1 : ℝ) ≤ (15 : ℝ) ^ dimension := one_le_pow₀ (by norm_num)
  have hTwoPower : (0 : ℝ) < (2 : ℝ) ^ dimension := by positivity
  have hRecoveryPositive : 0 < recoveryBound := lt_of_lt_of_le zero_lt_one hRecoveryBound
  have hVolume : (0 : ℝ) ≤ (torusSize : ℝ) ^ dimension := by positivity
  have hBoxes : (0 : ℝ) ≤ ((torusSize : ℝ) / radius) ^ dimension := by positivity
  have hTotal := hSelectedCover.trans (hSplit.trans (add_le_add
    (mul_le_mul_of_nonneg_left hSplitTraceBound (by positivity)) (mul_le_mul_of_nonneg_left hImaginaryTotal (by positivity))))
  refine (mul_le_mul_of_nonneg_left hTotal (by positivity)).trans ?_
  push_cast
  have hExpand : 4 / scale * (16 * (15 : ℝ) ^ dimension * fraction ^ 2 *
        (12 * (scale / fraction) * (torusGreen potential (scale / fraction)).trace.im +
          2 * recoveryBound * (scale / fraction) ^ 2 * (torusSize : ℝ) ^ dimension) +
        16 * fraction⁻¹ ^ 2 * ((2 : ℝ) ^ dimension * ((torusSize : ℝ) / radius) ^ dimension * (imaginaryBound * tolerance))) =
      (768 * (15 : ℝ) ^ dimension) * (fraction * (torusGreen potential (scale / fraction)).trace.im) +
        (128 * (15 : ℝ) ^ dimension * recoveryBound) * (scale * (torusSize : ℝ) ^ dimension) +
        (64 * (2 : ℝ) ^ dimension * imaginaryBound) *
          (1 / (fraction ^ 2 * scale) * ((torusSize : ℝ) / radius) ^ dimension * tolerance) := by
    generalize (torusGreen potential (scale / fraction)).trace.im = traceValue
    generalize ((torusSize : ℝ) / radius) ^ dimension = boxValue
    field_simp
    ring
  rw [hExpand]
  have hFirstConstant : 768 * (15 : ℝ) ^ dimension ≤ nearConstant dimension recoveryBound imaginaryBound := by
    unfold nearConstant
    have hRest : 0 ≤ (15 : ℝ) ^ dimension * (recoveryBound + imaginaryBound * (2 : ℝ) ^ dimension) := by positivity
    nlinarith
  have hSecondConstant : 128 * (15 : ℝ) ^ dimension * recoveryBound ≤
      nearConstant dimension recoveryBound imaginaryBound - 4 * recoveryBound := by
    unfold nearConstant
    have hRest : 0 ≤ (15 : ℝ) ^ dimension * (1 + imaginaryBound * (2 : ℝ) ^ dimension) := by positivity
    have hMain : recoveryBound ≤ (15 : ℝ) ^ dimension * recoveryBound := le_mul_of_one_le_left hRecoveryPositive.le hWeight
    nlinarith
  have hThirdConstant : 64 * (2 : ℝ) ^ dimension * imaginaryBound ≤ nearConstant dimension recoveryBound imaginaryBound := by
    unfold nearConstant
    have hRest : 0 ≤ (15 : ℝ) ^ dimension * (1 + recoveryBound) := by positivity
    have hMain : imaginaryBound * (2 : ℝ) ^ dimension ≤ (15 : ℝ) ^ dimension * (imaginaryBound * (2 : ℝ) ^ dimension) :=
      le_mul_of_one_le_left (by positivity) hWeight
    have hPositive : 0 ≤ imaginaryBound * (2 : ℝ) ^ dimension := by positivity
    nlinarith
  calc _ ≤ nearConstant dimension recoveryBound imaginaryBound * (fraction * (torusGreen potential (scale / fraction)).trace.im) +
        (nearConstant dimension recoveryBound imaginaryBound - 4 * recoveryBound) * (scale * (torusSize : ℝ) ^ dimension) +
        nearConstant dimension recoveryBound imaginaryBound *
          (1 / (fraction ^ 2 * scale) * ((torusSize : ℝ) / radius) ^ dimension * tolerance) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_right hFirstConstant (mul_nonneg hFraction.le hTraceNonnegative)
        · exact mul_le_mul_of_nonneg_right hSecondConstant (mul_nonneg hScale.le hVolume)
        · exact mul_le_mul_of_nonneg_right hThirdConstant
            (mul_nonneg (mul_nonneg (by positivity) hBoxes) hToleranceNonnegative)
    _ = _ := by ring

/-- The near tail for any matrix `Lam` of finite range that satisfies the approximation of
`recovery_approx` at every height and the bound of `damping_imaginary` for the imaginary part. -/
private theorem near_pointwise_bound
    (dimension steps : ℕ) (recoveryBound imaginaryBound : ℝ)
    (hRecoveryBound : 1 ≤ recoveryBound) (hImaginaryBound : 0 < imaginaryBound)
    (torusSize : ℕ) [NeZero torusSize] (hSize : 3 ≤ torusSize)
    (potential : (Fin dimension → ZMod torusSize) → ℝ)
    (hInvertible : IsUnit (torusMatrix potential))
    (activeSites keptSites : Finset (Fin dimension → ZMod torusSize))
    (damping : (Fin dimension → ZMod torusSize) → ℂ)
    (recovery : Matrix (Fin dimension → ZMod torusSize) activeSites ℂ)
    (hLocal : ∀ spatialIndex activeIndex,
      recovery spatialIndex activeIndex ≠ 0 →
        within (2 * steps + 2) spatialIndex activeIndex)
    (hApprox : ∀ scale : ℝ, 0 < scale →
      hsSq
        (siteMask (activeSites ∪ keptSites) *
            ((scale : ℂ) • (torusMatrix potential)⁻¹) *
            siteMask (activeSites ∪ keptSites) -
          recovery * activeInverse potential activeSites scale * recoveryᴴ) ≤
        recoveryBound * scale ^ 2 * (torusSize : ℝ) ^ dimension)
    (scale : ℝ) (hScale : 0 < scale) (hScaleOne : scale ≤ 1)
    (hImaginary : ∀
        (spatialBlock : Finset (Fin dimension → ZMod torusSize))
        (activeBlock : Finset activeSites),
      (activeInverse potential activeSites scale).IsHermitian →
      (∀ spatialIndex ∈ spatialBlock, ∀ activeIndex,
        activeIndex ∉ activeBlock → recovery spatialIndex activeIndex = 0) →
      ∑ spatialIndex ∈ spatialBlock, ∑ spatialOther ∈ spatialBlock,
        ‖((2 * Complex.I)⁻¹ •
          (cayley Complex.I
              (recovery * activeInverse potential activeSites scale * recoveryᴴ) -
            (cayley Complex.I
              (recovery * activeInverse potential activeSites scale * recoveryᴴ))ᴴ))
            spatialIndex spatialOther‖ ^ 2 ≤
        imaginaryBound *
          ∑ activeIndex ∈ activeBlock, ∑ activeOther ∈ activeBlock,
            ‖activeMatrix potential activeSites damping scale activeIndex activeOther‖ ^ 2)
    (fraction : ℝ) (hFraction : 0 < fraction) (hFractionOne : fraction < 1)
    (radius : ℕ) (hRadius : 1 ≤ radius) (hRadiusSize : radius ≤ torusSize)
    (tolerance : ℝ)
    (hLocalMass : ∀ spatialBlock : Finset (Fin dimension → ZMod torusSize),
      (spatialBlock.card : ℝ) ≤ ((4 * steps + 9) * radius : ℝ) ^ dimension →
      ∑ activeIndex : activeSites, ∑ activeOther : activeSites,
        (if activeIndex.1 ∈ spatialBlock ∧ activeOther.1 ∈ spatialBlock then
          ‖activeMatrix potential activeSites damping scale activeIndex activeOther‖ ^ 2
        else 0) ≤ tolerance) :
    scale * ∑ spatialIndex, ∑ spatialOther,
      (if ∀ coordinate,
          |((spatialIndex coordinate - spatialOther coordinate).valMinAbs : ℝ)| ≤ radius
        then ‖torusGreen potential scale spatialIndex spatialOther‖ ^ 2 else 0) ≤
      4 * lossSum potential scale (activeSites ∪ keptSites) +
        nearConstant dimension recoveryBound imaginaryBound * fraction *
          (torusGreen potential (scale / fraction)).trace.im +
        nearConstant dimension recoveryBound imaginaryBound * scale *
          (torusSize : ℝ) ^ dimension +
        nearConstant dimension recoveryBound imaginaryBound / (fraction ^ 2 * scale) *
          ((torusSize : ℝ) / radius) ^ dimension * tolerance := by
  classical
  have hCayleyApprox (parameter : ℝ) (hParameter : 0 < parameter) :
      hsSq
        (cayley Complex.I
            (siteMask (activeSites ∪ keptSites) *
              ((parameter : ℂ) • (torusMatrix potential)⁻¹) *
              siteMask (activeSites ∪ keptSites)) -
          cayley Complex.I
            (recovery * activeInverse potential activeSites parameter * recoveryᴴ)) ≤
        recoveryBound * parameter ^ 2 * (torusSize : ℝ) ^ dimension := by
    exact
      (near_cayley_hsSq_le _ _
        (near_compression_isHermitian potential (activeSites ∪ keptSites) parameter)
        (near_sandwich_isHermitian recovery _
          (near_activeInverse_isHermitian potential activeSites parameter))).trans
        (hApprox parameter hParameter)
  refine near_pointwise_from_cayley dimension steps recoveryBound imaginaryBound
    hRecoveryBound hImaginaryBound torusSize hSize potential hInvertible
    activeSites keptSites damping recovery hLocal scale hScale
    fraction hFraction hFractionOne
    (hCayleyApprox scale hScale)
    (hCayleyApprox (scale / fraction) (div_pos hScale hFraction))
    ?_ radius hRadius hRadiusSize tolerance hLocalMass
  intro spatialBlock activeBlock hSupport
  exact hImaginary spatialBlock activeBlock
    (near_activeInverse_isHermitian potential activeSites scale) hSupport

/-- The near tail of the true resolvent at the height `s`: the mass at distance at most `ρ` in every
coordinate, for one potential. -/
theorem fixed_near (d : ℕ) (j₀ : Fin d) (M p P : ℝ) (hM : 1 ≤ M) (hp : 0 < p) (hP : p ≤ P) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (v : (Fin d → ZMod L) → ℝ), (∀ x, |v x| ≤ M) →
      IsUnit (torusMatrix v) → ∀ (A K : Finset (Fin d → ZMod L)) (rank : (Fin d → ZMod L) → ℕ),
      Recoverable j₀ n A K rank → ∀ r : (Fin d → ZMod L) → ℂ, (∀ i ∈ A, p ≤ (r i).im ∧ ‖r i‖ ≤ P) →
      ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ h : ℝ, 0 < h → h < 1 → ∀ ρ : ℕ, 1 ≤ ρ → ρ ≤ L → ∀ τ : ℝ,
      (∀ Q : Finset (Fin d → ZMod L), (Q.card : ℝ) ≤ ((4 * n + 9) * ρ : ℝ) ^ d →
        ∑ i : A, ∑ j : A, (if i.1 ∈ Q ∧ j.1 ∈ Q then ‖activeMatrix v A r s i j‖ ^ 2 else 0) ≤ τ) →
      s * ∑ x, ∑ y, (if ∀ l, |((x l - y l).valMinAbs : ℝ)| ≤ ρ then ‖torusGreen v s x y‖ ^ 2 else 0) ≤
        4 * lossSum v s (A ∪ K) + C * h * (torusGreen v (s / h)).trace.im + C * s * (L : ℝ) ^ d +
          C / (h ^ 2 * s) * ((L : ℝ) / ρ) ^ d * τ := by
  classical
  obtain ⟨recoveryBound, hRecoveryBound, hRecovery⟩ :=
    recovery_approx d j₀ M hM n
  obtain ⟨imaginaryBound, hImaginaryBound, hImaginary⟩ :=
    damping_imaginary p P recoveryBound hp hRecoveryBound
  refine ⟨nearConstant d recoveryBound imaginaryBound,
    nearConstant_pos d recoveryBound imaginaryBound hRecoveryBound hImaginaryBound, ?_⟩
  intro torusSize torusInstance hSize potential hPotential hInvertible
    activeSites keptSites rankFunction hRecoverable damping hDamping
  obtain ⟨recovery, hExpansive, hRecoveryNorm, hLocal, hApprox⟩ :=
    hRecovery torusSize hSize potential hPotential hInvertible
      activeSites keptSites rankFunction hRecoverable
  intro scale hScale hScaleOne fraction hFraction hFractionOne
    radius hRadius hRadiusSize tolerance hLocalMass
  refine near_pointwise_bound d n recoveryBound imaginaryBound
    hRecoveryBound hImaginaryBound torusSize hSize potential hInvertible
    activeSites keptSites damping recovery hLocal hApprox scale hScale hScaleOne
    ?_ fraction hFraction hFractionOne radius hRadius hRadiusSize tolerance hLocalMass
  intro spatialBlock activeBlock hHermitian hSupport
  exact hImaginary
    (Fin d → ZMod torusSize) activeSites
    (activeInverse potential activeSites scale)
    (fun activeIndex : activeSites => damping activeIndex)
    recovery spatialBlock activeBlock hHermitian
    (fun activeIndex => (hDamping activeIndex activeIndex.property).1)
    (fun activeIndex => (hDamping activeIndex activeIndex.property).2)
    hExpansive hRecoveryNorm hSupport

end AndersonDiffusion.Fixed
