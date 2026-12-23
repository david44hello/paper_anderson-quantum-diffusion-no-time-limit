-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements
public import Mathlib.Tactic

/-!
# The spectral splitting for the near tail in the proof of Proposition 5.4

For a Hermitian matrix `K` and `0 < h < 1`, the part of `f_i(K)` with `|K| ≤ h` is small in the
Hilbert--Schmidt norm, and the real part of the rest is bounded by its imaginary part.
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open Matrix
open scoped ComplexOrder

attribute [local instance] Classical.propDecidable

private noncomputable def nearImaginary {index : Type} [Fintype index]
    [DecidableEq index] (matrix : Matrix index index ℂ) : Matrix index index ℂ :=
  (2 * Complex.I)⁻¹ • (cayley Complex.I matrix - (cayley Complex.I matrix)ᴴ)

private noncomputable def nearBlockSq {index blockIndex : Type}
    [Fintype index] [Fintype blockIndex] (blocks : blockIndex → Finset index)
    (matrix : Matrix index index ℂ) : ℝ :=
  ∑ block, ∑ row ∈ blocks block, ∑ column ∈ blocks block, ‖matrix row column‖ ^ 2

private lemma near_blockSq_nonneg {index blockIndex : Type}
    [Fintype index] [Fintype blockIndex] (blocks : blockIndex → Finset index)
    (matrix : Matrix index index ℂ) :
    0 ≤ nearBlockSq blocks matrix := by
  unfold nearBlockSq
  positivity

private lemma near_norm_add_sq (first second : ℂ) :
    ‖first + second‖ ^ 2 ≤ 2 * ‖first‖ ^ 2 + 2 * ‖second‖ ^ 2 := by
  calc
    ‖first + second‖ ^ 2 ≤ (‖first‖ + ‖second‖) ^ 2 := by
      gcongr
      exact norm_add_le first second
    _ ≤ 2 * ‖first‖ ^ 2 + 2 * ‖second‖ ^ 2 := by
      nlinarith [sq_nonneg (‖first‖ - ‖second‖)]

private lemma near_norm_split_sq (first second third : ℂ) :
    ‖first + second + Complex.I * third‖ ^ 2 ≤
      4 * ‖first‖ ^ 2 + 4 * ‖second‖ ^ 2 + 2 * ‖third‖ ^ 2 := by
  have firstBound := near_norm_add_sq first second
  have secondBound := near_norm_add_sq (first + second) (Complex.I * third)
  have normEquality : ‖Complex.I * third‖ = ‖third‖ := by
    simp
  rw [normEquality] at secondBound
  nlinarith

private lemma near_blocks_le {index blockIndex : Type}
    [Fintype index] [DecidableEq index] [Fintype blockIndex]
    (blocks : blockIndex → Finset index)
    (multiplicity : ℕ)
    (hoverlap : ∀ row, (Finset.univ.filter fun block => row ∈ blocks block).card ≤
      multiplicity)
    (matrix : Matrix index index ℂ) :
    nearBlockSq blocks matrix ≤ (multiplicity : ℝ) * hsSq matrix := by
  classical
  have rowNonneg (row : index) : 0 ≤ ∑ column, ‖matrix row column‖ ^ 2 := by
    positivity
  calc
    nearBlockSq blocks matrix ≤
        ∑ block, ∑ row ∈ blocks block, ∑ column, ‖matrix row column‖ ^ 2 := by
      unfold nearBlockSq
      apply Finset.sum_le_sum
      intro block hblock
      apply Finset.sum_le_sum
      intro row hrow
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by
          intro column hcolumn hnot
          positivity)
    _ = ∑ row, ∑ block,
        if row ∈ blocks block then (∑ column, ‖matrix row column‖ ^ 2) else 0 := by
      calc
        _ = ∑ block, ∑ row,
            if row ∈ blocks block then (∑ column, ‖matrix row column‖ ^ 2) else 0 := by
          apply Finset.sum_congr rfl
          intro block hblock
          simp [Finset.sum_ite]
        _ = _ := Finset.sum_comm
    _ = ∑ row,
        ((Finset.univ.filter fun block => row ∈ blocks block).card : ℝ) *
          (∑ column, ‖matrix row column‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro row hrow
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ ∑ row, (multiplicity : ℝ) * (∑ column, ‖matrix row column‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro row hrow
      apply mul_le_mul_of_nonneg_right _ (rowNonneg row)
      exact_mod_cast hoverlap row
    _ = (multiplicity : ℝ) * hsSq matrix := by
      rw [← Finset.mul_sum]
      rfl

private lemma near_sum_subtype {index : Type} [Fintype index]
    (subset : Finset index) (values : index → ℝ) :
    (∑ entry : subset, values entry) = ∑ entry ∈ subset, values entry := by
  classical
  refine Finset.sum_bij (fun entry _ => (entry : index)) ?_ ?_ ?_ ?_
  · intro entry hentry
    exact entry.property
  · intro first hfirst second hsecond hequality
    exact Subtype.ext hequality
  · intro entry hentry
    exact ⟨⟨entry, hentry⟩, Finset.mem_univ _, rfl⟩
  · intro entry hentry
    rfl

private lemma near_double_sum_subtype {index : Type} [Fintype index]
    (subset : Finset index) (values : index → index → ℝ) :
    (∑ row : subset, ∑ column : subset, values row column) =
      ∑ row ∈ subset, ∑ column ∈ subset, values row column := by
  classical
  calc
    (∑ row : subset, ∑ column : subset, values row column) =
        ∑ row : subset, ∑ column ∈ subset, values row column := by
      apply Finset.sum_congr rfl
      intro row hrow
      exact near_sum_subtype subset (fun column => values row column)
    _ = _ :=
      near_sum_subtype subset
        (fun row => ∑ column ∈ subset, values row column)

private lemma near_block_comparison {index : Type} [Fintype index]
    [DecidableEq index] (subset : Finset index)
    (subordinate dominant : Matrix index index ℂ) (scale : ℝ)
    (hminus : ((scale : ℂ) • dominant - subordinate).PosSemidef)
    (hplus : ((scale : ℂ) • dominant + subordinate).PosSemidef) :
    ∑ row ∈ subset, ∑ column ∈ subset, ‖subordinate row column‖ ^ 2 ≤
      scale ^ 2 * ∑ row ∈ subset, ∑ column ∈ subset, ‖dominant row column‖ ^ 2 := by
  classical
  have comparison :=
    prop_5_4_hs_comparison
      (subordinate.submatrix (fun row : subset => (row : index))
        (fun column : subset => (column : index)))
      (((scale : ℂ) • dominant).submatrix (fun row : subset => (row : index))
        (fun column : subset => (column : index)))
      (hminus.submatrix (fun row : subset => (row : index)))
      (hplus.submatrix (fun row : subset => (row : index)))
  change
    (∑ row : subset, ∑ column : subset, ‖subordinate row column‖ ^ 2) ≤
      ∑ row : subset, ∑ column : subset,
        ‖(scale : ℂ) * dominant row column‖ ^ 2 at comparison
  rw [near_double_sum_subtype subset
      (fun row column => ‖subordinate row column‖ ^ 2),
    near_double_sum_subtype subset
      (fun row column => ‖(scale : ℂ) * dominant row column‖ ^ 2)] at comparison
  simpa only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Finset.mul_sum] using comparison

/-- For `|x| ≤ h` the square of `Re f_i(x) = x/(1 + x²)` is at most `2 h² Im f_i(x/h)`. -/
private lemma near_scalar_low_sq (eigenvalue cutoff : ℝ)
    (hcutoff : 0 < cutoff) (hsmall : |eigenvalue| ≤ cutoff) :
    (eigenvalue / (1 + eigenvalue ^ 2)) ^ 2 ≤
      2 * cutoff ^ 2 * (eigenvalue ^ 2 / (cutoff ^ 2 + eigenvalue ^ 2)) := by
  have denominatorSquareGeOne : 1 ≤ (1 + eigenvalue ^ 2) ^ 2 := by
    nlinarith [sq_nonneg eigenvalue, sq_nonneg (eigenvalue ^ 2)]
  have firstBound :
      (eigenvalue / (1 + eigenvalue ^ 2)) ^ 2 ≤ eigenvalue ^ 2 := by
    rw [div_pow]
    apply (div_le_iff₀
      (by positivity : (0 : ℝ) < (1 + eigenvalue ^ 2) ^ 2)).2
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left denominatorSquareGeOne (sq_nonneg eigenvalue)
  have smallSquare : eigenvalue ^ 2 ≤ cutoff ^ 2 := by
    have productNonneg :=
      mul_nonneg (sub_nonneg.mpr hsmall)
        (add_nonneg (le_of_lt hcutoff) (abs_nonneg eigenvalue))
    nlinarith [sq_abs eigenvalue]
  have spectralDenominatorPositive : 0 < cutoff ^ 2 + eigenvalue ^ 2 := by
    positivity
  have secondBound :
      eigenvalue ^ 2 ≤
        2 * cutoff ^ 2 * (eigenvalue ^ 2 / (cutoff ^ 2 + eigenvalue ^ 2)) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ spectralDenominatorPositive).2
    nlinarith only
      [mul_nonneg (sq_nonneg eigenvalue) (sub_nonneg.mpr smallSquare)]
  exact firstBound.trans secondBound

/-- For `|x| ≥ h` the absolute value of `Re f_i(x)` is at most `h⁻¹ Im f_i(x)`. -/
private lemma near_scalar_high_abs (eigenvalue cutoff : ℝ)
    (hcutoff : 0 < cutoff) (hlarge : cutoff ≤ |eigenvalue|) :
    |eigenvalue / (1 + eigenvalue ^ 2)| ≤
      cutoff⁻¹ * (eigenvalue ^ 2 / (1 + eigenvalue ^ 2)) := by
  have squareLower : cutoff * |eigenvalue| ≤ eigenvalue ^ 2 := by
    have productNonneg :=
      mul_nonneg (abs_nonneg eigenvalue) (sub_nonneg.mpr hlarge)
    nlinarith [sq_abs eigenvalue]
  have numeratorBound : |eigenvalue| ≤ cutoff⁻¹ * eigenvalue ^ 2 := by
    calc
      |eigenvalue| = cutoff⁻¹ * (cutoff * |eigenvalue|) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcutoff.ne', one_mul]
      _ ≤ cutoff⁻¹ * eigenvalue ^ 2 :=
        mul_le_mul_of_nonneg_left squareLower (le_of_lt (inv_pos.mpr hcutoff))
  have denominatorPositive : 0 < 1 + eigenvalue ^ 2 := by
    positivity
  calc
    |eigenvalue / (1 + eigenvalue ^ 2)| =
        |eigenvalue| / (1 + eigenvalue ^ 2) := by
      rw [abs_div, abs_of_pos denominatorPositive]
    _ ≤ (cutoff⁻¹ * eigenvalue ^ 2) / (1 + eigenvalue ^ 2) := by
      simpa only [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_right numeratorBound
          (le_of_lt (inv_pos.mpr denominatorPositive))
    _ = cutoff⁻¹ * (eigenvalue ^ 2 / (1 + eigenvalue ^ 2)) := by
      ring

/-- Trace is unchanged by conjugation by a matrix with a left inverse given by its adjoint. -/
private lemma near_trace_conjugation {index : Type} [Fintype index]
    [DecidableEq index] (basis matrix : Matrix index index ℂ)
    (hright : basisᴴ * basis = 1) :
    (basis * matrix * basisᴴ).trace = matrix.trace := by
  rw [Matrix.trace_mul_cycle, hright, Matrix.one_mul]

/-- The squared Hilbert--Schmidt norm of a Hermitian matrix is unchanged by unitary conjugation. -/
private lemma near_hsSq_conjugation {index : Type} [Fintype index]
    [DecidableEq index] (basis matrix : Matrix index index ℂ)
    (hright : basisᴴ * basis = 1) (hhermitian : matrix.IsHermitian) :
    hsSq (basis * matrix * basisᴴ) = hsSq matrix := by
  have conjugateHermitian : (basis * matrix * basisᴴ).IsHermitian := by
    change (basis * matrix * basisᴴ)ᴴ = basis * matrix * basisᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hhermitian.eq, Matrix.mul_assoc]
  have traceEquality :
      ((basis * matrix * basisᴴ) * (basis * matrix * basisᴴ)).trace =
        (matrix * matrix).trace := by
    calc
      _ = (basis * (matrix * matrix) * basisᴴ).trace := by
        congr 1
        calc
          (basis * matrix * basisᴴ) * (basis * matrix * basisᴴ) =
              basis * (matrix * (basisᴴ * basis) * matrix) * basisᴴ := by
            noncomm_ring
          _ = basis * (matrix * matrix) * basisᴴ := by
            rw [hright, Matrix.mul_one]
      _ = _ := near_trace_conjugation basis (matrix * matrix) hright
  rw [boltzmann_trace_sq conjugateHermitian,
    boltzmann_trace_sq hhermitian] at traceEquality
  exact_mod_cast traceEquality

/-- `f_i(U K U⁻¹) = U f_i(K) U⁻¹`, where the inverse of `1 - iK` is given by an equation. -/
private lemma near_cayley_conjugation {index : Type} [Fintype index]
    [DecidableEq index]
    (basis inverseBasis matrix resolvent : Matrix index index ℂ)
    (hleft : basis * inverseBasis = 1)
    (hright : inverseBasis * basis = 1)
    (hresolvent : (1 - Complex.I • matrix) * resolvent = 1) :
    cayley Complex.I (basis * matrix * inverseBasis) =
      basis * (matrix * resolvent) * inverseBasis := by
  have denominatorEquality :
      1 - Complex.I • (basis * matrix * inverseBasis) =
        basis * (1 - Complex.I • matrix) * inverseBasis := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, hleft]
  have inverseEquality :
      (1 - Complex.I • (basis * matrix * inverseBasis))⁻¹ =
        basis * resolvent * inverseBasis := by
    apply Matrix.inv_eq_right_inv
    rw [denominatorEquality]
    calc
      (basis * (1 - Complex.I • matrix) * inverseBasis) *
          (basis * resolvent * inverseBasis) =
          basis * ((1 - Complex.I • matrix) * (inverseBasis * basis) * resolvent) *
            inverseBasis := by
        noncomm_ring
      _ = 1 := by
        rw [hright, Matrix.mul_one, hresolvent, Matrix.mul_one, hleft]
  unfold cayley
  rw [inverseEquality]
  calc
    (basis * matrix * inverseBasis) * (basis * resolvent * inverseBasis) =
        basis * (matrix * (inverseBasis * basis) * resolvent) * inverseBasis := by
      noncomm_ring
    _ = basis * (matrix * resolvent) * inverseBasis := by
      rw [hright, Matrix.mul_one]

/-- For a real diagonal matrix `f_i` is computed entry by entry. -/
private lemma near_cayley_diagonal {index : Type} [Fintype index]
    [DecidableEq index] (eigenvalues : index → ℝ) :
    cayley Complex.I (Matrix.diagonal fun entry => (eigenvalues entry : ℂ)) =
      Matrix.diagonal fun entry =>
        (eigenvalues entry : ℂ) / (1 - Complex.I * (eigenvalues entry : ℂ)) := by
  have denominatorNonzero (entry : index) :
      1 - Complex.I * (eigenvalues entry : ℂ) ≠ 0 := by
    intro hequality
    simpa using congrArg Complex.re hequality
  have denominatorEquality :
      1 - Complex.I • (Matrix.diagonal fun entry => (eigenvalues entry : ℂ)) =
        Matrix.diagonal fun entry =>
          1 - Complex.I * (eigenvalues entry : ℂ) := by
    ext row column
    by_cases hequal : row = column
    · subst column
      simp
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hequal]
  have rightInverse :
      (1 - Complex.I • (Matrix.diagonal fun entry => (eigenvalues entry : ℂ))) *
          (Matrix.diagonal fun entry =>
            (1 - Complex.I * (eigenvalues entry : ℂ))⁻¹) = 1 := by
    rw [denominatorEquality, Matrix.diagonal_mul_diagonal]
    ext row column
    by_cases hequal : row = column
    · subst column
      simp [denominatorNonzero]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hequal]
  unfold cayley
  rw [Matrix.inv_eq_right_inv rightInverse, Matrix.diagonal_mul_diagonal]
  simp only [div_eq_mul_inv]

/-- The matrix `U diag(values) U*`. -/
private noncomputable def nearRealDiagonal {index : Type} [Fintype index]
    [DecidableEq index] (basis : Matrix index index ℂ) (values : index → ℝ) :
    Matrix index index ℂ :=
  basis * (Matrix.diagonal fun entry => (values entry : ℂ)) * basisᴴ

private lemma near_real_diagonal_hermitian {index : Type} [Fintype index]
    [DecidableEq index] (values : index → ℝ) :
    (Matrix.diagonal fun entry => (values entry : ℂ)).IsHermitian := by
  change (Matrix.diagonal fun entry => (values entry : ℂ))ᴴ =
    Matrix.diagonal fun entry => (values entry : ℂ)
  ext row column
  by_cases hequal : row = column
  · subst column
    simp
  · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hequal, Ne.symm hequal]

private lemma near_real_diagonal_add {index : Type} [Fintype index]
    [DecidableEq index] (basis : Matrix index index ℂ) (first second : index → ℝ) :
    nearRealDiagonal basis (fun entry => first entry + second entry) =
      nearRealDiagonal basis first + nearRealDiagonal basis second := by
  have diagonalEquality :
      (Matrix.diagonal fun entry => ((first entry + second entry : ℝ) : ℂ)) =
        (Matrix.diagonal fun entry => (first entry : ℂ)) +
          (Matrix.diagonal fun entry => (second entry : ℂ)) := by
    ext row column
    by_cases hequal : row = column
    · subst column
      simp
    · simp [Matrix.diagonal_apply, hequal]
  unfold nearRealDiagonal
  rw [diagonalEquality, Matrix.mul_add, Matrix.add_mul]

private lemma near_real_diagonal_sub {index : Type} [Fintype index]
    [DecidableEq index] (basis : Matrix index index ℂ) (first second : index → ℝ) :
    nearRealDiagonal basis (fun entry => first entry - second entry) =
      nearRealDiagonal basis first - nearRealDiagonal basis second := by
  have diagonalEquality :
      (Matrix.diagonal fun entry => ((first entry - second entry : ℝ) : ℂ)) =
        (Matrix.diagonal fun entry => (first entry : ℂ)) -
          (Matrix.diagonal fun entry => (second entry : ℂ)) := by
    ext row column
    by_cases hequal : row = column
    · subst column
      simp
    · simp [Matrix.diagonal_apply, hequal]
  unfold nearRealDiagonal
  rw [diagonalEquality, Matrix.mul_sub, Matrix.sub_mul]

private lemma near_real_diagonal_smul {index : Type} [Fintype index]
    [DecidableEq index] (basis : Matrix index index ℂ) (scale : ℝ)
    (values : index → ℝ) :
    nearRealDiagonal basis (fun entry => scale * values entry) =
      (scale : ℂ) • nearRealDiagonal basis values := by
  have diagonalEquality :
      (Matrix.diagonal fun entry => ((scale * values entry : ℝ) : ℂ)) =
        (scale : ℂ) • (Matrix.diagonal fun entry => (values entry : ℂ)) := by
    ext row column
    by_cases hequal : row = column
    · subst column
      simp
    · simp [Matrix.diagonal_apply, hequal]
  unfold nearRealDiagonal
  rw [diagonalEquality, Matrix.mul_smul, Matrix.smul_mul]

private lemma near_real_diagonal_nonneg {index : Type} [Fintype index]
    [DecidableEq index] (basis : Matrix index index ℂ) (values : index → ℝ)
    (hvalues : ∀ entry, 0 ≤ values entry) :
    (nearRealDiagonal basis values).PosSemidef := by
  have diagonalPositive :
      (Matrix.diagonal fun entry => (values entry : ℂ)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro entry
    change (0 : ℂ) ≤ (values entry : ℂ)
    exact_mod_cast hvalues entry
  exact diagonalPositive.mul_mul_conjTranspose_same basis

private lemma near_real_diagonal_hsSq {index : Type} [Fintype index]
    [DecidableEq index] (basis : Matrix index index ℂ) (values : index → ℝ)
    (hright : basisᴴ * basis = 1) :
    hsSq (nearRealDiagonal basis values) = ∑ entry, values entry ^ 2 := by
  calc
    hsSq (nearRealDiagonal basis values) =
        hsSq (Matrix.diagonal fun entry => (values entry : ℂ)) :=
      near_hsSq_conjugation basis
        (Matrix.diagonal fun entry => (values entry : ℂ))
        hright (near_real_diagonal_hermitian values)
    _ = ∑ entry, values entry ^ 2 := by
      unfold hsSq
      apply Finset.sum_congr rfl
      intro row hrow
      calc
        _ = ∑ column, if column = row then values row ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro column hcolumn
          by_cases hequal : column = row
          · subst column
            simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          · simp [Matrix.diagonal_apply, hequal, Ne.symm hequal]
        _ = values row ^ 2 := by
          simp

/-- The real and imaginary parts of the scalar Cayley function. -/
private lemma near_scalar_cayley (eigenvalue : ℝ) :
    (eigenvalue : ℂ) / (1 - Complex.I * (eigenvalue : ℂ)) =
      ((eigenvalue / (1 + eigenvalue ^ 2) : ℝ) : ℂ) +
        Complex.I * ((eigenvalue ^ 2 / (1 + eigenvalue ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.normSq_apply] <;>
    ring

/-- `U diag(values) U*` is Hermitian for every matrix `U`. -/
private lemma near_real_diagonal_isHermitian {index : Type} [Fintype index]
    [DecidableEq index] (basis : Matrix index index ℂ) (values : index → ℝ) :
    (nearRealDiagonal basis values).IsHermitian := by
  have diagonalHermitian := near_real_diagonal_hermitian values
  change
    (basis * (Matrix.diagonal fun entry => (values entry : ℂ)) * basisᴴ)ᴴ =
      basis * (Matrix.diagonal fun entry => (values entry : ℂ)) * basisᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    diagonalHermitian.eq, Matrix.mul_assoc]

/-- `f_i(U diag(x) U*)` for a unitary `U`, with its real and its imaginary part. -/
private lemma near_cayley_real_diagonal {index : Type} [Fintype index]
    [DecidableEq index] (basis : Matrix index index ℂ) (values : index → ℝ)
    (hleft : basis * basisᴴ = 1) (hright : basisᴴ * basis = 1) :
    cayley Complex.I (nearRealDiagonal basis values) =
      nearRealDiagonal basis (fun entry => values entry / (1 + values entry ^ 2)) +
        Complex.I • nearRealDiagonal basis
          (fun entry => values entry ^ 2 / (1 + values entry ^ 2)) := by
  have rightInverse :
      (1 - Complex.I • (Matrix.diagonal fun entry => (values entry : ℂ))) *
        (1 - Complex.I • (Matrix.diagonal fun entry => (values entry : ℂ)))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      (boltzmann_isUnit_det (near_real_diagonal_hermitian values))
  have transport :=
    near_cayley_conjugation basis basisᴴ
      (Matrix.diagonal fun entry => (values entry : ℂ))
      (1 - Complex.I • (Matrix.diagonal fun entry => (values entry : ℂ)))⁻¹
      hleft hright rightInverse
  change
    cayley Complex.I (nearRealDiagonal basis values) =
      basis * cayley Complex.I (Matrix.diagonal fun entry => (values entry : ℂ)) *
        basisᴴ at transport
  have diagonalEquality :
      (Matrix.diagonal fun entry =>
        (values entry : ℂ) / (1 - Complex.I * (values entry : ℂ))) =
      (Matrix.diagonal fun entry =>
        ((values entry / (1 + values entry ^ 2) : ℝ) : ℂ)) +
        Complex.I • (Matrix.diagonal fun entry =>
          ((values entry ^ 2 / (1 + values entry ^ 2) : ℝ) : ℂ)) := by
    ext row column
    by_cases hequal : row = column
    · subst column
      simpa using near_scalar_cayley (values row)
    · simp [Matrix.diagonal_apply, hequal]
  rw [transport, near_cayley_diagonal, diagonalEquality]
  simp only [nearRealDiagonal, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- If `f_i(K) = A + iB` with Hermitian `A` and `B`, then `Im f_i(K) = B`. -/
private lemma near_imaginary_of_decomposition {index : Type} [Fintype index]
    [DecidableEq index] (matrix realPart imaginaryPart : Matrix index index ℂ)
    (hreal : realPart.IsHermitian) (himaginary : imaginaryPart.IsHermitian)
    (hdecomposition : cayley Complex.I matrix = realPart + Complex.I • imaginaryPart) :
    nearImaginary matrix = imaginaryPart := by
  have differenceEquality :
      realPart + Complex.I • imaginaryPart -
          (realPart + star Complex.I • imaginaryPart) =
        (2 * Complex.I) • imaginaryPart := by
    rw [show star Complex.I = -Complex.I by simp]
    module
  unfold nearImaginary
  rw [hdecomposition, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    hreal.eq, himaginary.eq, differenceEquality, smul_smul,
    inv_mul_cancel₀ (by norm_num : (2 * Complex.I : ℂ) ≠ 0), one_smul]

/-- If `U* U = 1`, the trace of `U diag(values) U*` is the sum of the values. -/
private lemma near_real_diagonal_trace {index : Type} [Fintype index]
    [DecidableEq index] (basis : Matrix index index ℂ) (values : index → ℝ)
    (hright : basisᴴ * basis = 1) :
    (nearRealDiagonal basis values).trace = ((∑ entry, values entry : ℝ) : ℂ) := by
  calc
    (nearRealDiagonal basis values).trace =
        (Matrix.diagonal fun entry => (values entry : ℂ)).trace :=
      near_trace_conjugation basis
        (Matrix.diagonal fun entry => (values entry : ℂ)) hright
    _ = ((∑ entry, values entry : ℝ) : ℂ) := by
      simp [Matrix.trace]

/-- `Im tr f_i(K/h) = ∑ x²/(h² + x²)` over the eigenvalues `x` of `K`. -/
private lemma near_scaled_trace {index : Type} [Fintype index]
    [DecidableEq index] (basis : Matrix index index ℂ) (eigenvalues : index → ℝ)
    (hleft : basis * basisᴴ = 1) (hright : basisᴴ * basis = 1)
    (cutoff : ℝ) (hcutoff : 0 < cutoff) :
    (cayley Complex.I
      ((cutoff⁻¹ : ℂ) • nearRealDiagonal basis eigenvalues)).trace.im =
        ∑ entry, eigenvalues entry ^ 2 / (cutoff ^ 2 + eigenvalues entry ^ 2) := by
  have scalingEquality :
      (cutoff⁻¹ : ℂ) • nearRealDiagonal basis eigenvalues =
        nearRealDiagonal basis (fun entry => cutoff⁻¹ * eigenvalues entry) := by
    simpa only [Complex.ofReal_inv] using
      (near_real_diagonal_smul basis cutoff⁻¹ eigenvalues).symm
  rw [scalingEquality,
    near_cayley_real_diagonal basis _ hleft hright,
    Matrix.trace_add, Matrix.trace_smul,
    near_real_diagonal_trace basis _ hright,
    near_real_diagonal_trace basis _ hright]
  simp only [smul_eq_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
  apply Finset.sum_congr rfl
  intro entry hentry
  have denominatorNonzero :
      cutoff ^ 2 + eigenvalues entry ^ 2 ≠ 0 := by
    positivity
  have scaledDenominatorNonzero :
      1 + (cutoff⁻¹ * eigenvalues entry) ^ 2 ≠ 0 := by
    positivity
  field_simp [hcutoff.ne', denominatorNonzero, scaledDenominatorNonzero] <;> ring

/-- One eigenbasis gives the formulas for `f_i(K)`, for `Im f_i(K)` and for `Im tr f_i(K/h)`. -/
private lemma near_spectral_representation {index : Type} [Fintype index]
    [DecidableEq index] (matrix : Matrix index index ℂ)
    (hhermitian : matrix.IsHermitian) (cutoff : ℝ) (hcutoff : 0 < cutoff) :
    ∃ (basis : Matrix index index ℂ) (eigenvalues : index → ℝ),
      basisᴴ * basis = 1 ∧
      cayley Complex.I matrix =
        nearRealDiagonal basis
            (fun entry => eigenvalues entry / (1 + eigenvalues entry ^ 2)) +
          Complex.I • nearRealDiagonal basis
            (fun entry => eigenvalues entry ^ 2 / (1 + eigenvalues entry ^ 2)) ∧
      nearImaginary matrix =
        nearRealDiagonal basis
          (fun entry => eigenvalues entry ^ 2 / (1 + eigenvalues entry ^ 2)) ∧
      (cayley Complex.I ((cutoff⁻¹ : ℂ) • matrix)).trace.im =
        ∑ entry, eigenvalues entry ^ 2 / (cutoff ^ 2 + eigenvalues entry ^ 2) := by
  classical
  let basis : Matrix index index ℂ := hhermitian.eigenvectorUnitary
  let eigenvalues : index → ℝ := hhermitian.eigenvalues
  have rightUnitary : basisᴴ * basis = 1 := by
    change star (hhermitian.eigenvectorUnitary : Matrix index index ℂ) *
      (hhermitian.eigenvectorUnitary : Matrix index index ℂ) = 1
    exact Unitary.coe_star_mul_self _
  have leftUnitary : basis * basisᴴ = 1 := by
    change (hhermitian.eigenvectorUnitary : Matrix index index ℂ) *
      star (hhermitian.eigenvectorUnitary : Matrix index index ℂ) = 1
    exact Unitary.coe_mul_star_self _
  have spectralEquality : matrix = nearRealDiagonal basis eigenvalues := by
    change matrix =
      (hhermitian.eigenvectorUnitary : Matrix index index ℂ) *
        (Matrix.diagonal fun entry => (hhermitian.eigenvalues entry : ℂ)) *
          star (hhermitian.eigenvectorUnitary : Matrix index index ℂ)
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hhermitian.spectral_theorem
  have cayleyEquality :
      cayley Complex.I matrix =
        nearRealDiagonal basis
            (fun entry => eigenvalues entry / (1 + eigenvalues entry ^ 2)) +
          Complex.I • nearRealDiagonal basis
            (fun entry => eigenvalues entry ^ 2 / (1 + eigenvalues entry ^ 2)) := by
    rw [spectralEquality]
    exact near_cayley_real_diagonal basis eigenvalues leftUnitary rightUnitary
  refine ⟨basis, eigenvalues, rightUnitary, cayleyEquality, ?_, ?_⟩
  · exact near_imaginary_of_decomposition matrix
      (nearRealDiagonal basis
        (fun entry => eigenvalues entry / (1 + eigenvalues entry ^ 2)))
      (nearRealDiagonal basis
        (fun entry => eigenvalues entry ^ 2 / (1 + eigenvalues entry ^ 2)))
      (near_real_diagonal_isHermitian basis _)
      (near_real_diagonal_isHermitian basis _) cayleyEquality
  · rw [spectralEquality]
    exact near_scaled_trace basis eigenvalues leftUnitary rightUnitary cutoff hcutoff

/-- The real part of `f_i(K)` is the sum of a part that is small in the Hilbert--Schmidt norm and a
part between `±h⁻¹ Im f_i(K)`. -/
private lemma near_spectral_split {index : Type} [Fintype index]
    [DecidableEq index] (matrix : Matrix index index ℂ)
    (hhermitian : matrix.IsHermitian) (cutoff : ℝ) (hcutoff : 0 < cutoff) :
    ∃ lowPart highPart : Matrix index index ℂ,
      cayley Complex.I matrix =
        lowPart + highPart + Complex.I • nearImaginary matrix ∧
      0 ≤ (cayley Complex.I ((cutoff⁻¹ : ℂ) • matrix)).trace.im ∧
      hsSq lowPart ≤
        2 * cutoff ^ 2 *
          (cayley Complex.I ((cutoff⁻¹ : ℂ) • matrix)).trace.im ∧
      ((((cutoff⁻¹ : ℝ) : ℂ) • nearImaginary matrix) - highPart).PosSemidef ∧
      ((((cutoff⁻¹ : ℝ) : ℂ) • nearImaginary matrix) + highPart).PosSemidef := by
  classical
  obtain ⟨basis, eigenvalues, hright, hcayley, himaginary, htrace⟩ :=
    near_spectral_representation matrix hhermitian cutoff hcutoff
  let realValues : index → ℝ :=
    fun entry => eigenvalues entry / (1 + eigenvalues entry ^ 2)
  let imaginaryValues : index → ℝ :=
    fun entry => eigenvalues entry ^ 2 / (1 + eigenvalues entry ^ 2)
  let lowValues : index → ℝ :=
    fun entry => if |eigenvalues entry| ≤ cutoff then realValues entry else 0
  let highValues : index → ℝ :=
    fun entry => if |eigenvalues entry| ≤ cutoff then 0 else realValues entry
  have cayleyEquality :
      cayley Complex.I matrix =
        nearRealDiagonal basis realValues +
          Complex.I • nearRealDiagonal basis imaginaryValues := hcayley
  have imaginaryEquality :
      nearImaginary matrix = nearRealDiagonal basis imaginaryValues := himaginary
  have valuesSplit :
      (fun entry => lowValues entry + highValues entry) = realValues := by
    funext entry
    by_cases hsmall : |eigenvalues entry| ≤ cutoff
    · simp [lowValues, highValues, hsmall]
    · simp [lowValues, highValues, hsmall]
  have realSplit :
      nearRealDiagonal basis realValues =
        nearRealDiagonal basis lowValues + nearRealDiagonal basis highValues := by
    have additionEquality := near_real_diagonal_add basis lowValues highValues
    rw [valuesSplit] at additionEquality
    exact additionEquality
  have imaginaryNonnegative (entry : index) : 0 ≤ imaginaryValues entry := by
    dsimp [imaginaryValues]
    exact div_nonneg (sq_nonneg _) (by positivity)
  have highAbsoluteBound (entry : index) :
      |highValues entry| ≤ cutoff⁻¹ * imaginaryValues entry := by
    by_cases hsmall : |eigenvalues entry| ≤ cutoff
    · simpa only [highValues, if_pos hsmall, abs_zero] using
        mul_nonneg (le_of_lt (inv_pos.mpr hcutoff)) (imaginaryNonnegative entry)
    · have hlarge : cutoff ≤ |eigenvalues entry| :=
        le_of_lt (lt_of_not_ge hsmall)
      simpa only [highValues, if_neg hsmall, realValues, imaginaryValues] using
        near_scalar_high_abs (eigenvalues entry) cutoff hcutoff hlarge
  refine ⟨nearRealDiagonal basis lowValues, nearRealDiagonal basis highValues,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [cayleyEquality, realSplit, imaginaryEquality]
  · rw [htrace]
    apply Finset.sum_nonneg
    intro entry hentry
    exact div_nonneg (sq_nonneg _) (by positivity)
  · rw [near_real_diagonal_hsSq basis lowValues hright, htrace, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro entry hentry
    by_cases hsmall : |eigenvalues entry| ≤ cutoff
    · simpa only [lowValues, if_pos hsmall, realValues] using
        near_scalar_low_sq (eigenvalues entry) cutoff hcutoff hsmall
    · have boundNonnegative :
          0 ≤ 2 * cutoff ^ 2 *
            (eigenvalues entry ^ 2 / (cutoff ^ 2 + eigenvalues entry ^ 2)) := by
        positivity
      simpa [lowValues, hsmall] using boundNonnegative
  · rw [imaginaryEquality, ← near_real_diagonal_smul, ← near_real_diagonal_sub]
    apply near_real_diagonal_nonneg
    intro entry
    exact sub_nonneg.mpr ((le_abs_self (highValues entry)).trans
      (highAbsoluteBound entry))
  · rw [imaginaryEquality, ← near_real_diagonal_smul, ← near_real_diagonal_add]
    apply near_real_diagonal_nonneg
    intro entry
    have absoluteBound := highAbsoluteBound entry
    have lowerBound := neg_abs_le (highValues entry)
    linarith

/-- Blocks `Q b` that overlap at most `M` times: the entries of `f_i(K)` in the blocks are bounded by
the trace of `Im f_i(K/h)` and by the imaginary part of `f_i(K)` in the same blocks. -/
theorem near_split {n β : Type} [Fintype n] [DecidableEq n] [Fintype β]
    (K : Matrix n n ℂ) (hK : K.IsHermitian) (h : ℝ) (hh : 0 < h) (hh1 : h < 1)
    (Q : β → Finset n) (M : ℕ) (hM : ∀ i, (Finset.univ.filter fun b => i ∈ Q b).card ≤ M) :
    ∑ b, ∑ i ∈ Q b, ∑ j ∈ Q b, ‖(cayley Complex.I K) i j‖ ^ 2 ≤
      16 * M * h ^ 2 * (cayley Complex.I ((h⁻¹ : ℂ) • K)).trace.im +
        16 * h⁻¹ ^ 2 * ∑ b, ∑ i ∈ Q b, ∑ j ∈ Q b,
          ‖((2 * Complex.I)⁻¹ • (cayley Complex.I K - (cayley Complex.I K)ᴴ)) i j‖ ^ 2 := by
  classical
  obtain ⟨lowPart, highPart, hdecomposition, htrace, hlow, hminus, hplus⟩ :=
    near_spectral_split K hK h hh
  have lowBound :
      nearBlockSq Q lowPart ≤
        (M : ℝ) *
          (2 * h ^ 2 * (cayley Complex.I ((h⁻¹ : ℂ) • K)).trace.im) :=
    (near_blocks_le Q M (by
      intro row
      convert hM row using 1 <;> congr 1 <;> congr 1 <;> ext block <;> simp) lowPart).trans
      (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg M))
  have highBound :
      nearBlockSq Q highPart ≤ h⁻¹ ^ 2 * nearBlockSq Q (nearImaginary K) := by
    unfold nearBlockSq
    calc
      _ ≤ ∑ block, h⁻¹ ^ 2 *
          (∑ row ∈ Q block, ∑ column ∈ Q block,
            ‖nearImaginary K row column‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro block hblock
        exact near_block_comparison (Q block) highPart (nearImaginary K)
          h⁻¹ hminus hplus
      _ = _ := by
        rw [Finset.mul_sum]
  have totalBound :
      nearBlockSq Q (cayley Complex.I K) ≤
        4 * nearBlockSq Q lowPart + 4 * nearBlockSq Q highPart +
          2 * nearBlockSq Q (nearImaginary K) := by
    calc
      _ ≤ ∑ block, ∑ row ∈ Q block, ∑ column ∈ Q block,
          (4 * ‖lowPart row column‖ ^ 2 +
            4 * ‖highPart row column‖ ^ 2 +
            2 * ‖nearImaginary K row column‖ ^ 2) := by
        unfold nearBlockSq
        apply Finset.sum_le_sum
        intro block hblock
        apply Finset.sum_le_sum
        intro row hrow
        apply Finset.sum_le_sum
        intro column hcolumn
        have entryEquality :
            (cayley Complex.I K) row column =
              lowPart row column + highPart row column +
                Complex.I * nearImaginary K row column :=
          congrArg (fun matrix : Matrix n n ℂ => matrix row column) hdecomposition
        rw [entryEquality]
        exact near_norm_split_sq (lowPart row column) (highPart row column)
          (nearImaginary K row column)
      _ = _ := by
        simp only [nearBlockSq, Finset.sum_add_distrib, Finset.mul_sum]
  have inverseGeOne : 1 ≤ h⁻¹ := by
    have productNonneg : 0 ≤ (1 - h) * h⁻¹ :=
      mul_nonneg (by linarith) (le_of_lt (inv_pos.mpr hh))
    have cancellation : h * h⁻¹ = 1 := mul_inv_cancel₀ hh.ne'
    nlinarith
  have coefficientBound : 4 * h⁻¹ ^ 2 + 2 ≤ 16 * h⁻¹ ^ 2 := by
    nlinarith [sq_nonneg (h⁻¹ - 1)]
  have scaledCoefficientBound :
      (4 * h⁻¹ ^ 2 + 2) * nearBlockSq Q (nearImaginary K) ≤
        (16 * h⁻¹ ^ 2) * nearBlockSq Q (nearImaginary K) :=
    mul_le_mul_of_nonneg_right coefficientBound
      (near_blockSq_nonneg Q (nearImaginary K))
  have lowNonneg :
      0 ≤ (M : ℝ) * h ^ 2 *
        (cayley Complex.I ((h⁻¹ : ℂ) • K)).trace.im := by
    positivity
  change nearBlockSq Q (cayley Complex.I K) ≤
    16 * M * h ^ 2 * (cayley Complex.I ((h⁻¹ : ℂ) • K)).trace.im +
      16 * h⁻¹ ^ 2 * nearBlockSq Q (nearImaginary K)
  calc
    _ ≤ 4 * nearBlockSq Q lowPart + 4 * nearBlockSq Q highPart +
        2 * nearBlockSq Q (nearImaginary K) := totalBound
    _ ≤ 4 * ((M : ℝ) *
          (2 * h ^ 2 * (cayley Complex.I ((h⁻¹ : ℂ) • K)).trace.im)) +
        4 * (h⁻¹ ^ 2 * nearBlockSq Q (nearImaginary K)) +
        2 * nearBlockSq Q (nearImaginary K) := by
      nlinarith [lowBound, highBound]
    _ ≤ _ := by
      nlinarith only [scaledCoefficientBound, lowNonneg]

end AndersonDiffusion.Fixed
