-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.Damped
public import QuantumEscape.H1Physical_v001

/-!
# Proposition 2.3: the damped resolvent and the true resolvent

For a complex damping `ζ` the resolvent at `E + ηζ` is compared with the damped resolvent of the
active sites. The real part of `ζ` is removed by the map `w ↦ w / (1 - w Re ζ)`, so the only loss is
the spectral weight of the other sites at the height `η Im ζ` and the change of the damping. The
statement is for one potential, without the mean over the disorder in (2.12).
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open Matrix
open scoped Matrix.Norms.L2Operator

/-- For a Hermitian matrix `M`, `y = M x` and a diagonal damping `D` with imaginary parts at least `b`, the
number `y* (x - D y)` has imaginary part at most `-b |y|²`. -/
private lemma damping_energy {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ) (hermitian_proof : baseMatrix.IsHermitian)
    (damping : indexType → ℂ) (lowerBound : ℝ) (damping_lower : ∀ site, lowerBound ≤ (damping site).im)
    (vector : indexType → ℂ) :
    lowerBound * ∑ site, ‖(baseMatrix *ᵥ vector) site‖ ^ 2 ≤
      -(star (baseMatrix *ᵥ vector) ⬝ᵥ ((1 - diagonal damping * baseMatrix) *ᵥ vector)).im := by
  have real_part : (star (baseMatrix *ᵥ vector) ⬝ᵥ vector).im = 0 := by
    have flipped : star (star (baseMatrix *ᵥ vector) ⬝ᵥ vector) = star (baseMatrix *ᵥ vector) ⬝ᵥ vector := by
      calc star (star (baseMatrix *ᵥ vector) ⬝ᵥ vector) = star vector ⬝ᵥ (baseMatrix *ᵥ vector) := (star_dotProduct _ _).symm
        _ = (star vector ᵥ* baseMatrix) ⬝ᵥ vector := dotProduct_mulVec _ _ _
        _ = star (baseMatrix *ᵥ vector) ⬝ᵥ vector := by rw [star_mulVec, hermitian_proof.eq]
    have := congrArg Complex.im flipped
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  have split : (1 - diagonal damping * baseMatrix) *ᵥ vector =
      vector - fun site => damping site * (baseMatrix *ᵥ vector) site := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec]
    congr 1
    funext site
    rw [mulVec_diagonal]
  rw [split, dotProduct_sub, Complex.sub_im, real_part, zero_sub, neg_neg, dotProduct, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun site _ => ?_
  have pointwise : (star (baseMatrix *ᵥ vector) site * (damping site * (baseMatrix *ᵥ vector) site)).im =
      (damping site).im * ‖(baseMatrix *ᵥ vector) site‖ ^ 2 := by
    rw [mul_left_comm, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rw [pointwise]
  exact mul_le_mul_of_nonneg_right (damping_lower site) (sq_nonneg _)

private lemma damping_unit {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ) (hermitian_proof : baseMatrix.IsHermitian)
    (damping : indexType → ℂ) (lowerBound : ℝ) (lower_positive : 0 < lowerBound)
    (damping_lower : ∀ site, lowerBound ≤ (damping site).im) :
    IsUnit (1 - diagonal damping * baseMatrix) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro first second equal
  have kernel : (1 - diagonal damping * baseMatrix) *ᵥ (first - second) = 0 := by
    rw [mulVec_sub, sub_eq_zero]
    exact equal
  have energy := damping_energy baseMatrix hermitian_proof damping lowerBound damping_lower (first - second)
  rw [kernel, dotProduct_zero, Complex.zero_im, neg_zero] at energy
  have nonnegative : 0 ≤ ∑ site, ‖(baseMatrix *ᵥ (first - second)) site‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have zero_sum : ∑ site, ‖(baseMatrix *ᵥ (first - second)) site‖ ^ 2 = 0 := by nlinarith
  have image_zero : baseMatrix *ᵥ (first - second) = 0 := by
    funext site
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 zero_sum site (Finset.mem_univ _)
    simpa using this
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, image_zero, mulVec_zero, sub_zero, sub_eq_zero] at kernel
  exact kernel

private lemma smul_eq_diagonal_mul {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ) (parameter : ℂ) :
    parameter • baseMatrix = diagonal (fun _ : indexType => parameter) * baseMatrix := by
  ext row column
  simp [diagonal_mul]

private lemma cayley_norm_le {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ) (hermitian_proof : baseMatrix.IsHermitian)
    (parameter : ℂ) (lowerBound : ℝ) (lower_positive : 0 < lowerBound) (imaginary_lower : lowerBound ≤ parameter.im) :
    ‖cayley parameter baseMatrix‖ ≤ 1 / lowerBound := by
  have unit : IsUnit (1 - parameter • baseMatrix) := by
    rw [smul_eq_diagonal_mul]
    exact damping_unit baseMatrix hermitian_proof _ lowerBound lower_positive fun _ => imaginary_lower
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun vector => ?_
  set source : indexType → ℂ := (1 - parameter • baseMatrix)⁻¹ *ᵥ vector.ofLp with source_def
  have image : cayley parameter baseMatrix *ᵥ vector.ofLp = baseMatrix *ᵥ source := by
    rw [cayley, ← mulVec_mulVec]
  have back : (1 - diagonal (fun _ : indexType => parameter) * baseMatrix) *ᵥ source = vector.ofLp := by
    rw [← smul_eq_diagonal_mul, source_def, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 unit), one_mulVec]
  have energy := damping_energy baseMatrix hermitian_proof (fun _ => parameter) lowerBound (fun _ => imaginary_lower) source
  rw [back] at energy
  have shape : (Matrix.toEuclideanCLM (n := indexType) (𝕜 := ℂ) (cayley parameter baseMatrix)) vector =
      WithLp.toLp 2 (baseMatrix *ᵥ source) := by
    apply WithLp.ofLp_injective
    rw [← image]
    rfl
  have squared : ‖WithLp.toLp 2 (baseMatrix *ᵥ source)‖ ^ 2 = ∑ site, ‖(baseMatrix *ᵥ source) site‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have pairing : -(star (baseMatrix *ᵥ source) ⬝ᵥ vector.ofLp).im ≤ ‖WithLp.toLp 2 (baseMatrix *ᵥ source)‖ * ‖vector‖ := by
    have bound := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 (baseMatrix *ᵥ source)) vector
    have same : inner ℂ (WithLp.toLp 2 (baseMatrix *ᵥ source)) vector = star (baseMatrix *ᵥ source) ⬝ᵥ vector.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [same] at bound
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans bound)
  rw [← squared] at energy
  have combined : lowerBound * ‖WithLp.toLp 2 (baseMatrix *ᵥ source)‖ ≤ ‖vector‖ := by
    rcases (norm_nonneg (WithLp.toLp 2 (baseMatrix *ᵥ source))).eq_or_lt with zero | positive
    · rw [← zero, mul_zero]
      exact norm_nonneg _
    · refine le_of_mul_le_mul_right ?_ positive
      nlinarith
  change ‖(Matrix.toEuclideanCLM (n := indexType) (𝕜 := ℂ) (cayley parameter baseMatrix)) vector‖ ≤ _
  rw [shape, div_mul_eq_mul_div, one_mul, le_div_iff₀ lower_positive]
  linarith

/-- `f_ζ(K) = f_{Re ζ}(f_{i Im ζ}(K))` for a Hermitian `K` and `Im ζ > 0`, where `1 - Re ζ f_{i Im ζ}(K)` is
invertible with a bounded inverse. -/
private lemma cayley_real_shift {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ) (hermitian_proof : baseMatrix.IsHermitian)
    (parameter : ℂ) (imaginary_positive : 0 < parameter.im) :
    IsUnit (1 - (parameter.re : ℂ) • cayley ((parameter.im : ℂ) * Complex.I) baseMatrix) ∧
      ‖(1 - (parameter.re : ℂ) • cayley ((parameter.im : ℂ) * Complex.I) baseMatrix)⁻¹‖ ≤
        1 + |parameter.re| / parameter.im ∧
      cayley (parameter.re : ℂ) (cayley ((parameter.im : ℂ) * Complex.I) baseMatrix) = cayley parameter baseMatrix := by
  have unit_of (value : ℂ) (positive : 0 < value.im) : IsUnit (1 - value • baseMatrix) := by
    rw [smul_eq_diagonal_mul]
    exact damping_unit baseMatrix hermitian_proof _ value.im positive fun _ => le_rfl
  have axis_im : ((parameter.im : ℂ) * Complex.I).im = parameter.im := by simp
  have axis_unit := unit_of ((parameter.im : ℂ) * Complex.I) (by rw [axis_im]; exact imaginary_positive)
  have full_unit := unit_of parameter imaginary_positive
  have axis_det := (isUnit_iff_isUnit_det _).1 axis_unit
  have full_det := (isUnit_iff_isUnit_det _).1 full_unit
  set axisDenominator := 1 - ((parameter.im : ℂ) * Complex.I) • baseMatrix with axis_def
  set fullDenominator := 1 - parameter • baseMatrix with full_def
  have quotient : 1 - (parameter.re : ℂ) • cayley ((parameter.im : ℂ) * Complex.I) baseMatrix =
      fullDenominator * axisDenominator⁻¹ := by
    have numerator : fullDenominator = axisDenominator - (parameter.re : ℂ) • baseMatrix := by
      rw [axis_def, full_def, sub_sub, ← add_smul]
      congr 2
      rw [add_comm]
      exact (Complex.re_add_im parameter).symm
    rw [numerator, sub_mul, mul_nonsing_inv _ axis_det, cayley, smul_mul_assoc]
  have inverse_form : (1 - (parameter.re : ℂ) • cayley ((parameter.im : ℂ) * Complex.I) baseMatrix)⁻¹ =
      axisDenominator * fullDenominator⁻¹ := by
    rw [quotient, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ axis_det]
  refine ⟨?_, ?_, ?_⟩
  · rw [quotient]
    exact full_unit.mul (isUnit_nonsing_inv_iff.2 axis_unit)
  · have expanded : axisDenominator * fullDenominator⁻¹ = 1 + (parameter.re : ℂ) • cayley parameter baseMatrix := by
      have numerator : axisDenominator = fullDenominator + (parameter.re : ℂ) • baseMatrix := by
        rw [axis_def, full_def, sub_add, ← sub_smul]
        congr 2
        nth_rewrite 2 [← Complex.re_add_im parameter]
        ring
      rw [numerator, add_mul, mul_nonsing_inv _ full_det, cayley, smul_mul_assoc]
    rw [inverse_form, expanded]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rcases isEmpty_or_nonempty indexType with empty | nonempty
      · rw [Subsingleton.elim (1 : Matrix indexType indexType ℂ) 0, norm_zero]
        exact zero_le_one
      · exact norm_one.le
    · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (cayley_norm_le baseMatrix hermitian_proof parameter _ imaginary_positive le_rfl) (abs_nonneg _)
  · rw [cayley, inverse_form, cayley, cayley, Matrix.mul_assoc, ← Matrix.mul_assoc _ axisDenominator,
      nonsing_inv_mul _ axis_det, Matrix.one_mul]

private lemma extendZero_mul {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (activeSites : Finset indexType) (first : Matrix activeSites activeSites ℂ) (whole : Matrix indexType indexType ℂ) :
    extendZero activeSites first * (IV.Compression.mask activeSites * whole * IV.Compression.mask activeSites) =
      extendZero activeSites (first * whole.submatrix Subtype.val Subtype.val) := by
  classical
  have entry (row column : indexType) : (IV.Compression.mask activeSites * whole * IV.Compression.mask activeSites) row column =
      if row ∈ activeSites ∧ column ∈ activeSites then whole row column else 0 := by
    by_cases row_mem : row ∈ activeSites <;> by_cases column_mem : column ∈ activeSites <;>
      simp [IV.Compression.mask, mul_diagonal, diagonal_mul, row_mem, column_mem]
  ext row column
  rw [mul_apply]
  simp_rw [entry]
  by_cases row_mem : row ∈ activeSites
  · by_cases column_mem : column ∈ activeSites
    · have right : extendZero activeSites (first * whole.submatrix Subtype.val Subtype.val) row column =
          ∑ middle : activeSites, first ⟨row, row_mem⟩ middle * whole middle column := by
        simp [extendZero, row_mem, column_mem, mul_apply]
      rw [right, Finset.univ_eq_attach, ← Finset.sum_subset (Finset.subset_univ activeSites) (fun middle _ outside => by simp [outside]),
        ← Finset.sum_attach activeSites]
      refine Finset.sum_congr rfl fun middle _ => ?_
      simp [extendZero, row_mem, column_mem]
    · simp [extendZero, column_mem]
  · simp [extendZero, row_mem]

/-- `f_ζ` of a compression, extended by zero, is `f_ζ` of the masked matrix. -/
private lemma extendZero_cayley {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (activeSites : Finset indexType) (whole : Matrix indexType indexType ℂ) (hermitian_proof : whole.IsHermitian)
    (parameter : ℂ) (imaginary_positive : 0 < parameter.im) :
    extendZero activeSites (cayley parameter (whole.submatrix Subtype.val Subtype.val)) =
      cayley parameter (IV.Compression.mask activeSites * whole * IV.Compression.mask activeSites) := by
  classical
  set small : Matrix activeSites activeSites ℂ := whole.submatrix Subtype.val Subtype.val with small_def
  set masked := IV.Compression.mask activeSites * whole * IV.Compression.mask activeSites with masked_def
  have small_hermitian : small.IsHermitian := hermitian_proof.submatrix _
  have mask_hermitian := (IV.Compression.mask_rules activeSites).1
  have masked_hermitian : masked.IsHermitian := by
    rw [masked_def, Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, mask_hermitian.eq, hermitian_proof.eq,
      Matrix.mul_assoc]
  have small_unit : IsUnit (1 - parameter • small) := by
    rw [smul_eq_diagonal_mul]
    exact damping_unit small small_hermitian _ parameter.im imaginary_positive fun _ => le_rfl
  have masked_unit : IsUnit (1 - parameter • masked) := by
    rw [smul_eq_diagonal_mul]
    exact damping_unit masked masked_hermitian _ parameter.im imaginary_positive fun _ => le_rfl
  have small_det := (isUnit_iff_isUnit_det _).1 small_unit
  have masked_det := (isUnit_iff_isUnit_det _).1 masked_unit
  have product : extendZero activeSites (cayley parameter small) * (1 - parameter • masked) = masked := by
    have linear : extendZero activeSites (cayley parameter small) - parameter • extendZero activeSites (cayley parameter small * small) =
        extendZero activeSites (cayley parameter small * (1 - parameter • small)) := by
      rw [mul_sub, mul_one, mul_smul_comm]
      ext row column
      by_cases both : row ∈ activeSites ∧ column ∈ activeSites <;> simp [extendZero, both]
    rw [mul_sub, mul_one, mul_smul_comm, masked_def, extendZero_mul, linear, cayley, Matrix.mul_assoc,
      nonsing_inv_mul _ small_det, Matrix.mul_one]
    ext row column
    by_cases row_mem : row ∈ activeSites <;> by_cases column_mem : column ∈ activeSites <;>
      simp [IV.Compression.mask, extendZero, mul_diagonal, diagonal_mul, row_mem, column_mem, small_def]
  calc extendZero activeSites (cayley parameter small)
      = extendZero activeSites (cayley parameter small) * (1 - parameter • masked) * (1 - parameter • masked)⁻¹ := by
        rw [Matrix.mul_assoc, mul_nonsing_inv _ masked_det, Matrix.mul_one]
    _ = _ := by rw [product]; rfl

/-- `s (K - sζ)⁻¹ = f_ζ(s K⁻¹)` for an invertible `K`. -/
private lemma resolvent_eq_cayley {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (whole : Matrix indexType indexType ℂ) (unit_proof : IsUnit whole) (scale : ℝ) (parameter : ℂ) :
    (scale : ℂ) • (whole - ((scale : ℂ) * parameter) • (1 : Matrix indexType indexType ℂ))⁻¹ =
      cayley parameter ((scale : ℂ) • whole⁻¹) := by
  have whole_det := (isUnit_iff_isUnit_det _).1 unit_proof
  have factor : whole - ((scale : ℂ) * parameter) • (1 : Matrix indexType indexType ℂ) =
      (1 - parameter • ((scale : ℂ) • whole⁻¹)) * whole := by
    rw [sub_mul, one_mul, smul_mul_assoc, smul_mul_assoc, nonsing_inv_mul _ whole_det, smul_smul, mul_comm parameter]
  rw [factor, Matrix.mul_inv_rev, cayley, smul_mul_assoc]

private lemma hsSq_nonnegative
    {rowType columnType : Type*} [Fintype rowType] [Fintype columnType]
    (matrix : Matrix rowType columnType ℂ) :
    0 ≤ hsSq matrix := by
  unfold hsSq
  exact Finset.sum_nonneg fun rowIndex _ =>
    Finset.sum_nonneg fun columnIndex _ => sq_nonneg _

private lemma hsSq_real_smul
    {rowType columnType : Type*} [Fintype rowType] [Fintype columnType]
    (scale : ℝ) (matrix : Matrix rowType columnType ℂ) :
    hsSq ((scale : ℂ) • matrix) = scale ^ 2 * hsSq matrix := by
  unfold hsSq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro rowIndex _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro columnIndex _
  change ‖(scale : ℂ) * matrix rowIndex columnIndex‖ ^ 2 =
    scale ^ 2 * ‖matrix rowIndex columnIndex‖ ^ 2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma hsSq_eq_physical_hs
    {indexType : Type} [Fintype indexType]
    (matrix : Matrix indexType indexType ℂ) :
    hsSq matrix = IV.Compression.hs matrix := by
  unfold hsSq IV.Compression.hs
  exact Finset.sum_comm

private lemma hsSq_add_control
    {rowType columnType : Type*} [Fintype rowType] [Fintype columnType]
    (firstMatrix secondMatrix : Matrix rowType columnType ℂ) :
    hsSq (firstMatrix + secondMatrix) ≤
      2 * hsSq firstMatrix + 2 * hsSq secondMatrix := by
  calc
    hsSq (firstMatrix + secondMatrix) ≤
        ∑ rowIndex, ∑ columnIndex,
          (2 * ‖firstMatrix rowIndex columnIndex‖ ^ 2 +
            2 * ‖secondMatrix rowIndex columnIndex‖ ^ 2) := by
      unfold hsSq
      apply Finset.sum_le_sum
      intro rowIndex _
      apply Finset.sum_le_sum
      intro columnIndex _
      change
        ‖firstMatrix rowIndex columnIndex + secondMatrix rowIndex columnIndex‖ ^ 2 ≤
          2 * ‖firstMatrix rowIndex columnIndex‖ ^ 2 +
            2 * ‖secondMatrix rowIndex columnIndex‖ ^ 2
      have squared_triangle :
          ‖firstMatrix rowIndex columnIndex + secondMatrix rowIndex columnIndex‖ ^ 2 ≤
            (‖firstMatrix rowIndex columnIndex‖ +
              ‖secondMatrix rowIndex columnIndex‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (firstMatrix rowIndex columnIndex)
            (secondMatrix rowIndex columnIndex)) 2
      nlinarith only [squared_triangle,
        sq_nonneg
          (‖firstMatrix rowIndex columnIndex‖ -
            ‖secondMatrix rowIndex columnIndex‖)]
    _ = 2 * hsSq firstMatrix + 2 * hsSq secondMatrix := by
      simp only [hsSq, Finset.sum_add_distrib, Finset.mul_sum]

/-- `‖X M‖²_HS ≤ ‖X‖² ‖M‖²_HS`. -/
private lemma hsSq_left_mul_control
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (leftMatrix rightMatrix : Matrix indexType indexType ℂ) :
    hsSq (leftMatrix * rightMatrix) ≤
      ‖leftMatrix‖ ^ 2 * hsSq rightMatrix := by
  have norm_square (vector : indexType → ℂ) :
      ‖(WithLp.toLp 2 vector : EuclideanSpace ℂ indexType)‖ ^ 2 =
        ∑ rowIndex, ‖vector rowIndex‖ ^ 2 := by
    first
    | simpa only using
        (EuclideanSpace.norm_sq_eq
          (WithLp.toLp 2 vector : EuclideanSpace ℂ indexType))
    | simpa only using
        (PiLp.norm_sq_eq_of_L2
          (WithLp.toLp 2 vector : EuclideanSpace ℂ indexType))
    | rw [EuclideanSpace.norm_eq]
      exact Real.sq_sqrt
        (Finset.sum_nonneg fun rowIndex _ => sq_nonneg _)
  have column_bound (columnIndex : indexType) :
      (∑ rowIndex, ‖(leftMatrix * rightMatrix) rowIndex columnIndex‖ ^ 2) ≤
        ‖leftMatrix‖ ^ 2 *
          ∑ rowIndex, ‖rightMatrix rowIndex columnIndex‖ ^ 2 := by
    let columnVector : EuclideanSpace ℂ indexType :=
      WithLp.toLp 2 (fun rowIndex => rightMatrix rowIndex columnIndex)
    have column_image :
        toEuclideanCLM (n := indexType) (𝕜 := ℂ) leftMatrix columnVector =
          WithLp.toLp 2
            (fun rowIndex => (leftMatrix * rightMatrix) rowIndex columnIndex) := by
      change
        toEuclideanCLM (n := indexType) (𝕜 := ℂ) leftMatrix
            (WithLp.toLp 2 (fun rowIndex => rightMatrix rowIndex columnIndex)) =
          _
      rw [toEuclideanCLM_toLp]
      rfl
    have operator_bound :
        ‖toEuclideanCLM (n := indexType) (𝕜 := ℂ) leftMatrix columnVector‖ ≤
          ‖leftMatrix‖ * ‖columnVector‖ := by
      simpa only [cstar_norm_def] using
        (toEuclideanCLM (n := indexType) (𝕜 := ℂ) leftMatrix).le_opNorm
          columnVector
    have squared_bound :=
      pow_le_pow_left₀ (norm_nonneg _) operator_bound 2
    rw [mul_pow, column_image] at squared_bound
    simpa only [columnVector, norm_square] using squared_bound
  calc
    hsSq (leftMatrix * rightMatrix) =
        ∑ columnIndex, ∑ rowIndex,
          ‖(leftMatrix * rightMatrix) rowIndex columnIndex‖ ^ 2 := by
      unfold hsSq
      exact Finset.sum_comm
    _ ≤
        ∑ columnIndex,
          ‖leftMatrix‖ ^ 2 *
            ∑ rowIndex, ‖rightMatrix rowIndex columnIndex‖ ^ 2 :=
      Finset.sum_le_sum fun columnIndex _ => column_bound columnIndex
    _ = ‖leftMatrix‖ ^ 2 * hsSq rightMatrix := by
      rw [← Finset.mul_sum]
      unfold hsSq
      congr 1
      exact Finset.sum_comm

private lemma hsSq_conjTranspose
    {indexType : Type} [Fintype indexType]
    (matrix : Matrix indexType indexType ℂ) :
    hsSq matrixᴴ = hsSq matrix := by
  unfold hsSq
  simp only [conjTranspose_apply, norm_star]
  exact Finset.sum_comm

/-- `‖M Y‖²_HS ≤ ‖Y‖² ‖M‖²_HS`. -/
private lemma hsSq_right_mul_control
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (leftMatrix rightMatrix : Matrix indexType indexType ℂ) :
    hsSq (leftMatrix * rightMatrix) ≤
      ‖rightMatrix‖ ^ 2 * hsSq leftMatrix := by
  have adjoint_norm : ‖rightMatrixᴴ‖ = ‖rightMatrix‖ :=
    norm_star rightMatrix
  calc
    hsSq (leftMatrix * rightMatrix) =
        hsSq (rightMatrixᴴ * leftMatrixᴴ) := by
      rw [← conjTranspose_mul, hsSq_conjTranspose]
    _ ≤ ‖rightMatrixᴴ‖ ^ 2 * hsSq leftMatrixᴴ :=
      hsSq_left_mul_control rightMatrixᴴ leftMatrixᴴ
    _ = ‖rightMatrix‖ ^ 2 * hsSq leftMatrix := by
      rw [adjoint_norm, hsSq_conjTranspose]

/-- `‖D M‖²_HS ≤ c² ‖M‖²_HS` for a diagonal matrix `D` with entries of absolute value at most
`c`. -/
private lemma hsSq_diagonal_left_control
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (diagonalEntries : indexType → ℂ)
    (matrix : Matrix indexType indexType ℂ)
    (entryBound : ℝ)
    (entry_bound : ∀ site, ‖diagonalEntries site‖ ≤ entryBound) :
    hsSq (diagonal diagonalEntries * matrix) ≤
      entryBound ^ 2 * hsSq matrix := by
  unfold hsSq
  simp only [diagonal_mul, norm_mul, mul_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro rowIndex _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro columnIndex _
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (entry_bound rowIndex) 2)
    (sq_nonneg _)

private lemma hsSq_left_diagonal_control
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (leftMatrix rightMatrix : Matrix indexType indexType ℂ)
    (diagonalEntries : indexType → ℂ)
    (entryBound : ℝ)
    (entry_bound : ∀ site, ‖diagonalEntries site‖ ≤ entryBound) :
    hsSq (leftMatrix * diagonal diagonalEntries * rightMatrix) ≤
      ‖leftMatrix‖ ^ 2 * (entryBound ^ 2 * hsSq rightMatrix) := by
  calc
    hsSq (leftMatrix * diagonal diagonalEntries * rightMatrix) =
        hsSq (leftMatrix * (diagonal diagonalEntries * rightMatrix)) := by
      rw [mul_assoc]
    _ ≤ ‖leftMatrix‖ ^ 2 * hsSq (diagonal diagonalEntries * rightMatrix) :=
      hsSq_left_mul_control leftMatrix (diagonal diagonalEntries * rightMatrix)
    _ ≤ ‖leftMatrix‖ ^ 2 * (entryBound ^ 2 * hsSq rightMatrix) :=
      mul_le_mul_of_nonneg_left
        (hsSq_diagonal_left_control diagonalEntries rightMatrix entryBound entry_bound)
        (sq_nonneg _)

private lemma extendZero_sub
    {indexType : Type} [DecidableEq indexType]
    (activeSites : Finset indexType)
    (firstMatrix secondMatrix : Matrix activeSites activeSites ℂ) :
    extendZero activeSites (firstMatrix - secondMatrix) =
      extendZero activeSites firstMatrix - extendZero activeSites secondMatrix := by
  ext rowIndex columnIndex
  by_cases both_mem : rowIndex ∈ activeSites ∧ columnIndex ∈ activeSites
  · simp [extendZero, both_mem]
  · simp [extendZero, both_mem]

private lemma hsSq_extendZero
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (activeSites : Finset indexType)
    (matrix : Matrix activeSites activeSites ℂ) :
    hsSq (extendZero activeSites matrix) = hsSq matrix := by
  classical
  have subtype_sum (function : indexType → ℝ) :
      (∑ site : activeSites, function site) =
        ∑ site ∈ activeSites, function site := by
    refine Finset.sum_bij (fun site _ => (site : indexType)) ?_ ?_ ?_ ?_
    · intro site _
      exact site.property
    · intro firstSite _ secondSite _ equal_values
      exact Subtype.ext equal_values
    · intro site site_mem
      exact ⟨⟨site, site_mem⟩, Finset.mem_univ _, rfl⟩
    · intro site _
      rfl
  have restricted_sum :
      hsSq (extendZero activeSites matrix) =
        ∑ rowIndex ∈ activeSites, ∑ columnIndex ∈ activeSites,
          ‖extendZero activeSites matrix rowIndex columnIndex‖ ^ 2 := by
    unfold hsSq
    calc
      (∑ rowIndex, ∑ columnIndex,
          ‖extendZero activeSites matrix rowIndex columnIndex‖ ^ 2) =
          ∑ rowIndex ∈ activeSites, ∑ columnIndex,
            ‖extendZero activeSites matrix rowIndex columnIndex‖ ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ activeSites)
        intro rowIndex _ row_not_mem
        simp [extendZero, row_not_mem]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro rowIndex _
        symm
        apply Finset.sum_subset (Finset.subset_univ activeSites)
        intro columnIndex _ column_not_mem
        simp [extendZero, column_not_mem]
  have subtype_identity :
      (∑ rowIndex : activeSites, ∑ columnIndex : activeSites,
          ‖extendZero activeSites matrix rowIndex columnIndex‖ ^ 2) =
        ∑ rowIndex ∈ activeSites, ∑ columnIndex ∈ activeSites,
          ‖extendZero activeSites matrix rowIndex columnIndex‖ ^ 2 := by
    calc
      (∑ rowIndex : activeSites, ∑ columnIndex : activeSites,
          ‖extendZero activeSites matrix rowIndex columnIndex‖ ^ 2) =
          ∑ rowIndex : activeSites, ∑ columnIndex ∈ activeSites,
            ‖extendZero activeSites matrix rowIndex columnIndex‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro rowIndex _
        exact subtype_sum
          (fun columnIndex =>
            ‖extendZero activeSites matrix rowIndex columnIndex‖ ^ 2)
      _ = _ :=
        subtype_sum
          (fun rowIndex => ∑ columnIndex ∈ activeSites,
            ‖extendZero activeSites matrix rowIndex columnIndex‖ ^ 2)
  rw [restricted_sum, ← subtype_identity]
  simp [hsSq, extendZero]

private lemma matrix_inverse_product_identity
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (firstMatrix secondMatrix : Matrix indexType indexType ℂ)
    (first_unit : IsUnit firstMatrix) (second_unit : IsUnit secondMatrix) :
    firstMatrix⁻¹ - secondMatrix⁻¹ =
      firstMatrix⁻¹ * (secondMatrix - firstMatrix) * secondMatrix⁻¹ := by
  have first_inverse_identity : firstMatrix⁻¹ * firstMatrix = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 first_unit)
  have second_inverse_identity : secondMatrix * secondMatrix⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 second_unit)
  calc
    firstMatrix⁻¹ - secondMatrix⁻¹ =
        firstMatrix⁻¹ * (secondMatrix * secondMatrix⁻¹) -
          (firstMatrix⁻¹ * firstMatrix) * secondMatrix⁻¹ := by
      rw [first_inverse_identity, second_inverse_identity, mul_one, one_mul]
    _ = firstMatrix⁻¹ * (secondMatrix - firstMatrix) * secondMatrix⁻¹ := by
      noncomm_ring

/-- The resolvent identity for the change from a constant damping to a damping that depends on the
site. -/
private lemma cayley_diagonal_variation_identity
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ)
    (damping : indexType → ℂ) (spectralParameter : ℂ)
    (constant_unit : IsUnit (1 - spectralParameter • baseMatrix))
    (variable_unit : IsUnit (1 - diagonal damping * baseMatrix)) :
    cayley spectralParameter baseMatrix -
        baseMatrix * (1 - diagonal damping * baseMatrix)⁻¹ =
      cayley spectralParameter baseMatrix *
        diagonal (fun site => spectralParameter - damping site) *
        (baseMatrix * (1 - diagonal damping * baseMatrix)⁻¹) := by
  have diagonal_identity :
      diagonal (fun site => spectralParameter - damping site) =
        spectralParameter • (1 : Matrix indexType indexType ℂ) -
          diagonal damping := by
    ext rowIndex columnIndex
    by_cases same_index : rowIndex = columnIndex
    · subst columnIndex
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, same_index]
  have denominator_difference :
      (1 - diagonal damping * baseMatrix) -
          (1 - spectralParameter • baseMatrix) =
        diagonal (fun site => spectralParameter - damping site) * baseMatrix := by
    rw [diagonal_identity, sub_mul, smul_mul_assoc, one_mul]
    abel
  unfold cayley
  rw [← mul_sub,
    matrix_inverse_product_identity
      (1 - spectralParameter • baseMatrix)
      (1 - diagonal damping * baseMatrix) constant_unit variable_unit,
    denominator_difference]
  noncomm_ring

/-- If `1 - wK` and `1 - wM` are invertible, `f_w(K) - f_w(M) = (1 - wM)⁻¹ (K - M) (1 - wK)⁻¹`, also if the
two matrices do not commute. -/
private lemma cayley_fractional_difference_identity
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (firstMatrix secondMatrix : Matrix indexType indexType ℂ)
    (shift : ℂ)
    (first_unit : IsUnit (1 - shift • firstMatrix))
    (second_unit : IsUnit (1 - shift • secondMatrix)) :
    cayley shift firstMatrix - cayley shift secondMatrix =
      (1 - shift • secondMatrix)⁻¹ * (firstMatrix - secondMatrix) *
        (1 - shift • firstMatrix)⁻¹ := by
  let firstDenominator : Matrix indexType indexType ℂ :=
    1 - shift • firstMatrix
  let secondDenominator : Matrix indexType indexType ℂ :=
    1 - shift • secondMatrix
  have first_left_inverse : firstDenominator⁻¹ * firstDenominator = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 first_unit)
  have first_right_inverse : firstDenominator * firstDenominator⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 first_unit)
  have second_left_inverse : secondDenominator⁻¹ * secondDenominator = 1 :=
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 second_unit)
  have second_right_inverse : secondDenominator * secondDenominator⁻¹ = 1 :=
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 second_unit)
  have second_commutes :
      secondDenominator * secondMatrix = secondMatrix * secondDenominator := by
    dsimp only [secondDenominator]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  have second_cancellation :
      secondDenominator * (secondMatrix * secondDenominator⁻¹) =
        secondMatrix := by
    rw [← mul_assoc, second_commutes, mul_assoc, second_right_inverse, mul_one]
  have first_reduction :
      secondDenominator * (firstMatrix * firstDenominator⁻¹) *
          firstDenominator =
        secondDenominator * firstMatrix := by
    simp only [mul_assoc, first_left_inverse, mul_one]
  have second_reduction :
      secondDenominator * (secondMatrix * secondDenominator⁻¹) *
          firstDenominator =
        secondMatrix * firstDenominator := by
    rw [second_cancellation]
  have cleared_identity :
      secondDenominator *
          (firstMatrix * firstDenominator⁻¹ -
            secondMatrix * secondDenominator⁻¹) *
          firstDenominator =
        firstMatrix - secondMatrix := by
    calc
      secondDenominator *
          (firstMatrix * firstDenominator⁻¹ -
            secondMatrix * secondDenominator⁻¹) *
          firstDenominator =
          secondDenominator * (firstMatrix * firstDenominator⁻¹) *
              firstDenominator -
            secondDenominator * (secondMatrix * secondDenominator⁻¹) *
              firstDenominator := by
        noncomm_ring
      _ = secondDenominator * firstMatrix -
          secondMatrix * firstDenominator := by
        rw [first_reduction, second_reduction]
      _ = firstMatrix - secondMatrix := by
        dsimp only [firstDenominator, secondDenominator]
        simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        abel
  change
    firstMatrix * firstDenominator⁻¹ -
        secondMatrix * secondDenominator⁻¹ =
      secondDenominator⁻¹ * (firstMatrix - secondMatrix) *
        firstDenominator⁻¹
  calc
    firstMatrix * firstDenominator⁻¹ -
        secondMatrix * secondDenominator⁻¹ =
        (secondDenominator⁻¹ * secondDenominator) *
          (firstMatrix * firstDenominator⁻¹ -
            secondMatrix * secondDenominator⁻¹) *
          (firstDenominator * firstDenominator⁻¹) := by
      rw [second_left_inverse, first_right_inverse, one_mul, mul_one]
    _ =
        secondDenominator⁻¹ *
          (secondDenominator *
            (firstMatrix * firstDenominator⁻¹ -
              secondMatrix * secondDenominator⁻¹) *
            firstDenominator) *
          firstDenominator⁻¹ := by
      noncomm_ring
    _ =
        secondDenominator⁻¹ * (firstMatrix - secondMatrix) *
          firstDenominator⁻¹ := by
      rw [cleared_identity]

/-- If `1 - wK` and `1 - wM` are invertible and their inverses have norm at most `b`, then `‖f_w(K) -
f_w(M)‖²_HS ≤ b⁴ ‖K - M‖²_HS`. -/
private lemma cayley_difference_hsSq_control
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (firstMatrix secondMatrix : Matrix indexType indexType ℂ)
    (shift : ℂ) (inverseBound : ℝ)
    (first_unit : IsUnit (1 - shift • firstMatrix))
    (second_unit : IsUnit (1 - shift • secondMatrix))
    (first_norm : ‖(1 - shift • firstMatrix)⁻¹‖ ≤ inverseBound)
    (second_norm : ‖(1 - shift • secondMatrix)⁻¹‖ ≤ inverseBound) :
    hsSq (cayley shift firstMatrix - cayley shift secondMatrix) ≤
      inverseBound ^ 4 * hsSq (firstMatrix - secondMatrix) := by
  let firstInverse : Matrix indexType indexType ℂ :=
    (1 - shift • firstMatrix)⁻¹
  let secondInverse : Matrix indexType indexType ℂ :=
    (1 - shift • secondMatrix)⁻¹
  have first_square_bound : ‖firstInverse‖ ^ 2 ≤ inverseBound ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) first_norm 2
  have second_square_bound : ‖secondInverse‖ ^ 2 ≤ inverseBound ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) second_norm 2
  have left_bound :
      hsSq (secondInverse * (firstMatrix - secondMatrix)) ≤
        inverseBound ^ 2 * hsSq (firstMatrix - secondMatrix) :=
    (hsSq_left_mul_control secondInverse (firstMatrix - secondMatrix)).trans
      (mul_le_mul_of_nonneg_right second_square_bound
        (hsSq_nonnegative (firstMatrix - secondMatrix)))
  rw [cayley_fractional_difference_identity
    firstMatrix secondMatrix shift first_unit second_unit]
  change
    hsSq (secondInverse * (firstMatrix - secondMatrix) * firstInverse) ≤
      inverseBound ^ 4 * hsSq (firstMatrix - secondMatrix)
  calc
    hsSq (secondInverse * (firstMatrix - secondMatrix) * firstInverse) ≤
        ‖firstInverse‖ ^ 2 *
          hsSq (secondInverse * (firstMatrix - secondMatrix)) :=
      hsSq_right_mul_control
        (secondInverse * (firstMatrix - secondMatrix)) firstInverse
    _ ≤ inverseBound ^ 2 *
        (inverseBound ^ 2 * hsSq (firstMatrix - secondMatrix)) :=
      mul_le_mul first_square_bound left_bound
        (hsSq_nonnegative (secondInverse * (firstMatrix - secondMatrix)))
        (sq_nonneg inverseBound)
    _ = inverseBound ^ 4 * hsSq (firstMatrix - secondMatrix) := by
      ring

/-- The comparison at the purely imaginary damping `iy`, for a Hermitian and invertible `H` and `s, y > 0`:
the squared Hilbert--Schmidt distance of `s (H - isy)⁻¹` and `s K (1 - isyK)⁻¹`, with the compression `K` of
`H⁻¹` to the active sites, is at most `2s/y` times the spectral weight of the other sites at the height `s y`.
-/
private lemma imaginary_axis_comparison
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (hermitianMatrix : Matrix indexType indexType ℂ)
    (hermitian_proof : hermitianMatrix.IsHermitian)
    (unit_proof : IsUnit hermitianMatrix)
    (activeSites : Finset indexType)
    (height scale : ℝ) (height_positive : 0 < height) (scale_positive : 0 < scale) :
    height *
        hsSq
          ((scale : ℂ) •
              (hermitianMatrix -
                (((scale * height : ℝ) : ℂ) * Complex.I) •
                  (1 : Matrix indexType indexType ℂ))⁻¹ -
            (scale : ℂ) •
              IV.Compression.F (scale * height)
                (IV.Compression.mask activeSites * hermitianMatrix⁻¹ *
                  IV.Compression.mask activeSites)) ≤
      2 * scale *
        ∑ site ∈ activeSitesᶜ,
          ((hermitianMatrix -
            (((scale * height : ℝ) : ℂ) * Complex.I) •
              (1 : Matrix indexType indexType ℂ))⁻¹ site site).im := by
  have physical_bound :=
    (IV.Compression.physical hermitianMatrix hermitian_proof unit_proof
      (scale * height) (mul_pos scale_positive height_positive) activeSites
      (fun _ => (1 : ℂ)) (by intro site; simp)).1
  rw [← smul_sub, hsSq_real_smul, hsSq_eq_physical_hs]
  have scaled_bound :=
    mul_le_mul_of_nonneg_left physical_bound (le_of_lt scale_positive)
  nlinarith only [scaled_bound]

/-- Let `H` be Hermitian and invertible, `s > 0` and `Im ζ > 0`. The resolvent and the damped matrix at the
damping `ζ` are the images of those at `i Im ζ` under the map `w ↦ w / (1 - w Re ζ)`, and the inverses that
occur have norm at most `1 + |Re ζ| / Im ζ`. -/
private lemma imaginary_to_complex_exact_input
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (hermitianMatrix : Matrix indexType indexType ℂ)
    (hermitian_proof : hermitianMatrix.IsHermitian)
    (unit_proof : IsUnit hermitianMatrix)
    (activeSites : Finset indexType)
    (spectralParameter : ℂ) (scale : ℝ)
    (scale_positive : 0 < scale)
    (imaginary_positive : 0 < spectralParameter.im) :
    let axisResolvent : Matrix indexType indexType ℂ :=
      (scale : ℂ) •
        (hermitianMatrix -
          (((scale * spectralParameter.im : ℝ) : ℂ) * Complex.I) •
            (1 : Matrix indexType indexType ℂ))⁻¹
    let axisCompressed : Matrix indexType indexType ℂ :=
      (scale : ℂ) •
        IV.Compression.F (scale * spectralParameter.im)
          (IV.Compression.mask activeSites * hermitianMatrix⁻¹ *
            IV.Compression.mask activeSites)
    IsUnit (1 - (spectralParameter.re : ℂ) • axisResolvent) ∧
      IsUnit (1 - (spectralParameter.re : ℂ) • axisCompressed) ∧
      ‖(1 - (spectralParameter.re : ℂ) • axisResolvent)⁻¹‖ ≤
        1 + |spectralParameter.re| / spectralParameter.im ∧
      ‖(1 - (spectralParameter.re : ℂ) • axisCompressed)⁻¹‖ ≤
        1 + |spectralParameter.re| / spectralParameter.im ∧
      (scale : ℂ) •
          (hermitianMatrix -
            ((scale : ℂ) * spectralParameter) •
              (1 : Matrix indexType indexType ℂ))⁻¹ =
        cayley (spectralParameter.re : ℂ) axisResolvent ∧
      extendZero activeSites
          (dampedMatrix hermitianMatrix activeSites
            (fun _ => spectralParameter) scale) =
        cayley (spectralParameter.re : ℂ) axisCompressed := by
  intro axisResolvent axisCompressed
  have scaled_hermitian : ((scale : ℂ) • hermitianMatrix⁻¹).IsHermitian :=
    hermitian_proof.inv.smul (by change star (scale : ℂ) = (scale : ℂ); simp)
  have mask_hermitian := (IV.Compression.mask_rules activeSites).1
  have masked_hermitian : (IV.Compression.mask activeSites * ((scale : ℂ) • hermitianMatrix⁻¹) *
      IV.Compression.mask activeSites).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, mask_hermitian.eq, scaled_hermitian.eq, Matrix.mul_assoc]
  have axis_eq : axisResolvent = cayley ((spectralParameter.im : ℂ) * Complex.I) ((scale : ℂ) • hermitianMatrix⁻¹) := by
    rw [← resolvent_eq_cayley hermitianMatrix unit_proof scale]
    change (scale : ℂ) • (hermitianMatrix - (((scale * spectralParameter.im : ℝ) : ℂ) * Complex.I) • 1)⁻¹ = _
    congr 3
    push_cast
    rw [mul_assoc]
  have compressed_eq : axisCompressed = cayley ((spectralParameter.im : ℂ) * Complex.I)
      (IV.Compression.mask activeSites * ((scale : ℂ) • hermitianMatrix⁻¹) * IV.Compression.mask activeSites) := by
    change (scale : ℂ) • ((IV.Compression.mask activeSites * hermitianMatrix⁻¹ * IV.Compression.mask activeSites) *
      (1 - (((scale * spectralParameter.im : ℝ) : ℂ) * Complex.I) •
        (IV.Compression.mask activeSites * hermitianMatrix⁻¹ * IV.Compression.mask activeSites))⁻¹) = _
    rw [cayley, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul]
    congr 4
    push_cast
    ring_nf
  obtain ⟨axis_unit, axis_norm, axis_shift⟩ := cayley_real_shift _ scaled_hermitian spectralParameter imaginary_positive
  obtain ⟨compressed_unit, compressed_norm, compressed_shift⟩ :=
    cayley_real_shift _ masked_hermitian spectralParameter imaginary_positive
  rw [axis_eq, compressed_eq]
  refine ⟨axis_unit, compressed_unit, axis_norm, compressed_norm, ?_, ?_⟩
  · rw [axis_shift]
    exact resolvent_eq_cayley hermitianMatrix unit_proof scale spectralParameter
  · rw [compressed_shift, ← extendZero_cayley activeSites _ scaled_hermitian spectralParameter imaginary_positive]
    congr 1
    change _ * (1 - diagonal (fun _ : activeSites => spectralParameter) * _)⁻¹ = _
    rw [← smul_eq_diagonal_mul]
    rfl

/-- The same formulas with the bound `1 + P/p` for the inverses, if `Im ζ ≥ p > 0` and `|ζ| ≤ P`. -/
private lemma imaginary_to_complex_analytic_input
    (lowerBound upperBound : ℝ)
    (lower_positive : 0 < lowerBound) (bounds_order : lowerBound ≤ upperBound)
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (hermitianMatrix : Matrix indexType indexType ℂ)
    (hermitian_proof : hermitianMatrix.IsHermitian)
    (unit_proof : IsUnit hermitianMatrix)
    (activeSites : Finset indexType)
    (spectralParameter : ℂ) (scale : ℝ)
    (scale_positive : 0 < scale)
    (imaginary_lower : lowerBound ≤ spectralParameter.im)
    (spectral_norm : ‖spectralParameter‖ ≤ upperBound) :
    let axisResolvent : Matrix indexType indexType ℂ :=
      (scale : ℂ) •
        (hermitianMatrix -
          (((scale * spectralParameter.im : ℝ) : ℂ) * Complex.I) •
            (1 : Matrix indexType indexType ℂ))⁻¹
    let axisCompressed : Matrix indexType indexType ℂ :=
      (scale : ℂ) •
        IV.Compression.F (scale * spectralParameter.im)
          (IV.Compression.mask activeSites * hermitianMatrix⁻¹ *
            IV.Compression.mask activeSites)
    IsUnit (1 - (spectralParameter.re : ℂ) • axisResolvent) ∧
      IsUnit (1 - (spectralParameter.re : ℂ) • axisCompressed) ∧
      ‖(1 - (spectralParameter.re : ℂ) • axisResolvent)⁻¹‖ ≤
        1 + upperBound / lowerBound ∧
      ‖(1 - (spectralParameter.re : ℂ) • axisCompressed)⁻¹‖ ≤
        1 + upperBound / lowerBound ∧
      (scale : ℂ) •
          (hermitianMatrix -
            ((scale : ℂ) * spectralParameter) •
              (1 : Matrix indexType indexType ℂ))⁻¹ =
        cayley (spectralParameter.re : ℂ) axisResolvent ∧
      extendZero activeSites
          (dampedMatrix hermitianMatrix activeSites
            (fun _ => spectralParameter) scale) =
        cayley (spectralParameter.re : ℂ) axisCompressed := by
  have imaginary_positive : 0 < spectralParameter.im :=
    lt_of_lt_of_le lower_positive imaginary_lower
  obtain ⟨axis_unit, compressed_unit, axis_norm, compressed_norm,
      resolvent_identity, compression_identity⟩ :=
    imaginary_to_complex_exact_input hermitianMatrix hermitian_proof unit_proof
      activeSites spectralParameter scale scale_positive imaginary_positive
  have upper_nonnegative : 0 ≤ upperBound :=
    le_trans (le_of_lt lower_positive) bounds_order
  have real_bound : |spectralParameter.re| ≤ upperBound :=
    (Complex.abs_re_le_norm spectralParameter).trans spectral_norm
  have ratio_bound :
      |spectralParameter.re| / spectralParameter.im ≤ upperBound / lowerBound :=
    (div_le_div_of_nonneg_right real_bound (le_of_lt imaginary_positive)).trans
      (div_le_div_of_nonneg_left upper_nonnegative lower_positive imaginary_lower)
  have inverse_bound :
      1 + |spectralParameter.re| / spectralParameter.im ≤
        1 + upperBound / lowerBound :=
    add_le_add (le_refl (1 : ℝ)) ratio_bound
  exact ⟨axis_unit, compressed_unit, axis_norm.trans inverse_bound,
    compressed_norm.trans inverse_bound, resolvent_identity, compression_identity⟩

/-- For a Hermitian and invertible `H`, `s > 0`, `Im ζ ≥ p > 0` and `|ζ| ≤ P`, the error at the complex
damping `ζ` is at most `(1 + P/p)⁴` times the error at the purely imaginary damping `i Im ζ`. -/
private lemma imaginary_to_complex_comparison
    (lowerBound upperBound : ℝ)
    (lower_positive : 0 < lowerBound) (bounds_order : lowerBound ≤ upperBound)
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (hermitianMatrix : Matrix indexType indexType ℂ)
    (hermitian_proof : hermitianMatrix.IsHermitian)
    (unit_proof : IsUnit hermitianMatrix)
    (activeSites : Finset indexType)
    (spectralParameter : ℂ) (scale : ℝ)
    (scale_positive : 0 < scale)
    (imaginary_lower : lowerBound ≤ spectralParameter.im)
    (spectral_norm : ‖spectralParameter‖ ≤ upperBound) :
    hsSq
        ((scale : ℂ) •
            (hermitianMatrix -
              ((scale : ℂ) * spectralParameter) •
                (1 : Matrix indexType indexType ℂ))⁻¹ -
          extendZero activeSites
            (dampedMatrix hermitianMatrix activeSites
              (fun _ => spectralParameter) scale)) ≤
      (1 + upperBound / lowerBound) ^ 4 *
        hsSq
          ((scale : ℂ) •
              (hermitianMatrix -
                (((scale * spectralParameter.im : ℝ) : ℂ) * Complex.I) •
                  (1 : Matrix indexType indexType ℂ))⁻¹ -
            (scale : ℂ) •
              IV.Compression.F (scale * spectralParameter.im)
                (IV.Compression.mask activeSites * hermitianMatrix⁻¹ *
                  IV.Compression.mask activeSites)) := by
  obtain ⟨axis_unit, compressed_unit, axis_norm, compressed_norm,
      resolvent_identity, compression_identity⟩ :=
    imaginary_to_complex_analytic_input lowerBound upperBound
      lower_positive bounds_order hermitianMatrix hermitian_proof unit_proof
      activeSites spectralParameter scale scale_positive imaginary_lower spectral_norm
  rw [resolvent_identity, compression_identity]
  exact cayley_difference_hsSq_control _ _ _ _
    axis_unit compressed_unit axis_norm compressed_norm

/-- The compression of `s K⁻¹` to the active sites is Hermitian for Hermitian `K`. -/
private lemma compressed_inverse_isHermitian
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (hermitianMatrix : Matrix indexType indexType ℂ)
    (hermitian_proof : hermitianMatrix.IsHermitian)
    (activeSites : Finset indexType) (scale : ℝ) :
    (((scale : ℂ) • hermitianMatrix⁻¹).submatrix
      (Subtype.val : activeSites → indexType) Subtype.val).IsHermitian := by
  have inverse_hermitian : hermitianMatrix⁻¹.IsHermitian := by
    first
    | exact hermitian_proof.inv
    | exact hermitian_proof.nonsing_inv
    | change (hermitianMatrix⁻¹)ᴴ = hermitianMatrix⁻¹
      rw [conjTranspose_nonsing_inv, hermitian_proof.eq]
  have scale_selfAdjoint : IsSelfAdjoint (scale : ℂ) := by
    change star (scale : ℂ) = (scale : ℂ)
    simp
  exact (inverse_hermitian.smul scale_selfAdjoint).submatrix Subtype.val

/-- For Hermitian `K` and dampings with imaginary part at least `p > 0` the matrices `1 - ζK` and `1 - RK` are
invertible, and `‖f_ζ(K)‖ ≤ 1/p`. -/
private lemma hermitian_damping_analytic_core
    (lowerBound : ℝ) (lower_positive : 0 < lowerBound)
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (baseMatrix : Matrix indexType indexType ℂ)
    (hermitian_proof : baseMatrix.IsHermitian)
    (damping : indexType → ℂ) (spectralParameter : ℂ)
    (damping_lower : ∀ site, lowerBound ≤ (damping site).im)
    (imaginary_lower : lowerBound ≤ spectralParameter.im) :
    IsUnit (1 - spectralParameter • baseMatrix) ∧
      IsUnit (1 - diagonal damping * baseMatrix) ∧
      ‖cayley spectralParameter baseMatrix‖ ≤ 1 / lowerBound := by
  have unit := damping_unit baseMatrix hermitian_proof (fun _ => spectralParameter) lowerBound lower_positive
    fun _ => imaginary_lower
  rw [← smul_eq_diagonal_mul] at unit
  exact ⟨unit, damping_unit baseMatrix hermitian_proof damping lowerBound lower_positive damping_lower,
    cayley_norm_le baseMatrix hermitian_proof spectralParameter lowerBound lower_positive imaginary_lower⟩

/-- The same for the compression of `s K⁻¹` to the active sites. -/
private lemma damping_variation_analytic_input
    (lowerBound : ℝ) (lower_positive : 0 < lowerBound)
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (hermitianMatrix : Matrix indexType indexType ℂ)
    (hermitian_proof : hermitianMatrix.IsHermitian)
    (activeSites : Finset indexType) (damping : indexType → ℂ)
    (spectralParameter : ℂ) (scale : ℝ)
    (damping_lower : ∀ site ∈ activeSites, lowerBound ≤ (damping site).im)
    (imaginary_lower : lowerBound ≤ spectralParameter.im) :
    let compressedMatrix : Matrix activeSites activeSites ℂ :=
      ((scale : ℂ) • hermitianMatrix⁻¹).submatrix Subtype.val Subtype.val
    IsUnit (1 - spectralParameter • compressedMatrix) ∧
      IsUnit
        (1 - diagonal (fun site : activeSites => damping site) * compressedMatrix) ∧
      ‖cayley spectralParameter compressedMatrix‖ ≤ 1 / lowerBound := by
  exact hermitian_damping_analytic_core lowerBound lower_positive
    (((scale : ℂ) • hermitianMatrix⁻¹).submatrix Subtype.val Subtype.val)
    (compressed_inverse_isHermitian hermitianMatrix hermitian_proof activeSites scale)
    (fun site : activeSites => damping site) spectralParameter
    (by
      intro site
      exact damping_lower site site.property)
    imaginary_lower

/-- For a Hermitian `H`: if the dampings of the active sites and `ζ` have imaginary parts at least `p > 0`,
and these dampings differ from `ζ` by at most `ω`, the squared Hilbert--Schmidt distance of the two damped
matrices is at most `p⁻² ω²` times the squared norm. -/
private lemma damping_variation_comparison
    (lowerBound : ℝ) (lower_positive : 0 < lowerBound)
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (hermitianMatrix : Matrix indexType indexType ℂ)
    (hermitian_proof : hermitianMatrix.IsHermitian)
    (activeSites : Finset indexType) (damping : indexType → ℂ)
    (spectralParameter : ℂ) (errorSize scale : ℝ)
    (damping_lower : ∀ site ∈ activeSites, lowerBound ≤ (damping site).im)
    (imaginary_lower : lowerBound ≤ spectralParameter.im)
    (error_bound :
      ∀ site ∈ activeSites, ‖damping site - spectralParameter‖ ≤ errorSize) :
    hsSq
        (dampedMatrix hermitianMatrix activeSites
            (fun _ => spectralParameter) scale -
          dampedMatrix hermitianMatrix activeSites damping scale) ≤
      (1 / lowerBound ^ 2) *
        (errorSize ^ 2 *
          hsSq (dampedMatrix hermitianMatrix activeSites damping scale)) := by
  let compressedMatrix : Matrix activeSites activeSites ℂ :=
    ((scale : ℂ) • hermitianMatrix⁻¹).submatrix Subtype.val Subtype.val
  let restrictedDamping : activeSites → ℂ := fun site => damping site
  have analytic_input :=
    damping_variation_analytic_input lowerBound lower_positive
      hermitianMatrix hermitian_proof activeSites damping spectralParameter scale
      damping_lower imaginary_lower
  change
    IsUnit (1 - spectralParameter • compressedMatrix) ∧
      IsUnit (1 - diagonal restrictedDamping * compressedMatrix) ∧
      ‖cayley spectralParameter compressedMatrix‖ ≤ 1 / lowerBound at analytic_input
  obtain ⟨constant_unit, variable_unit, norm_bound⟩ := analytic_input
  have constant_diagonal :
      (diagonal (fun _ : activeSites => spectralParameter) :
          Matrix activeSites activeSites ℂ) =
        spectralParameter • (1 : Matrix activeSites activeSites ℂ) := by
    ext rowIndex columnIndex
    by_cases same_index : rowIndex = columnIndex
    · subst columnIndex
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, same_index]
  have constant_damped :
      dampedMatrix hermitianMatrix activeSites (fun _ => spectralParameter) scale =
        cayley spectralParameter compressedMatrix := by
    change
      compressedMatrix *
          (1 - diagonal (fun _ : activeSites => spectralParameter) *
            compressedMatrix)⁻¹ =
        compressedMatrix * (1 - spectralParameter • compressedMatrix)⁻¹
    rw [constant_diagonal, smul_mul_assoc, one_mul]
  have variable_damped :
      dampedMatrix hermitianMatrix activeSites damping scale =
        compressedMatrix *
          (1 - diagonal restrictedDamping * compressedMatrix)⁻¹ := by
    rfl
  have factorization :
      dampedMatrix hermitianMatrix activeSites (fun _ => spectralParameter) scale -
          dampedMatrix hermitianMatrix activeSites damping scale =
        cayley spectralParameter compressedMatrix *
          diagonal
            (fun site : activeSites => spectralParameter - restrictedDamping site) *
          dampedMatrix hermitianMatrix activeSites damping scale := by
    simpa only [constant_damped, variable_damped] using
      (cayley_diagonal_variation_identity compressedMatrix restrictedDamping
        spectralParameter constant_unit variable_unit)
  have diagonal_bound (site : activeSites) :
      ‖spectralParameter - restrictedDamping site‖ ≤ errorSize := by
    rw [norm_sub_rev]
    exact error_bound site site.property
  have norm_square_bound :
      ‖cayley spectralParameter compressedMatrix‖ ^ 2 ≤ 1 / lowerBound ^ 2 := by
    have squared_bound := pow_le_pow_left₀ (norm_nonneg _) norm_bound 2
    simpa only [div_pow, one_pow] using squared_bound
  rw [factorization]
  exact
    (hsSq_left_diagonal_control
      (cayley spectralParameter compressedMatrix)
      (dampedMatrix hermitianMatrix activeSites damping scale)
      (fun site : activeSites => spectralParameter - restrictedDamping site)
      errorSize diagonal_bound).trans
      (mul_le_mul_of_nonneg_right norm_square_bound
        (mul_nonneg (sq_nonneg errorSize)
          (hsSq_nonnegative
            (dampedMatrix hermitianMatrix activeSites damping scale))))

/-- The comparison of the resolvent at the damping `ζ` with the damped matrix, by the error at the
purely imaginary damping and by the change of the damping. -/
private lemma damped_difference_control
    (lowerBound upperBound : ℝ)
    (lower_positive : 0 < lowerBound) (bounds_order : lowerBound ≤ upperBound)
    {indexType : Type} [Fintype indexType] [DecidableEq indexType]
    (hermitianMatrix : Matrix indexType indexType ℂ)
    (hermitian_proof : hermitianMatrix.IsHermitian)
    (unit_proof : IsUnit hermitianMatrix)
    (activeSites : Finset indexType) (damping : indexType → ℂ)
    (spectralParameter : ℂ) (errorSize scale : ℝ)
    (scale_positive : 0 < scale)
    (damping_bounds :
      ∀ site ∈ activeSites,
        lowerBound ≤ (damping site).im ∧ ‖damping site‖ ≤ upperBound)
    (imaginary_lower : lowerBound ≤ spectralParameter.im)
    (spectral_norm : ‖spectralParameter‖ ≤ upperBound)
    (error_bound :
      ∀ site ∈ activeSites, ‖damping site - spectralParameter‖ ≤ errorSize) :
    hsSq
        ((scale : ℂ) •
            (hermitianMatrix -
              ((scale : ℂ) * spectralParameter) •
                (1 : Matrix indexType indexType ℂ))⁻¹ -
          extendZero activeSites
            (dampedMatrix hermitianMatrix activeSites damping scale)) ≤
      2 * (1 + upperBound / lowerBound) ^ 4 *
          hsSq
            ((scale : ℂ) •
                (hermitianMatrix -
                  (((scale * spectralParameter.im : ℝ) : ℂ) * Complex.I) •
                    (1 : Matrix indexType indexType ℂ))⁻¹ -
              (scale : ℂ) •
                IV.Compression.F (scale * spectralParameter.im)
                  (IV.Compression.mask activeSites * hermitianMatrix⁻¹ *
                    IV.Compression.mask activeSites)) +
        (2 / lowerBound ^ 2) *
          (errorSize ^ 2 *
            hsSq (dampedMatrix hermitianMatrix activeSites damping scale)) := by
  let complexResolvent : Matrix indexType indexType ℂ :=
    (scale : ℂ) •
      (hermitianMatrix -
        ((scale : ℂ) * spectralParameter) •
          (1 : Matrix indexType indexType ℂ))⁻¹
  let axisGap : Matrix indexType indexType ℂ :=
    (scale : ℂ) •
        (hermitianMatrix -
          (((scale * spectralParameter.im : ℝ) : ℂ) * Complex.I) •
            (1 : Matrix indexType indexType ℂ))⁻¹ -
      (scale : ℂ) •
        IV.Compression.F (scale * spectralParameter.im)
          (IV.Compression.mask activeSites * hermitianMatrix⁻¹ *
            IV.Compression.mask activeSites)
  let constantMatrix : Matrix activeSites activeSites ℂ :=
    dampedMatrix hermitianMatrix activeSites (fun _ => spectralParameter) scale
  let variableMatrix : Matrix activeSites activeSites ℂ :=
    dampedMatrix hermitianMatrix activeSites damping scale
  have axis_estimate :
      hsSq (complexResolvent - extendZero activeSites constantMatrix) ≤
        (1 + upperBound / lowerBound) ^ 4 * hsSq axisGap := by
    exact imaginary_to_complex_comparison lowerBound upperBound
      lower_positive bounds_order hermitianMatrix hermitian_proof unit_proof
      activeSites spectralParameter scale scale_positive imaginary_lower spectral_norm
  have variation_estimate :
      hsSq (constantMatrix - variableMatrix) ≤
        (1 / lowerBound ^ 2) *
          (errorSize ^ 2 * hsSq variableMatrix) := by
    exact damping_variation_comparison lowerBound lower_positive
      hermitianMatrix hermitian_proof activeSites damping spectralParameter
      errorSize scale
      (by
        intro site site_mem
        exact (damping_bounds site site_mem).1)
      imaginary_lower error_bound
  have splitting :
      complexResolvent - extendZero activeSites variableMatrix =
        (complexResolvent - extendZero activeSites constantMatrix) +
          extendZero activeSites (constantMatrix - variableMatrix) := by
    rw [extendZero_sub]
    abel
  have triangle_estimate :
      hsSq (complexResolvent - extendZero activeSites variableMatrix) ≤
        2 * hsSq (complexResolvent - extendZero activeSites constantMatrix) +
          2 * hsSq (constantMatrix - variableMatrix) := by
    calc
      hsSq (complexResolvent - extendZero activeSites variableMatrix) =
          hsSq
            ((complexResolvent - extendZero activeSites constantMatrix) +
              extendZero activeSites (constantMatrix - variableMatrix)) :=
        congrArg hsSq splitting
      _ ≤
          2 * hsSq (complexResolvent - extendZero activeSites constantMatrix) +
            2 * hsSq (extendZero activeSites (constantMatrix - variableMatrix)) :=
        hsSq_add_control _ _
      _ =
          2 * hsSq (complexResolvent - extendZero activeSites constantMatrix) +
            2 * hsSq (constantMatrix - variableMatrix) := by
        rw [hsSq_extendZero]
  change
    hsSq (complexResolvent - extendZero activeSites variableMatrix) ≤
      2 * (1 + upperBound / lowerBound) ^ 4 * hsSq axisGap +
        (2 / lowerBound ^ 2) * (errorSize ^ 2 * hsSq variableMatrix)
  calc
    hsSq (complexResolvent - extendZero activeSites variableMatrix) ≤
        2 * hsSq (complexResolvent - extendZero activeSites constantMatrix) +
          2 * hsSq (constantMatrix - variableMatrix) := triangle_estimate
    _ ≤
        2 * ((1 + upperBound / lowerBound) ^ 4 * hsSq axisGap) +
          2 * ((1 / lowerBound ^ 2) *
            (errorSize ^ 2 * hsSq variableMatrix)) :=
      add_le_add
        (mul_le_mul_of_nonneg_left axis_estimate (by norm_num))
        (mul_le_mul_of_nonneg_left variation_estimate (by norm_num))
    _ =
        2 * (1 + upperBound / lowerBound) ^ 4 * hsSq axisGap +
          (2 / lowerBound ^ 2) * (errorSize ^ 2 * hsSq variableMatrix) := by
      ring

/-- **Proposition 2.3** for one potential, in the Hilbert--Schmidt norm. Here `H` stands for `H - E`, a
Hermitian matrix that has to be invertible, and all dampings have an imaginary part at least `p > 0` and an
absolute value at most `P`. The constant depends only on `p` and `P`. -/
theorem transfer_matrix (p P : ℝ) (hp : 0 < p) (hP : p ≤ P) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : Type) [Fintype n] [DecidableEq n] (H : Matrix n n ℂ), H.IsHermitian → IsUnit H →
      ∀ (A : Finset n) (r : n → ℂ) (ζ : ℂ) (ω η : ℝ), 0 < η → (∀ i ∈ A, p ≤ (r i).im ∧ ‖r i‖ ≤ P) →
      p ≤ ζ.im → ‖ζ‖ ≤ P → (∀ i ∈ A, ‖r i - ζ‖ ≤ ω) →
      hsSq ((η : ℂ) • (H - ((η : ℂ) * ζ) • (1 : Matrix n n ℂ))⁻¹ - extendZero A (dampedMatrix H A r η)) ≤
        C * (η * ∑ i ∈ Aᶜ, ((H - (((η * ζ.im : ℝ) : ℂ) * Complex.I) • (1 : Matrix n n ℂ))⁻¹ i i).im +
          ω ^ 2 * hsSq (dampedMatrix H A r η)) := by
  let comparisonConstant : ℝ := 4 * (1 + P / p) ^ 4 / p + 2 / p ^ 2
  have first_coefficient_nonnegative : 0 ≤ 4 * (1 + P / p) ^ 4 / p := by
    positivity
  have second_coefficient_positive : 0 < 2 / p ^ 2 := by
    positivity
  refine ⟨comparisonConstant, ?_, ?_⟩
  · dsimp only [comparisonConstant]
    exact add_pos_of_nonneg_of_pos
      first_coefficient_nonnegative second_coefficient_positive
  intro indexType indexFintype indexDecidable hermitianMatrix hermitian_proof
    unit_proof activeSites damping spectralParameter errorSize scale scale_positive
    damping_bounds imaginary_lower spectral_norm error_bound
  let imaginaryResolvent : Matrix indexType indexType ℂ :=
    (hermitianMatrix -
      (((scale * spectralParameter.im : ℝ) : ℂ) * Complex.I) •
        (1 : Matrix indexType indexType ℂ))⁻¹
  let imaginaryGap : Matrix indexType indexType ℂ :=
    (scale : ℂ) • imaginaryResolvent -
      (scale : ℂ) •
        IV.Compression.F (scale * spectralParameter.im)
          (IV.Compression.mask activeSites * hermitianMatrix⁻¹ *
            IV.Compression.mask activeSites)
  let spectralWeight : ℝ :=
    ∑ site ∈ activeSitesᶜ, (imaginaryResolvent site site).im
  let dampingError : ℝ :=
    errorSize ^ 2 * hsSq (dampedMatrix hermitianMatrix activeSites damping scale)
  have imaginary_positive : 0 < spectralParameter.im :=
    lt_of_lt_of_le hp imaginary_lower
  have gap_nonnegative : 0 ≤ hsSq imaginaryGap :=
    hsSq_nonnegative imaginaryGap
  have axis_bound :
      spectralParameter.im * hsSq imaginaryGap ≤
        2 * scale * spectralWeight := by
    simpa only [imaginaryGap, imaginaryResolvent, spectralWeight] using
      imaginary_axis_comparison hermitianMatrix hermitian_proof unit_proof
        activeSites spectralParameter.im scale imaginary_positive scale_positive
  have lower_gap_bound :
      p * hsSq imaginaryGap ≤ 2 * scale * spectralWeight :=
    (mul_le_mul_of_nonneg_right imaginary_lower gap_nonnegative).trans axis_bound
  have gap_bound :
      hsSq imaginaryGap ≤ (2 / p) * (scale * spectralWeight) := by
    calc
      hsSq imaginaryGap ≤ (2 * scale * spectralWeight) / p := by
        apply (le_div_iff₀ hp).2
        nlinarith only [lower_gap_bound]
      _ = (2 / p) * (scale * spectralWeight) := by ring
  have weighted_mass_nonnegative : 0 ≤ scale * spectralWeight := by
    have left_nonnegative :
        0 ≤ spectralParameter.im * hsSq imaginaryGap :=
      mul_nonneg (le_of_lt imaginary_positive) gap_nonnegative
    nlinarith only [axis_bound, left_nonnegative]
  have damping_error_nonnegative : 0 ≤ dampingError :=
    mul_nonneg (sq_nonneg errorSize)
      (hsSq_nonnegative (dampedMatrix hermitianMatrix activeSites damping scale))
  have comparison_bound :
      hsSq
          ((scale : ℂ) •
              (hermitianMatrix -
                ((scale : ℂ) * spectralParameter) •
                  (1 : Matrix indexType indexType ℂ))⁻¹ -
            extendZero activeSites
              (dampedMatrix hermitianMatrix activeSites damping scale)) ≤
        2 * (1 + P / p) ^ 4 * hsSq imaginaryGap +
          (2 / p ^ 2) * dampingError := by
    simpa only [imaginaryGap, imaginaryResolvent, dampingError] using
      damped_difference_control p P hp hP hermitianMatrix hermitian_proof unit_proof
        activeSites damping spectralParameter errorSize scale scale_positive
        damping_bounds imaginary_lower spectral_norm error_bound
  have first_cross_nonnegative :
      0 ≤ (4 * (1 + P / p) ^ 4 / p) * dampingError :=
    mul_nonneg first_coefficient_nonnegative damping_error_nonnegative
  have second_cross_nonnegative :
      0 ≤ (2 / p ^ 2) * (scale * spectralWeight) :=
    mul_nonneg (le_of_lt second_coefficient_positive) weighted_mass_nonnegative
  have scaled_gap_bound :
      2 * (1 + P / p) ^ 4 * hsSq imaginaryGap ≤
        2 * (1 + P / p) ^ 4 * ((2 / p) * (scale * spectralWeight)) :=
    mul_le_mul_of_nonneg_left gap_bound
      (show 0 ≤ 2 * (1 + P / p) ^ 4 by positivity)
  change
    hsSq
        ((scale : ℂ) •
            (hermitianMatrix -
              ((scale : ℂ) * spectralParameter) •
                (1 : Matrix indexType indexType ℂ))⁻¹ -
          extendZero activeSites
            (dampedMatrix hermitianMatrix activeSites damping scale)) ≤
      comparisonConstant * (scale * spectralWeight + dampingError)
  calc
    hsSq
        ((scale : ℂ) •
            (hermitianMatrix -
              ((scale : ℂ) * spectralParameter) •
                (1 : Matrix indexType indexType ℂ))⁻¹ -
          extendZero activeSites
            (dampedMatrix hermitianMatrix activeSites damping scale)) ≤
        2 * (1 + P / p) ^ 4 * hsSq imaginaryGap +
          (2 / p ^ 2) * dampingError := comparison_bound
    _ ≤ 2 * (1 + P / p) ^ 4 * ((2 / p) * (scale * spectralWeight)) +
          (2 / p ^ 2) * dampingError :=
      add_le_add scaled_gap_bound le_rfl
    _ = (4 * (1 + P / p) ^ 4 / p) * (scale * spectralWeight) +
          (2 / p ^ 2) * dampingError := by ring
    _ ≤
        ((4 * (1 + P / p) ^ 4 / p) * (scale * spectralWeight) +
          (2 / p ^ 2) * dampingError) +
        ((4 * (1 + P / p) ^ 4 / p) * dampingError +
          (2 / p ^ 2) * (scale * spectralWeight)) :=
      le_add_of_nonneg_right
        (add_nonneg first_cross_nonnegative second_cross_nonnegative)
    _ = comparisonConstant * (scale * spectralWeight + dampingError) := by
      dsimp only [comparisonConstant]
      ring

end AndersonDiffusion.Walk
