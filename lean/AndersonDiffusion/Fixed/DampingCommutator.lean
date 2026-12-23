-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Tactic

/-!
# The commutator after the change of damping, in the proof of Proposition 5.4

`S = B_A (1 - R B_A)⁻¹` is the matrix with the damping `R`, and `𝒢 = f_i(L B_A L*)` is the matrix
after the local recovery `L`. The commutator of `𝒢` with a phase is bounded by the commutator of
`S`. This is the step to the far tail (5.6) of `𝒢`.
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] Classical.decEq

private theorem damping_hsSq_nonneg
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (matrix : Matrix rowIndex columnIndex ℂ) :
    0 ≤ hsSq matrix := by
  unfold hsSq
  exact Finset.sum_nonneg fun row _ =>
    Finset.sum_nonneg fun column _ => sq_nonneg ‖matrix row column‖

private theorem damping_complex_add_two
    (firstEntry secondEntry : ℂ) :
    ‖firstEntry + secondEntry‖ ^ 2 ≤
      2 * (‖firstEntry‖ ^ 2 + ‖secondEntry‖ ^ 2) := by
  have htriangle := norm_add_le firstEntry secondEntry
  have hsquare :=
    mul_self_le_mul_self (norm_nonneg (firstEntry + secondEntry)) htriangle
  nlinarith only [hsquare, sq_nonneg (‖firstEntry‖ - ‖secondEntry‖)]

private theorem damping_hsSq_add_two
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (firstMatrix secondMatrix : Matrix rowIndex columnIndex ℂ) :
    hsSq (firstMatrix + secondMatrix) ≤
      2 * (hsSq firstMatrix + hsSq secondMatrix) := by
  unfold hsSq
  calc
    (∑ row, ∑ column, ‖(firstMatrix + secondMatrix) row column‖ ^ 2) ≤
        ∑ row, ∑ column,
          2 * (‖firstMatrix row column‖ ^ 2 + ‖secondMatrix row column‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro row hrow
      apply Finset.sum_le_sum
      intro column hcolumn
      exact damping_complex_add_two (firstMatrix row column) (secondMatrix row column)
    _ = 2 * ((∑ row, ∑ column, ‖firstMatrix row column‖ ^ 2) +
        (∑ row, ∑ column, ‖secondMatrix row column‖ ^ 2)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

private theorem damping_complex_add_three
    (firstEntry secondEntry thirdEntry : ℂ) :
    ‖firstEntry + secondEntry + thirdEntry‖ ^ 2 ≤
      3 * (‖firstEntry‖ ^ 2 + ‖secondEntry‖ ^ 2 + ‖thirdEntry‖ ^ 2) := by
  have htriangle :
      ‖firstEntry + secondEntry + thirdEntry‖ ≤
        ‖firstEntry‖ + ‖secondEntry‖ + ‖thirdEntry‖ :=
    (norm_add_le (firstEntry + secondEntry) thirdEntry).trans
      (add_le_add (norm_add_le firstEntry secondEntry) (le_refl ‖thirdEntry‖))
  have hsquare :=
    mul_self_le_mul_self
      (norm_nonneg (firstEntry + secondEntry + thirdEntry)) htriangle
  nlinarith only [
    hsquare,
    sq_nonneg (‖firstEntry‖ - ‖secondEntry‖),
    sq_nonneg (‖firstEntry‖ - ‖thirdEntry‖),
    sq_nonneg (‖secondEntry‖ - ‖thirdEntry‖)]

private theorem damping_hsSq_add_three
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (firstMatrix secondMatrix thirdMatrix : Matrix rowIndex columnIndex ℂ) :
    hsSq (firstMatrix + secondMatrix + thirdMatrix) ≤
      3 * (hsSq firstMatrix + hsSq secondMatrix + hsSq thirdMatrix) := by
  unfold hsSq
  calc
    (∑ row, ∑ column,
        ‖(firstMatrix + secondMatrix + thirdMatrix) row column‖ ^ 2) ≤
        ∑ row, ∑ column,
          3 * (‖firstMatrix row column‖ ^ 2 +
            ‖secondMatrix row column‖ ^ 2 + ‖thirdMatrix row column‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro row hrow
      apply Finset.sum_le_sum
      intro column hcolumn
      exact damping_complex_add_three
        (firstMatrix row column) (secondMatrix row column) (thirdMatrix row column)
    _ = 3 * ((∑ row, ∑ column, ‖firstMatrix row column‖ ^ 2) +
        (∑ row, ∑ column, ‖secondMatrix row column‖ ^ 2) +
        (∑ row, ∑ column, ‖thirdMatrix row column‖ ^ 2)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

private theorem damping_hsSq_columns
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (matrix : Matrix rowIndex columnIndex ℂ) :
    hsSq matrix =
      ∑ column,
        ‖(WithLp.toLp 2 (fun row => matrix row column) :
          EuclideanSpace ℂ rowIndex)‖ ^ 2 := by
  rw [hsSq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun column _ => ?_
  rw [EuclideanSpace.norm_sq_eq]

private theorem damping_hsSq_conjTranspose
    {rowIndex columnIndex : Type*} [Fintype rowIndex] [Fintype columnIndex]
    (matrix : Matrix rowIndex columnIndex ℂ) :
    hsSq matrixᴴ = hsSq matrix := by
  rw [hsSq, hsSq, Finset.sum_comm]
  simp [conjTranspose_apply]

private theorem damping_hsSq_mul_le
    {rowIndex middleIndex columnIndex : Type*}
    [Fintype rowIndex] [Fintype middleIndex] [Fintype columnIndex]
    (leftFactor : Matrix rowIndex middleIndex ℂ)
    (matrix : Matrix middleIndex columnIndex ℂ) :
    hsSq (leftFactor * matrix) ≤ ‖leftFactor‖ ^ 2 * hsSq matrix := by
  rw [damping_hsSq_columns, damping_hsSq_columns, Finset.mul_sum]
  refine Finset.sum_le_sum fun column _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact l2_opNorm_mulVec leftFactor (WithLp.toLp 2 fun row => matrix row column)

private theorem damping_hsSq_mul_le'
    {rowIndex middleIndex columnIndex : Type*}
    [Fintype rowIndex] [Fintype middleIndex] [Fintype columnIndex]
    (matrix : Matrix rowIndex middleIndex ℂ)
    (rightFactor : Matrix middleIndex columnIndex ℂ) :
    hsSq (matrix * rightFactor) ≤ ‖rightFactor‖ ^ 2 * hsSq matrix := by
  classical
  calc
    hsSq (matrix * rightFactor) = hsSq (rightFactorᴴ * matrixᴴ) := by
      rw [← conjTranspose_mul, damping_hsSq_conjTranspose]
    _ ≤ ‖rightFactorᴴ‖ ^ 2 * hsSq matrixᴴ :=
      damping_hsSq_mul_le rightFactorᴴ matrixᴴ
    _ = ‖rightFactor‖ ^ 2 * hsSq matrix := by
      rw [l2_opNorm_conjTranspose, damping_hsSq_conjTranspose]

private theorem damping_hsSq_mul_bound
    {rowIndex middleIndex columnIndex : Type*}
    [Fintype rowIndex] [Fintype middleIndex] [Fintype columnIndex]
    (leftFactor : Matrix rowIndex middleIndex ℂ)
    (matrix : Matrix middleIndex columnIndex ℂ)
    (bound : ℝ) (hnorm : ‖leftFactor‖ ≤ bound) :
    hsSq (leftFactor * matrix) ≤ bound ^ 2 * hsSq matrix := by
  exact (damping_hsSq_mul_le leftFactor matrix).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      (damping_hsSq_nonneg matrix))

private theorem damping_hsSq_sandwich_bound
    {rowIndex middleIndex columnIndex : Type*}
    [Fintype rowIndex] [Fintype middleIndex] [Fintype columnIndex]
    (leftFactor : Matrix rowIndex middleIndex ℂ)
    (matrix : Matrix middleIndex middleIndex ℂ)
    (rightFactor : Matrix middleIndex columnIndex ℂ)
    (leftBound rightBound : ℝ)
    (hleft : ‖leftFactor‖ ≤ leftBound)
    (hright : ‖rightFactor‖ ≤ rightBound) :
    hsSq (leftFactor * matrix * rightFactor) ≤
      (leftBound ^ 2 * rightBound ^ 2) * hsSq matrix := by
  have hnormProduct :
      ‖leftFactor‖ ^ 2 * ‖rightFactor‖ ^ 2 ≤ leftBound ^ 2 * rightBound ^ 2 :=
    mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) hleft 2)
      (pow_le_pow_left₀ (norm_nonneg _) hright 2)
      (sq_nonneg _) (sq_nonneg _)
  calc
    hsSq (leftFactor * matrix * rightFactor) ≤
        ‖rightFactor‖ ^ 2 * hsSq (leftFactor * matrix) :=
      damping_hsSq_mul_le' (leftFactor * matrix) rightFactor
    _ ≤ ‖rightFactor‖ ^ 2 * (‖leftFactor‖ ^ 2 * hsSq matrix) :=
      mul_le_mul_of_nonneg_left
        (damping_hsSq_mul_le leftFactor matrix) (sq_nonneg _)
    _ = (‖leftFactor‖ ^ 2 * ‖rightFactor‖ ^ 2) * hsSq matrix := by ring
    _ ≤ (leftBound ^ 2 * rightBound ^ 2) * hsSq matrix :=
      mul_le_mul_of_nonneg_right hnormProduct (damping_hsSq_nonneg matrix)

/-- If `T = S + T V S = S + S V T`, then
`[W, T] = (1 + T V) [W, S] (1 + V T) + T [W, V] T`. -/
private theorem damping_resolvent_commutator
    {algebra : Type*} [Ring algebra]
    (damped transfer perturbation multiplier : algebra)
    (hleft : transfer = damped + transfer * perturbation * damped)
    (hright : transfer = damped + damped * perturbation * transfer) :
    multiplier * transfer - transfer * multiplier =
      (1 + transfer * perturbation) *
          (multiplier * damped - damped * multiplier) *
          (1 + perturbation * transfer) +
        transfer * (multiplier * perturbation - perturbation * multiplier) * transfer := by
  have hleftFactor : (1 + transfer * perturbation) * damped = transfer := by
    rw [add_mul, one_mul]
    exact hleft.symm
  have hrightFactor : damped * (1 + perturbation * transfer) = transfer := by
    simpa only [mul_add, mul_one, ← mul_assoc] using hright.symm
  calc
    multiplier * transfer - transfer * multiplier =
        ((1 + transfer * perturbation) * multiplier * transfer -
          transfer * multiplier * (1 + perturbation * transfer)) +
          transfer * (multiplier * perturbation - perturbation * multiplier) *
            transfer := by
      noncomm_ring
    _ = ((1 + transfer * perturbation) * multiplier *
            (damped * (1 + perturbation * transfer)) -
          ((1 + transfer * perturbation) * damped) * multiplier *
            (1 + perturbation * transfer)) +
          transfer * (multiplier * perturbation - perturbation * multiplier) *
            transfer := by
      rw [hleftFactor, hrightFactor]
    _ = (1 + transfer * perturbation) *
          (multiplier * damped - damped * multiplier) *
          (1 + perturbation * transfer) +
        transfer * (multiplier * perturbation - perturbation * multiplier) *
          transfer := by
      noncomm_ring

/-- The commutator of a phase with `L T L*` is a sum of three terms, with the commutators of the
phase with `L`, `T` and `L*`. -/
private theorem damping_recovery_commutator
    {siteIndex activeIndex : Type*}
    [Fintype siteIndex] [Fintype activeIndex]
    (recovery : Matrix siteIndex activeIndex ℂ)
    (transfer : Matrix activeIndex activeIndex ℂ)
    (siteMultiplier : Matrix siteIndex siteIndex ℂ)
    (activeMultiplier : Matrix activeIndex activeIndex ℂ) :
    siteMultiplier * (recovery * transfer * recoveryᴴ) -
        (recovery * transfer * recoveryᴴ) * siteMultiplier =
      (siteMultiplier * recovery - recovery * activeMultiplier) *
          transfer * recoveryᴴ +
        recovery * (activeMultiplier * transfer - transfer * activeMultiplier) *
          recoveryᴴ +
        recovery * transfer *
          (activeMultiplier * recoveryᴴ - recoveryᴴ * siteMultiplier) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  abel

private theorem damping_perturbation_commutator
    {siteIndex activeIndex : Type*}
    [Fintype siteIndex] [DecidableEq siteIndex]
    [Fintype activeIndex] [DecidableEq activeIndex]
    (recovery : Matrix siteIndex activeIndex ℂ)
    (damping : activeIndex → ℂ)
    (sitePhase : siteIndex → ℂ) (activePhase : activeIndex → ℂ) :
    diagonal activePhase *
          (Complex.I • (recoveryᴴ * recovery) - diagonal damping) -
        (Complex.I • (recoveryᴴ * recovery) - diagonal damping) *
          diagonal activePhase =
      Complex.I •
        ((diagonal activePhase * recoveryᴴ - recoveryᴴ * diagonal sitePhase) *
            recovery +
          recoveryᴴ * (diagonal sitePhase * recovery - recovery * diagonal activePhase)) := by
  have hdiagonal :
      diagonal activePhase * diagonal damping =
        diagonal damping * diagonal activePhase := by
    simpa only [diagonal_mul_diagonal] using
      congrArg (fun entries : activeIndex → ℂ => diagonal entries)
        (funext fun index => mul_comm (activePhase index) (damping index))
  have hgram :
      diagonal activePhase * (recoveryᴴ * recovery) -
          (recoveryᴴ * recovery) * diagonal activePhase =
        (diagonal activePhase * recoveryᴴ - recoveryᴴ * diagonal sitePhase) *
            recovery +
          recoveryᴴ * (diagonal sitePhase * recovery - recovery * diagonal activePhase) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  calc
    diagonal activePhase *
          (Complex.I • (recoveryᴴ * recovery) - diagonal damping) -
        (Complex.I • (recoveryᴴ * recovery) - diagonal damping) *
          diagonal activePhase =
        Complex.I •
          (diagonal activePhase * (recoveryᴴ * recovery) -
            (recoveryᴴ * recovery) * diagonal activePhase) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [hdiagonal]
      abel
    _ = _ := congrArg (fun matrix : Matrix activeIndex activeIndex ℂ =>
      Complex.I • matrix) hgram

private theorem damping_perturbation_commutator_bound
    {siteIndex activeIndex : Type*}
    [Fintype siteIndex] [DecidableEq siteIndex]
    [Fintype activeIndex] [DecidableEq activeIndex]
    (recovery : Matrix siteIndex activeIndex ℂ)
    (damping : activeIndex → ℂ)
    (sitePhase : siteIndex → ℂ) (activePhase : activeIndex → ℂ)
    (errorBound recoveryBound : ℝ)
    (hrecovery : ‖recovery‖ ≤ recoveryBound)
    (hforward :
      ‖diagonal sitePhase * recovery - recovery * diagonal activePhase‖ ≤ errorBound)
    (hbackward :
      ‖diagonal activePhase * recoveryᴴ - recoveryᴴ * diagonal sitePhase‖ ≤ errorBound) :
    ‖diagonal activePhase *
          (Complex.I • (recoveryᴴ * recovery) - diagonal damping) -
        (Complex.I • (recoveryᴴ * recovery) - diagonal damping) *
          diagonal activePhase‖ ≤
      2 * errorBound * recoveryBound := by
  have herrorNonneg : 0 ≤ errorBound :=
    (norm_nonneg (diagonal sitePhase * recovery - recovery * diagonal activePhase)).trans
      hforward
  have hrecoveryNonneg : 0 ≤ recoveryBound :=
    (norm_nonneg recovery).trans hrecovery
  rw [damping_perturbation_commutator recovery damping sitePhase activePhase,
    norm_smul, Complex.norm_I, one_mul]
  calc
    ‖(diagonal activePhase * recoveryᴴ - recoveryᴴ * diagonal sitePhase) * recovery +
        recoveryᴴ * (diagonal sitePhase * recovery - recovery * diagonal activePhase)‖ ≤
        ‖(diagonal activePhase * recoveryᴴ - recoveryᴴ * diagonal sitePhase) * recovery‖ +
          ‖recoveryᴴ * (diagonal sitePhase * recovery - recovery * diagonal activePhase)‖ :=
      norm_add_le _ _
    _ ≤
        ‖diagonal activePhase * recoveryᴴ - recoveryᴴ * diagonal sitePhase‖ *
            ‖recovery‖ +
          ‖recoveryᴴ‖ *
            ‖diagonal sitePhase * recovery - recovery * diagonal activePhase‖ :=
      add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _)
    _ ≤ errorBound * recoveryBound + recoveryBound * errorBound := by
      apply add_le_add
      · exact mul_le_mul hbackward hrecovery (norm_nonneg _) herrorNonneg
      · rw [l2_opNorm_conjTranspose]
        exact mul_le_mul hrecovery hforward (norm_nonneg _) hrecoveryNonneg
    _ = 2 * errorBound * recoveryBound := by ring

/-- The resolvent identity for two dampings, from equations for a right and a left inverse. -/
private theorem damping_algebra_resolvent_identity
    {algebra : Type*} [Ring algebra]
    (base firstDamping secondDamping firstInverse secondInverse : algebra)
    (hfirstRight : (1 - firstDamping * base) * firstInverse = 1)
    (hsecondLeft : secondInverse * (1 - secondDamping * base) = 1) :
    base * secondInverse =
      base * firstInverse +
        (base * secondInverse) * (secondDamping - firstDamping) *
          (base * firstInverse) := by
  have hsolve :
      base * secondInverse * (1 - secondDamping * base) = base := by
    rw [mul_assoc, hsecondLeft, mul_one]
  calc
    base * secondInverse =
        (base * secondInverse) * ((1 - firstDamping * base) * firstInverse) := by
      rw [hfirstRight, mul_one]
    _ = ((base * secondInverse) * (1 - secondDamping * base) +
        (base * secondInverse) * (secondDamping - firstDamping) * base) *
          firstInverse := by
      noncomm_ring
    _ = base * firstInverse +
        (base * secondInverse) * (secondDamping - firstDamping) *
          (base * firstInverse) := by
      rw [hsolve]
      noncomm_ring

/-- Taking the imaginary part cannot increase the operator norm. -/
private theorem damping_imaginary_norm_le
    {matrixIndex : Type*} [Fintype matrixIndex]
    (matrix : Matrix matrixIndex matrixIndex ℂ) :
    ‖(2 * Complex.I)⁻¹ • (matrix - matrixᴴ)‖ ≤ ‖matrix‖ := by
  have hscalar : ‖(2 * Complex.I : ℂ)⁻¹‖ = (1 / 2 : ℝ) := by
    norm_num [norm_inv, norm_mul, Complex.norm_I]
  rw [norm_smul, hscalar]
  calc
    (1 / 2 : ℝ) * ‖matrix - matrixᴴ‖ ≤
        (1 / 2 : ℝ) * (‖matrix‖ + ‖matrixᴴ‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ = ‖matrix‖ := by
      rw [l2_opNorm_conjTranspose]
      ring

/-- For a Hermitian base matrix, damping with imaginary parts at least `lowerDamping > 0` gives an invertible
denominator. -/
private theorem damping_diagonal_isUnit
    (lowerDamping : ℝ) (hlowerDamping : 0 < lowerDamping)
    {activeIndex : Type*} [Fintype activeIndex] [DecidableEq activeIndex]
    (baseMatrix : Matrix activeIndex activeIndex ℂ)
    (damping : activeIndex → ℂ)
    (hbaseMatrix : baseMatrix.IsHermitian)
    (hdampingLower : ∀ index, lowerDamping ≤ (damping index).im) :
    IsUnit (1 - diagonal damping * baseMatrix).det := by
  apply isUnit_iff_ne_zero.mpr
  intro hdet
  obtain ⟨kernelVector, hkernelNonzero, hkernel⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff
      (M := 1 - diagonal damping * baseMatrix)).2 hdet
  let image : activeIndex → ℂ := baseMatrix *ᵥ kernelVector
  have hkernelRewrite :
      kernelVector - diagonal damping *ᵥ image = 0 := by
    simpa only [image, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec] using hkernel
  have hvector : kernelVector = diagonal damping *ᵥ image :=
    sub_eq_zero.mp hkernelRewrite
  have hvectorEntry (index : activeIndex) :
      kernelVector index = damping index * image index := by
    have hvalue := congrFun hvector index
    simpa [Matrix.mulVec, dotProduct, Matrix.diagonal] using hvalue
  have hquadratic :
      (∑ index, star (kernelVector index) * image index).im = 0 := by
    change (star kernelVector ⬝ᵥ baseMatrix *ᵥ kernelVector).im = 0
    exact hbaseMatrix.im_star_dotProduct_mulVec_self kernelVector
  have hentry (index : activeIndex) :
      (star (kernelVector index) * image index).im =
        -((damping index).im *
          ((image index).re ^ 2 + (image index).im ^ 2)) := by
    rw [hvectorEntry index]
    simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
  have hweightedZero :
      (∑ index, (damping index).im *
        ((image index).re ^ 2 + (image index).im ^ 2)) = 0 := by
    have hsumImaginary :
        (∑ index, star (kernelVector index) * image index).im =
          ∑ index, (star (kernelVector index) * image index).im := by
      exact map_sum Complex.imCLM _ _
    rw [hsumImaginary] at hquadratic
    simp_rw [hentry] at hquadratic
    rw [Finset.sum_neg_distrib] at hquadratic
    exact neg_eq_zero.mp hquadratic
  have htermNonneg (index : activeIndex) :
      0 ≤ (damping index).im *
        ((image index).re ^ 2 + (image index).im ^ 2) :=
    mul_nonneg (hlowerDamping.le.trans (hdampingLower index))
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have himageZero : image = 0 := by
    funext index
    have htermLe :
        (damping index).im *
          ((image index).re ^ 2 + (image index).im ^ 2) ≤ 0 := by
      calc
        (damping index).im *
            ((image index).re ^ 2 + (image index).im ^ 2) ≤
            ∑ other, (damping other).im *
              ((image other).re ^ 2 + (image other).im ^ 2) :=
          Finset.single_le_sum
            (fun other _ => htermNonneg other) (Finset.mem_univ index)
        _ = 0 := hweightedZero
    have hdampingPositive : 0 < (damping index).im :=
      lt_of_lt_of_le hlowerDamping (hdampingLower index)
    have hsquareZero :
        (image index).re ^ 2 + (image index).im ^ 2 = 0 :=
      (mul_eq_zero.mp (le_antisymm htermLe (htermNonneg index))).resolve_left
        (ne_of_gt hdampingPositive)
    apply Complex.ext
    · change (image index).re = 0
      nlinarith only [hsquareZero, sq_nonneg (image index).im]
    · change (image index).im = 0
      nlinarith only [hsquareZero, sq_nonneg (image index).re]
  apply hkernelNonzero
  rw [hvector, himageZero, Matrix.mulVec_zero]

open scoped MatrixOrder in
/-- Operator norm monotonicity on the positive cone of square matrices. -/
private theorem damping_positive_norm_mono
    {matrixIndex : Type*} [Fintype matrixIndex] [DecidableEq matrixIndex]
    (smallerMatrix largerMatrix : Matrix matrixIndex matrixIndex ℂ)
    (hsmallerNonneg : 0 ≤ smallerMatrix)
    (hmatrixLe : smallerMatrix ≤ largerMatrix) :
    ‖smallerMatrix‖ ≤ ‖largerMatrix‖ := by
  apply CStarAlgebra.norm_le_norm_of_le_of_nonneg <;> assumption

open scoped MatrixOrder in
/-- If `L* L ≥ 1`, then `‖T‖² ≤ ‖T* (L* L) T‖`. -/
private theorem damping_gram_norm_domination
    {siteIndex activeIndex : Type*}
    [Fintype siteIndex] [DecidableEq siteIndex]
    [Fintype activeIndex] [DecidableEq activeIndex]
    (recovery : Matrix siteIndex activeIndex ℂ)
    (transfer : Matrix activeIndex activeIndex ℂ)
    (hrecoveryLower : (recoveryᴴ * recovery - 1).PosSemidef) :
    ‖transfer‖ ^ 2 ≤
      ‖transferᴴ * (recoveryᴴ * recovery) * transfer‖ := by
  have hconjugated :
      (0 : Matrix activeIndex activeIndex ℂ) ≤
        transferᴴ * (recoveryᴴ * recovery - 1) * transfer :=
    star_left_conjugate_nonneg
      (Matrix.nonneg_iff_posSemidef.mpr hrecoveryLower) transfer
  have hcomparison :
      transferᴴ * transfer ≤
        transferᴴ * (recoveryᴴ * recovery) * transfer := by
    rw [Matrix.le_iff]
    apply Matrix.nonneg_iff_posSemidef.mp
    simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one] using hconjugated
  have htransferPositive :
      (0 : Matrix activeIndex activeIndex ℂ) ≤ transferᴴ * transfer :=
    star_mul_self_nonneg transfer
  calc
    ‖transfer‖ ^ 2 = ‖transferᴴ * transfer‖ := by
      rw [l2_opNorm_conjTranspose_mul_self]
      ring
    _ ≤ ‖transferᴴ * (recoveryᴴ * recovery) * transfer‖ :=
      damping_positive_norm_mono
        (transferᴴ * transfer)
        (transferᴴ * (recoveryᴴ * recovery) * transfer)
        htransferPositive hcomparison

/-- Let `B_A` be Hermitian, `L* L ≥ 1`, and let the imaginary parts of the damping be at least `lowerDamping >
0`. Then both damping denominators are invertible, and `B_A (1 - i L* L B_A)⁻¹` has norm at most one. -/
private theorem damping_coercive_inverse_control
    (lowerDamping : ℝ) (hlowerDamping : 0 < lowerDamping)
    (siteIndex activeIndex : Type)
    [Fintype siteIndex] [DecidableEq siteIndex]
    [Fintype activeIndex] [DecidableEq activeIndex]
    (baseMatrix : Matrix activeIndex activeIndex ℂ)
    (damping : activeIndex → ℂ)
    (recovery : Matrix siteIndex activeIndex ℂ)
    (hbaseMatrix : baseMatrix.IsHermitian)
    (hdampingLower : ∀ index, lowerDamping ≤ (damping index).im)
    (hrecoveryLower : (recoveryᴴ * recovery - 1).PosSemidef) :
    IsUnit (1 - diagonal damping * baseMatrix).det ∧
      IsUnit (1 - Complex.I • (recoveryᴴ * recovery * baseMatrix)).det ∧
      ‖baseMatrix * (1 - Complex.I • (recoveryᴴ * recovery * baseMatrix))⁻¹‖ ≤ 1 := by
  have hRecoveredHermitian :
      (recovery * baseMatrix * recoveryᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hbaseMatrix.eq, Matrix.mul_assoc]
  have hRecoveredUnit :=
    AndersonDiffusion.boltzmann_isUnit_det hRecoveredHermitian
  have htransferUnit :
      IsUnit (1 - Complex.I • (recoveryᴴ * recovery * baseMatrix)).det := by
    have hdetEquality :
        (1 - Complex.I • (recoveryᴴ * recovery * baseMatrix)).det =
          (1 - Complex.I • (recovery * baseMatrix * recoveryᴴ)).det := by
      rw [Matrix.mul_assoc recoveryᴴ, ← Matrix.smul_mul,
        det_one_sub_mul_comm, Matrix.mul_smul]
    rwa [hdetEquality]

  let transferMatrix : Matrix activeIndex activeIndex ℂ :=
    baseMatrix * (1 - Complex.I • (recoveryᴴ * recovery * baseMatrix))⁻¹

  have himaginaryIdentity :
      (2 * Complex.I)⁻¹ • (transferMatrix - transferMatrixᴴ) =
        transferMatrixᴴ * (recoveryᴴ * recovery) * transferMatrix :=
    (AndersonDiffusion.prop_5_4_damping baseMatrix recovery hbaseMatrix).2

  have htransferSquare : ‖transferMatrix‖ ^ 2 ≤ ‖transferMatrix‖ := by
    calc
      ‖transferMatrix‖ ^ 2 ≤
          ‖transferMatrixᴴ * (recoveryᴴ * recovery) * transferMatrix‖ :=
        damping_gram_norm_domination recovery transferMatrix hrecoveryLower
      _ = ‖(2 * Complex.I)⁻¹ • (transferMatrix - transferMatrixᴴ)‖ :=
        congrArg norm himaginaryIdentity.symm
      _ ≤ ‖transferMatrix‖ :=
        damping_imaginary_norm_le transferMatrix

  have htransferNorm : ‖transferMatrix‖ ≤ 1 := by
    nlinarith [norm_nonneg transferMatrix]

  exact ⟨damping_diagonal_isUnit lowerDamping hlowerDamping
    baseMatrix damping hbaseMatrix hdampingLower, htransferUnit, htransferNorm⟩

/-- Let `B_A` be Hermitian and `L* L ≥ 1`, let `L` and the diagonal damping `R` be bounded, and let the
imaginary parts of `R` be at least `lowerDamping > 0`. For `S = B_A (1 - R B_A)⁻¹`, `T = B_A (1 - i L* L
B_A)⁻¹` and `V = i L* L - R` the matrices `T`, `1 + T V` and `1 + V T` are bounded, and `T = S + T V S = S + S
V T`. -/
private theorem damping_transfer_control
    (lowerDamping upperDamping recoveryBound : ℝ)
    (hlowerDamping : 0 < lowerDamping) (hrecoveryBound : 1 ≤ recoveryBound)
    (siteIndex activeIndex : Type)
    [Fintype siteIndex] [DecidableEq siteIndex]
    [Fintype activeIndex] [DecidableEq activeIndex]
    (baseMatrix : Matrix activeIndex activeIndex ℂ)
    (damping : activeIndex → ℂ)
    (recovery : Matrix siteIndex activeIndex ℂ)
    (hbaseMatrix : baseMatrix.IsHermitian)
    (hdampingLower : ∀ index, lowerDamping ≤ (damping index).im)
    (hdampingUpper : ∀ index, ‖damping index‖ ≤ upperDamping)
    (hrecoveryLower : (recoveryᴴ * recovery - 1).PosSemidef)
    (hrecoveryUpper : ‖recovery‖ ≤ recoveryBound) :
    let dampedMatrix := baseMatrix * (1 - diagonal damping * baseMatrix)⁻¹
    let transferMatrix :=
      baseMatrix * (1 - Complex.I • (recoveryᴴ * recovery * baseMatrix))⁻¹
    let perturbation := Complex.I • (recoveryᴴ * recovery) - diagonal damping
    let bound := 1 + recoveryBound ^ 2 + |upperDamping|
    ‖transferMatrix‖ ≤ 1 ∧
      ‖1 + transferMatrix * perturbation‖ ≤ bound ∧
      ‖1 + perturbation * transferMatrix‖ ≤ bound ∧
      transferMatrix =
        dampedMatrix + transferMatrix * perturbation * dampedMatrix ∧
      transferMatrix =
        dampedMatrix + dampedMatrix * perturbation * transferMatrix := by
  let dampedMatrix : Matrix activeIndex activeIndex ℂ :=
    baseMatrix * (1 - diagonal damping * baseMatrix)⁻¹
  let transferMatrix : Matrix activeIndex activeIndex ℂ :=
    baseMatrix * (1 - Complex.I • (recoveryᴴ * recovery * baseMatrix))⁻¹
  let perturbation : Matrix activeIndex activeIndex ℂ :=
    Complex.I • (recoveryᴴ * recovery) - diagonal damping
  let bound : ℝ := 1 + recoveryBound ^ 2 + |upperDamping|
  change
    ‖transferMatrix‖ ≤ 1 ∧
      ‖1 + transferMatrix * perturbation‖ ≤ bound ∧
      ‖1 + perturbation * transferMatrix‖ ≤ bound ∧
      transferMatrix =
        dampedMatrix + transferMatrix * perturbation * dampedMatrix ∧
      transferMatrix =
        dampedMatrix + dampedMatrix * perturbation * transferMatrix

  obtain ⟨hdampedUnit, htransferUnit, htransferNorm⟩ :=
    damping_coercive_inverse_control lowerDamping hlowerDamping
      siteIndex activeIndex baseMatrix damping recovery
      hbaseMatrix hdampingLower hrecoveryLower

  have htransferUnit' :
      IsUnit
        (1 - (Complex.I • (recoveryᴴ * recovery)) * baseMatrix).det := by
    simpa only [smul_mul_assoc] using htransferUnit

  have hleft :
      transferMatrix =
        dampedMatrix + transferMatrix * perturbation * dampedMatrix := by
    simpa only [smul_mul_assoc] using
      damping_algebra_resolvent_identity
        baseMatrix (diagonal damping) (Complex.I • (recoveryᴴ * recovery))
        (1 - diagonal damping * baseMatrix)⁻¹
        (1 - (Complex.I • (recoveryᴴ * recovery)) * baseMatrix)⁻¹
        (Matrix.mul_nonsing_inv _ hdampedUnit)
        (Matrix.nonsing_inv_mul _ htransferUnit')

  have hreverse :
      dampedMatrix =
        transferMatrix +
          dampedMatrix *
            (diagonal damping - Complex.I • (recoveryᴴ * recovery)) *
            transferMatrix := by
    simpa only [smul_mul_assoc] using
      damping_algebra_resolvent_identity
        baseMatrix (Complex.I • (recoveryᴴ * recovery)) (diagonal damping)
        (1 - (Complex.I • (recoveryᴴ * recovery)) * baseMatrix)⁻¹
        (1 - diagonal damping * baseMatrix)⁻¹
        (Matrix.mul_nonsing_inv _ htransferUnit')
        (Matrix.nonsing_inv_mul _ hdampedUnit)

  have hnegativePerturbation :
      diagonal damping - Complex.I • (recoveryᴴ * recovery) = -perturbation := by
    dsimp [perturbation]
    abel

  have hreverseSub :
      dampedMatrix =
        transferMatrix - dampedMatrix * perturbation * transferMatrix := by
    simpa only [hnegativePerturbation, mul_neg, neg_mul, sub_eq_add_neg] using hreverse

  have hright :
      transferMatrix =
        dampedMatrix + dampedMatrix * perturbation * transferMatrix :=
    (sub_eq_iff_eq_add).mp hreverseSub.symm

  have hrecoveryNonneg : 0 ≤ recoveryBound :=
    le_trans zero_le_one hrecoveryBound

  have hdiagonalNorm : ‖diagonal damping‖ ≤ |upperDamping| := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg upperDamping)).2
      fun index => (hdampingUpper index).trans (le_abs_self upperDamping)

  have hgramNorm : ‖recoveryᴴ * recovery‖ ≤ recoveryBound ^ 2 := by
    calc
      ‖recoveryᴴ * recovery‖ ≤ ‖recoveryᴴ‖ * ‖recovery‖ :=
        l2_opNorm_mul _ _
      _ = ‖recovery‖ * ‖recovery‖ := by rw [l2_opNorm_conjTranspose]
      _ ≤ recoveryBound * recoveryBound :=
        mul_le_mul hrecoveryUpper hrecoveryUpper
          (norm_nonneg recovery) hrecoveryNonneg
      _ = recoveryBound ^ 2 := by ring

  have hperturbationNorm :
      ‖perturbation‖ ≤ recoveryBound ^ 2 + |upperDamping| := by
    calc
      ‖perturbation‖ ≤
          ‖Complex.I • (recoveryᴴ * recovery)‖ + ‖diagonal damping‖ :=
        norm_sub_le _ _
      _ = ‖recoveryᴴ * recovery‖ + ‖diagonal damping‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
      _ ≤ recoveryBound ^ 2 + |upperDamping| :=
        add_le_add hgramNorm hdiagonalNorm

  have honeNorm : ‖(1 : Matrix activeIndex activeIndex ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty activeIndex with hempty | hnonempty
    · letI := hempty
      have hone : (1 : Matrix activeIndex activeIndex ℂ) = 0 :=
        Subsingleton.elim _ _
      rw [hone, norm_zero]
      norm_num
    · letI := hnonempty
      exact le_of_eq (norm_one)

  have hleftNorm : ‖1 + transferMatrix * perturbation‖ ≤ bound := by
    calc
      ‖1 + transferMatrix * perturbation‖ ≤
          ‖(1 : Matrix activeIndex activeIndex ℂ)‖ +
            ‖transferMatrix * perturbation‖ :=
        norm_add_le _ _
      _ ≤ 1 + 1 * (recoveryBound ^ 2 + |upperDamping|) :=
        add_le_add honeNorm
          ((l2_opNorm_mul _ _).trans
            (mul_le_mul htransferNorm hperturbationNorm
              (norm_nonneg perturbation) zero_le_one))
      _ = bound := by dsimp [bound]; ring

  have hrightNorm : ‖1 + perturbation * transferMatrix‖ ≤ bound := by
    calc
      ‖1 + perturbation * transferMatrix‖ ≤
          ‖(1 : Matrix activeIndex activeIndex ℂ)‖ +
            ‖perturbation * transferMatrix‖ :=
        norm_add_le _ _
      _ ≤ 1 + (recoveryBound ^ 2 + |upperDamping|) * 1 :=
        add_le_add honeNorm
          ((l2_opNorm_mul _ _).trans
            (mul_le_mul hperturbationNorm htransferNorm
              (norm_nonneg transferMatrix) (by positivity)))
      _ = bound := by dsimp [bound]; ring

  exact ⟨htransferNorm, hleftNorm, hrightNorm, hleft, hright⟩

/-- Bounds for the Hilbert--Schmidt norms of the three terms of the commutator with `L T L*`. -/
private theorem damping_piece_estimates
    (lowerDamping upperDamping recoveryBound : ℝ)
    (hlowerDamping : 0 < lowerDamping) (hrecoveryBound : 1 ≤ recoveryBound)
    (siteIndex activeIndex : Type)
    [Fintype siteIndex] [DecidableEq siteIndex]
    [Fintype activeIndex] [DecidableEq activeIndex]
    (baseMatrix : Matrix activeIndex activeIndex ℂ)
    (damping : activeIndex → ℂ)
    (recovery : Matrix siteIndex activeIndex ℂ)
    (sitePhase : siteIndex → ℂ) (activePhase : activeIndex → ℂ)
    (errorBound : ℝ)
    (hbaseMatrix : baseMatrix.IsHermitian)
    (hdampingLower : ∀ index, lowerDamping ≤ (damping index).im)
    (hdampingUpper : ∀ index, ‖damping index‖ ≤ upperDamping)
    (hrecoveryLower : (recoveryᴴ * recovery - 1).PosSemidef)
    (hrecoveryUpper : ‖recovery‖ ≤ recoveryBound)
    (hforward :
      ‖diagonal sitePhase * recovery - recovery * diagonal activePhase‖ ≤ errorBound)
    (hbackward :
      ‖diagonal activePhase * recoveryᴴ - recoveryᴴ * diagonal sitePhase‖ ≤ errorBound) :
    let dampedMatrix := baseMatrix * (1 - diagonal damping * baseMatrix)⁻¹
    let transferMatrix :=
      baseMatrix * (1 - Complex.I • (recoveryᴴ * recovery * baseMatrix))⁻¹
    let bound := 1 + recoveryBound ^ 2 + |upperDamping|
    hsSq ((diagonal sitePhase * recovery - recovery * diagonal activePhase) *
          transferMatrix * recoveryᴴ) ≤
        (recoveryBound ^ 2 * bound ^ 2) *
          (errorBound ^ 2 * hsSq dampedMatrix) ∧
      hsSq (recovery *
          (diagonal activePhase * transferMatrix -
            transferMatrix * diagonal activePhase) * recoveryᴴ) ≤
        (2 * recoveryBound ^ 4 * bound ^ 4) *
            hsSq (diagonal activePhase * dampedMatrix -
              dampedMatrix * diagonal activePhase) +
          (8 * recoveryBound ^ 6 * bound ^ 2) *
            (errorBound ^ 2 * hsSq dampedMatrix) ∧
      hsSq (recovery * transferMatrix *
          (diagonal activePhase * recoveryᴴ - recoveryᴴ * diagonal sitePhase)) ≤
        (recoveryBound ^ 2 * bound ^ 2) *
          (errorBound ^ 2 * hsSq dampedMatrix) := by
  let dampedMatrix : Matrix activeIndex activeIndex ℂ :=
    baseMatrix * (1 - diagonal damping * baseMatrix)⁻¹
  let transferMatrix : Matrix activeIndex activeIndex ℂ :=
    baseMatrix * (1 - Complex.I • (recoveryᴴ * recovery * baseMatrix))⁻¹
  let perturbation : Matrix activeIndex activeIndex ℂ :=
    Complex.I • (recoveryᴴ * recovery) - diagonal damping
  let bound : ℝ := 1 + recoveryBound ^ 2 + |upperDamping|
  let activeMultiplier : Matrix activeIndex activeIndex ℂ := diagonal activePhase
  let commDamped : Matrix activeIndex activeIndex ℂ :=
    activeMultiplier * dampedMatrix - dampedMatrix * activeMultiplier
  let commPerturbation : Matrix activeIndex activeIndex ℂ :=
    activeMultiplier * perturbation - perturbation * activeMultiplier

  have hcontrol := damping_transfer_control
    lowerDamping upperDamping recoveryBound hlowerDamping hrecoveryBound
    siteIndex activeIndex baseMatrix damping recovery
    hbaseMatrix hdampingLower hdampingUpper hrecoveryLower hrecoveryUpper
  change
    ‖transferMatrix‖ ≤ 1 ∧
      ‖1 + transferMatrix * perturbation‖ ≤ bound ∧
      ‖1 + perturbation * transferMatrix‖ ≤ bound ∧
      transferMatrix =
        dampedMatrix + transferMatrix * perturbation * dampedMatrix ∧
      transferMatrix =
        dampedMatrix + dampedMatrix * perturbation * transferMatrix at hcontrol
  rcases hcontrol with
    ⟨htransferNorm, hleftNorm, hrightNorm, hleft, hright⟩

  have hconjRecoveryNorm : ‖recoveryᴴ‖ ≤ recoveryBound := by
    simpa only [l2_opNorm_conjTranspose] using hrecoveryUpper

  have hperturbationComm :
      ‖commPerturbation‖ ≤ 2 * errorBound * recoveryBound :=
    damping_perturbation_commutator_bound recovery damping sitePhase activePhase
      errorBound recoveryBound hrecoveryUpper hforward hbackward

  have htransferFactor :
      transferMatrix = (1 + transferMatrix * perturbation) * dampedMatrix := by
    simpa only [add_mul, one_mul] using hleft

  have htransferEnergy :
      hsSq transferMatrix ≤ bound ^ 2 * hsSq dampedMatrix := by
    calc
      hsSq transferMatrix =
          hsSq ((1 + transferMatrix * perturbation) * dampedMatrix) :=
        congrArg hsSq htransferFactor
      _ ≤ bound ^ 2 * hsSq dampedMatrix :=
        damping_hsSq_mul_bound _ dampedMatrix bound hleftNorm

  have hfirst :
      hsSq ((diagonal sitePhase * recovery - recovery * diagonal activePhase) *
          transferMatrix * recoveryᴴ) ≤
        (recoveryBound ^ 2 * bound ^ 2) *
          (errorBound ^ 2 * hsSq dampedMatrix) := by
    calc
      hsSq ((diagonal sitePhase * recovery - recovery * diagonal activePhase) *
          transferMatrix * recoveryᴴ) ≤
          (errorBound ^ 2 * recoveryBound ^ 2) * hsSq transferMatrix :=
        damping_hsSq_sandwich_bound _ transferMatrix recoveryᴴ
          errorBound recoveryBound hforward hconjRecoveryNorm
      _ ≤ (errorBound ^ 2 * recoveryBound ^ 2) *
          (bound ^ 2 * hsSq dampedMatrix) :=
        mul_le_mul_of_nonneg_left htransferEnergy
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (recoveryBound ^ 2 * bound ^ 2) *
          (errorBound ^ 2 * hsSq dampedMatrix) := by ring

  have hlast :
      hsSq (recovery * transferMatrix *
          (diagonal activePhase * recoveryᴴ - recoveryᴴ * diagonal sitePhase)) ≤
        (recoveryBound ^ 2 * bound ^ 2) *
          (errorBound ^ 2 * hsSq dampedMatrix) := by
    calc
      hsSq (recovery * transferMatrix *
          (diagonal activePhase * recoveryᴴ - recoveryᴴ * diagonal sitePhase)) ≤
          (recoveryBound ^ 2 * errorBound ^ 2) * hsSq transferMatrix :=
        damping_hsSq_sandwich_bound recovery transferMatrix _
          recoveryBound errorBound hrecoveryUpper hbackward
      _ ≤ (recoveryBound ^ 2 * errorBound ^ 2) *
          (bound ^ 2 * hsSq dampedMatrix) :=
        mul_le_mul_of_nonneg_left htransferEnergy
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (recoveryBound ^ 2 * bound ^ 2) *
          (errorBound ^ 2 * hsSq dampedMatrix) := by ring

  have hmainTerm :
      hsSq ((1 + transferMatrix * perturbation) * commDamped *
          (1 + perturbation * transferMatrix)) ≤
        bound ^ 4 * hsSq commDamped := by
    calc
      hsSq ((1 + transferMatrix * perturbation) * commDamped *
          (1 + perturbation * transferMatrix)) ≤
          (bound ^ 2 * bound ^ 2) * hsSq commDamped :=
        damping_hsSq_sandwich_bound _ commDamped _ bound bound hleftNorm hrightNorm
      _ = bound ^ 4 * hsSq commDamped := by ring

  have herrorTerm :
      hsSq (transferMatrix * commPerturbation * transferMatrix) ≤
        (4 * recoveryBound ^ 2 * bound ^ 2) *
          (errorBound ^ 2 * hsSq dampedMatrix) := by
    calc
      hsSq (transferMatrix * commPerturbation * transferMatrix) =
          hsSq (transferMatrix * (commPerturbation * transferMatrix)) := by
        rw [Matrix.mul_assoc]
      _ ≤ 1 ^ 2 * hsSq (commPerturbation * transferMatrix) :=
        damping_hsSq_mul_bound transferMatrix
          (commPerturbation * transferMatrix) 1 htransferNorm
      _ ≤ (2 * errorBound * recoveryBound) ^ 2 * hsSq transferMatrix := by
        simpa only [one_pow, one_mul] using
          damping_hsSq_mul_bound commPerturbation transferMatrix
            (2 * errorBound * recoveryBound) hperturbationComm
      _ ≤ (2 * errorBound * recoveryBound) ^ 2 *
          (bound ^ 2 * hsSq dampedMatrix) :=
        mul_le_mul_of_nonneg_left htransferEnergy (sq_nonneg _)
      _ = (4 * recoveryBound ^ 2 * bound ^ 2) *
          (errorBound ^ 2 * hsSq dampedMatrix) := by ring

  have hactiveBound :
      hsSq (activeMultiplier * transferMatrix - transferMatrix * activeMultiplier) ≤
        (2 * bound ^ 4) * hsSq commDamped +
          (8 * recoveryBound ^ 2 * bound ^ 2) *
            (errorBound ^ 2 * hsSq dampedMatrix) := by
    calc
      hsSq (activeMultiplier * transferMatrix - transferMatrix * activeMultiplier) =
          hsSq ((1 + transferMatrix * perturbation) * commDamped *
              (1 + perturbation * transferMatrix) +
            transferMatrix * commPerturbation * transferMatrix) :=
        congrArg hsSq
          (damping_resolvent_commutator dampedMatrix transferMatrix perturbation
            activeMultiplier hleft hright)
      _ ≤ 2 *
          (hsSq ((1 + transferMatrix * perturbation) * commDamped *
              (1 + perturbation * transferMatrix)) +
            hsSq (transferMatrix * commPerturbation * transferMatrix)) :=
        damping_hsSq_add_two _ _
      _ ≤ 2 *
          (bound ^ 4 * hsSq commDamped +
            (4 * recoveryBound ^ 2 * bound ^ 2) *
              (errorBound ^ 2 * hsSq dampedMatrix)) :=
        mul_le_mul_of_nonneg_left (add_le_add hmainTerm herrorTerm) (by norm_num)
      _ = (2 * bound ^ 4) * hsSq commDamped +
          (8 * recoveryBound ^ 2 * bound ^ 2) *
            (errorBound ^ 2 * hsSq dampedMatrix) := by ring

  have hmiddle :
      hsSq (recovery *
          (activeMultiplier * transferMatrix - transferMatrix * activeMultiplier) *
          recoveryᴴ) ≤
        (2 * recoveryBound ^ 4 * bound ^ 4) * hsSq commDamped +
          (8 * recoveryBound ^ 6 * bound ^ 2) *
            (errorBound ^ 2 * hsSq dampedMatrix) := by
    calc
      hsSq (recovery *
          (activeMultiplier * transferMatrix - transferMatrix * activeMultiplier) *
          recoveryᴴ) ≤
          (recoveryBound ^ 2 * recoveryBound ^ 2) *
            hsSq (activeMultiplier * transferMatrix -
              transferMatrix * activeMultiplier) :=
        damping_hsSq_sandwich_bound recovery _ recoveryᴴ
          recoveryBound recoveryBound hrecoveryUpper hconjRecoveryNorm
      _ ≤ (recoveryBound ^ 2 * recoveryBound ^ 2) *
          ((2 * bound ^ 4) * hsSq commDamped +
            (8 * recoveryBound ^ 2 * bound ^ 2) *
              (errorBound ^ 2 * hsSq dampedMatrix)) :=
        mul_le_mul_of_nonneg_left hactiveBound
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (2 * recoveryBound ^ 4 * bound ^ 4) * hsSq commDamped +
          (8 * recoveryBound ^ 6 * bound ^ 2) *
            (errorBound ^ 2 * hsSq dampedMatrix) := by ring

  exact ⟨hfirst, hmiddle, hlast⟩

/-- The commutator of `𝒢` with a phase is bounded in the Hilbert--Schmidt norm by the commutator of
`S` and by the norm of `S` times the bound `κ` for the commutator of the phase with `L`. -/
theorem damping_commutator (p P Λ : ℝ) (hp : 0 < p) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n a : Type) [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
      (BA : Matrix a a ℂ) (R : a → ℂ) (L : Matrix n a ℂ) (fn : n → ℂ) (fa : a → ℂ) (κ : ℝ),
      BA.IsHermitian → (∀ i, p ≤ (R i).im) → (∀ i, ‖R i‖ ≤ P) → (Lᴴ * L - 1).PosSemidef →
      ‖L‖ ≤ Λ → (∀ i, ‖fn i‖ ≤ 1) → (∀ i, ‖fa i‖ ≤ 1) →
      ‖diagonal fn * L - L * diagonal fa‖ ≤ κ →
      ‖diagonal fa * Lᴴ - Lᴴ * diagonal fn‖ ≤ κ →
      let S := BA * (1 - diagonal R * BA)⁻¹
      let G := cayley Complex.I (L * BA * Lᴴ)
      hsSq (diagonal fn * G - G * diagonal fn) ≤
        C * (hsSq (diagonal fa * S - S * diagonal fa) + κ ^ 2 * hsSq S) := by
  let bound : ℝ := 1 + Λ ^ 2 + |P|
  have hrecoveryPos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hboundPos : 0 < bound := by
    dsimp [bound]
    positivity
  refine ⟨6 * Λ ^ 4 * bound ^ 4 + 6 * Λ ^ 2 * bound ^ 2 +
    24 * Λ ^ 6 * bound ^ 2, by positivity, ?_⟩
  intro n a _ _ _ _ BA R L fn fa κ
    hbaseMatrix hdampingLower hdampingUpper hrecoveryLower hrecoveryUpper
    hsitePhase hactivePhase hforward hbackward
  let dampedMatrix : Matrix a a ℂ := BA * (1 - diagonal R * BA)⁻¹
  let transferMatrix : Matrix a a ℂ :=
    BA * (1 - Complex.I • (Lᴴ * L * BA))⁻¹
  let firstTerm : Matrix n n ℂ :=
    (diagonal fn * L - L * diagonal fa) * transferMatrix * Lᴴ
  let middleTerm : Matrix n n ℂ :=
    L * (diagonal fa * transferMatrix - transferMatrix * diagonal fa) * Lᴴ
  let lastTerm : Matrix n n ℂ :=
    L * transferMatrix * (diagonal fa * Lᴴ - Lᴴ * diagonal fn)
  let commEnergy : ℝ :=
    hsSq (diagonal fa * dampedMatrix - dampedMatrix * diagonal fa)
  let errorEnergy : ℝ := κ ^ 2 * hsSq dampedMatrix

  have hpieceBounds := damping_piece_estimates p P Λ hp hΛ n a BA R L fn fa κ
    hbaseMatrix hdampingLower hdampingUpper hrecoveryLower hrecoveryUpper
    hforward hbackward
  change
    hsSq firstTerm ≤ (Λ ^ 2 * bound ^ 2) * errorEnergy ∧
      hsSq middleTerm ≤
        (2 * Λ ^ 4 * bound ^ 4) * commEnergy +
          (8 * Λ ^ 6 * bound ^ 2) * errorEnergy ∧
      hsSq lastTerm ≤ (Λ ^ 2 * bound ^ 2) * errorEnergy at hpieceBounds
  rcases hpieceBounds with ⟨hfirstBound, hmiddleBound, hlastBound⟩

  have hcommEnergyNonneg : 0 ≤ commEnergy :=
    damping_hsSq_nonneg
      (diagonal fa * dampedMatrix - dampedMatrix * diagonal fa)
  have herrorEnergyNonneg : 0 ≤ errorEnergy :=
    mul_nonneg (sq_nonneg κ) (damping_hsSq_nonneg dampedMatrix)

  change hsSq
      (diagonal fn * cayley Complex.I (L * BA * Lᴴ) -
        cayley Complex.I (L * BA * Lᴴ) * diagonal fn) ≤ _
  rw [(AndersonDiffusion.prop_5_4_damping BA L hbaseMatrix).1]
  change hsSq
      (diagonal fn * (L * transferMatrix * Lᴴ) -
        (L * transferMatrix * Lᴴ) * diagonal fn) ≤ _
  rw [damping_recovery_commutator L transferMatrix (diagonal fn) (diagonal fa)]
  change hsSq (firstTerm + middleTerm + lastTerm) ≤
    (6 * Λ ^ 4 * bound ^ 4 + 6 * Λ ^ 2 * bound ^ 2 +
      24 * Λ ^ 6 * bound ^ 2) * (commEnergy + errorEnergy)

  have hcrossComm :
      0 ≤ (6 * Λ ^ 2 * bound ^ 2 + 24 * Λ ^ 6 * bound ^ 2) * commEnergy :=
    mul_nonneg (by positivity) hcommEnergyNonneg
  have hcrossError :
      0 ≤ (6 * Λ ^ 4 * bound ^ 4) * errorEnergy :=
    mul_nonneg (by positivity) herrorEnergyNonneg
  calc
    hsSq (firstTerm + middleTerm + lastTerm) ≤
        3 * (hsSq firstTerm + hsSq middleTerm + hsSq lastTerm) :=
      damping_hsSq_add_three firstTerm middleTerm lastTerm
    _ ≤ 3 *
        ((Λ ^ 2 * bound ^ 2) * errorEnergy +
          ((2 * Λ ^ 4 * bound ^ 4) * commEnergy +
            (8 * Λ ^ 6 * bound ^ 2) * errorEnergy) +
          (Λ ^ 2 * bound ^ 2) * errorEnergy) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hfirstBound hmiddleBound) hlastBound)
        (by norm_num)
    _ ≤ (6 * Λ ^ 4 * bound ^ 4 + 6 * Λ ^ 2 * bound ^ 2 +
        24 * Λ ^ 6 * bound ^ 2) * (commEnergy + errorEnergy) := by
      nlinarith only [hcrossComm, hcrossError]

end AndersonDiffusion.Fixed
