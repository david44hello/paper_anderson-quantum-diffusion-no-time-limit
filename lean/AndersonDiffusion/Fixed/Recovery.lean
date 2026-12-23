-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Complex.Basic

/-!
# Lemma 5.1: local recovery of the terminal sites

On the torus `(ℤ/L)ᵈ`, the nearest-neighbour equation at `x + e` is solved for the value at `x`.
Repeating this at terminal sites expresses the values at the recovered sites through the values at
nearby active sites, up to a multiple of the operator. The result is `Π = Lam P + J (H - E)` as in
(5.2), with matrices of bounded range and bounded norm.
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1600000

/-- The nearest-neighbour matrix on the torus with the real potential `v` on the diagonal. -/
noncomputable def torusMatrix {d L : ℕ} (v : (Fin d → ZMod L) → ℝ) :
    Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ := fun x y =>
  -(∑ j : Fin d, ((if y = x + Pi.single j 1 then (1 : ℂ) else 0) +
      (if y = x - Pi.single j 1 then (1 : ℂ) else 0))) + (if x = y then (v x : ℂ) else 0)

/-- The sites `x + e_{j₀}`, `x + e_{j₀} + e_j` for every `j`, and `x + e_{j₀} - e_j` for `j ≠ j₀`. On a torus
of side at least 3 these are all sites whose values appear in the equation at `x + e_{j₀}`, but for `x`. -/
def successors {d L : ℕ} (j₀ : Fin d) (x : Fin d → ZMod L) : Set (Fin d → ZMod L) :=
  {y | y = x + Pi.single j₀ 1 ∨ ∃ j : Fin d,
    y = x + Pi.single j₀ 1 + Pi.single j 1 ∨ (y = x + Pi.single j₀ 1 - Pi.single j 1 ∧ j ≠ j₀)}

/-- `k` is reached from `i` by at most `r` unit steps. -/
def within {d L : ℕ} (r : ℕ) (i k : Fin d → ZMod L) : Prop :=
  ∃ s : Fin d → ℤ, (∑ j, |s j|) ≤ r ∧ k = i + fun j => ((s j : ℤ) : ZMod L)

private lemma within_refl {dimension modulus : ℕ}
    (source : Fin dimension → ZMod modulus) :
    within 0 source source := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · simp
  · ext coordinate
    simp

private lemma within_mono {dimension modulus smallRadius largeRadius : ℕ}
    {source target : Fin dimension → ZMod modulus}
    (radiusLe : smallRadius ≤ largeRadius)
    (reachable : within smallRadius source target) :
    within largeRadius source target := by
  rcases reachable with ⟨steps, stepBound, endpoint⟩
  exact ⟨steps, le_trans stepBound (Int.ofNat_le.mpr radiusLe), endpoint⟩

private lemma within_symm {dimension modulus radius : ℕ}
    {source target : Fin dimension → ZMod modulus}
    (reachable : within radius source target) :
    within radius target source := by
  rcases reachable with ⟨steps, stepBound, endpoint⟩
  refine ⟨fun coordinate => -steps coordinate, ?_, ?_⟩
  · simpa only [abs_neg] using stepBound
  · rw [endpoint]
    ext coordinate
    simp [Pi.add_apply, Int.cast_neg, add_assoc]

private lemma within_trans {dimension modulus firstRadius secondRadius : ℕ}
    {source middle target : Fin dimension → ZMod modulus}
    (firstReachable : within firstRadius source middle)
    (secondReachable : within secondRadius middle target) :
    within (firstRadius + secondRadius) source target := by
  rcases firstReachable with ⟨firstSteps, firstBound, firstEndpoint⟩
  rcases secondReachable with ⟨secondSteps, secondBound, secondEndpoint⟩
  refine ⟨fun coordinate => firstSteps coordinate + secondSteps coordinate, ?_, ?_⟩
  · calc
      (∑ coordinate, |firstSteps coordinate + secondSteps coordinate|) ≤
          ∑ coordinate, (|firstSteps coordinate| + |secondSteps coordinate|) :=
        Finset.sum_le_sum (fun coordinate _ => abs_add_le _ _)
      _ = (∑ coordinate, |firstSteps coordinate|) +
          ∑ coordinate, |secondSteps coordinate| := by
        rw [Finset.sum_add_distrib]
      _ ≤ (firstRadius : ℤ) + (secondRadius : ℤ) :=
        add_le_add firstBound secondBound
      _ = ((firstRadius + secondRadius : ℕ) : ℤ) := by simp
  · rw [secondEndpoint, firstEndpoint]
    ext coordinate
    simp only [Pi.add_apply, Int.cast_add, add_assoc]

private lemma within_add_single {dimension modulus : ℕ}
    (source : Fin dimension → ZMod modulus) (coordinate : Fin dimension) :
    within 1 source (source + Pi.single coordinate 1) := by
  classical
  refine ⟨Pi.single coordinate (1 : ℤ), ?_, ?_⟩
  · simp [Pi.single_apply, apply_ite]
  · ext index
    by_cases coordinateEq : coordinate = index
    · subst index
      simp
    · simp [Pi.single_apply, coordinateEq, Ne.symm coordinateEq]

private lemma within_sub_single {dimension modulus : ℕ}
    (source : Fin dimension → ZMod modulus) (coordinate : Fin dimension) :
    within 1 source (source - Pi.single coordinate 1) := by
  classical
  refine ⟨Pi.single coordinate (-1 : ℤ), ?_, ?_⟩
  · simp [Pi.single_apply, apply_ite]
  · ext index
    by_cases coordinateEq : coordinate = index
    · subst index
      simp [sub_eq_add_neg]
    · simp [Pi.single_apply, coordinateEq, Ne.symm coordinateEq]

private lemma within_of_successor {dimension modulus : ℕ}
    (direction : Fin dimension) {source target : Fin dimension → ZMod modulus}
    (successorMembership : target ∈ successors direction source) :
    within 2 source target := by
  rcases successorMembership with
    rowEquality | ⟨coordinate, forwardEquality | ⟨backwardEquality, _⟩⟩
  · rw [rowEquality]
    exact within_mono (by decide : 1 ≤ 2) (within_add_single source direction)
  · rw [forwardEquality]
    exact within_trans (within_add_single source direction)
      (within_add_single (source + Pi.single direction 1) coordinate)
  · rw [backwardEquality]
    exact within_trans (within_add_single source direction)
      (within_sub_single (source + Pi.single direction 1) coordinate)

/-- A nonzero entry is on the diagonal or at a nearest neighbour. -/
private lemma torusMatrix_nonzero_support {dimension modulus : ℕ}
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (source target : Fin dimension → ZMod modulus)
    (entryNonzero : torusMatrix potential source target ≠ 0) :
    target = source ∨ ∃ coordinate : Fin dimension,
      target = source + Pi.single coordinate 1 ∨
        target = source - Pi.single coordinate 1 := by
  classical
  by_cases diagonalEquality : target = source
  · exact Or.inl diagonalEquality
  · right
    by_contra noNeighbour
    have positiveAbsent (coordinate : Fin dimension) :
        target ≠ source + Pi.single coordinate 1 := by
      intro neighbourEquality
      exact noNeighbour ⟨coordinate, Or.inl neighbourEquality⟩
    have negativeAbsent (coordinate : Fin dimension) :
        target ≠ source - Pi.single coordinate 1 := by
      intro neighbourEquality
      exact noNeighbour ⟨coordinate, Or.inr neighbourEquality⟩
    apply entryNonzero
    simp [torusMatrix, positiveAbsent, negativeAbsent, Ne.symm diagonalEquality]

/-- Removing the pivot from the shifted row leaves only successors. -/
private lemma torusMatrix_off_pivot_successor {dimension modulus : ℕ}
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (source target : Fin dimension → ZMod modulus)
    (targetNeSource : target ≠ source)
    (entryNonzero :
      torusMatrix potential (source + Pi.single direction 1) target ≠ 0) :
    target ∈ successors direction source := by
  rcases torusMatrix_nonzero_support potential
      (source + Pi.single direction 1) target entryNonzero with
    rowEquality | ⟨coordinate, forwardEquality | backwardEquality⟩
  · exact Or.inl rowEquality
  · exact Or.inr ⟨coordinate, Or.inl forwardEquality⟩
  · refine Or.inr ⟨coordinate, Or.inr ⟨backwardEquality, ?_⟩⟩
    intro sameDirection
    apply targetNeSource
    simpa [sameDirection] using backwardEquality

private lemma torusMatrix_off_pivot_within {dimension modulus : ℕ}
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (source target : Fin dimension → ZMod modulus)
    (targetNeSource : target ≠ source)
    (entryNonzero :
      torusMatrix potential (source + Pi.single direction 1) target ≠ 0) :
    within 2 source target := by
  exact within_of_successor direction
    (torusMatrix_off_pivot_successor potential direction source target
      targetNeSource entryNonzero)

/-- The sum of entry norms in a row is bounded independently of the modulus. -/
private lemma torusMatrix_row_sum_norm_le
    {dimension modulus : ℕ} [NeZero modulus]
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (potentialBound : ℝ)
    (potentialEstimate : ∀ site, |potential site| ≤ potentialBound)
    (source : Fin dimension → ZMod modulus) :
    (∑ target, ‖torusMatrix potential source target‖) ≤
      2 * (dimension : ℝ) + potentialBound := by
  classical
  have entryEstimate (target : Fin dimension → ZMod modulus) :
      ‖torusMatrix potential source target‖ ≤
        (∑ coordinate : Fin dimension,
          ((if target = source + Pi.single coordinate 1 then (1 : ℝ) else 0) +
            (if target = source - Pi.single coordinate 1 then (1 : ℝ) else 0))) +
          (if source = target then |potential source| else 0) := by
    let forwardTerm (coordinate : Fin dimension) : ℂ :=
      if target = source + Pi.single coordinate 1 then 1 else 0
    let backwardTerm (coordinate : Fin dimension) : ℂ :=
      if target = source - Pi.single coordinate 1 then 1 else 0
    let diagonalTerm : ℂ :=
      if source = target then (potential source : ℂ) else 0
    have forwardNorm (coordinate : Fin dimension) :
        ‖forwardTerm coordinate‖ =
          if target = source + Pi.single coordinate 1 then (1 : ℝ) else 0 := by
      by_cases neighbourEquality : target = source + Pi.single coordinate 1
      · simp [forwardTerm, neighbourEquality]
      · simp [forwardTerm, neighbourEquality]
    have backwardNorm (coordinate : Fin dimension) :
        ‖backwardTerm coordinate‖ =
          if target = source - Pi.single coordinate 1 then (1 : ℝ) else 0 := by
      by_cases neighbourEquality : target = source - Pi.single coordinate 1
      · simp [backwardTerm, neighbourEquality]
      · simp [backwardTerm, neighbourEquality]
    have diagonalNorm :
        ‖diagonalTerm‖ = if source = target then |potential source| else 0 := by
      by_cases diagonalEquality : source = target
      · simp [diagonalTerm, diagonalEquality, Complex.norm_real, Real.norm_eq_abs]
      · simp [diagonalTerm, diagonalEquality]
    have sumEstimate :
        ‖∑ coordinate : Fin dimension,
          (forwardTerm coordinate + backwardTerm coordinate)‖ ≤
          ∑ coordinate : Fin dimension,
            (‖forwardTerm coordinate‖ + ‖backwardTerm coordinate‖) := by
      calc
        _ ≤ ∑ coordinate : Fin dimension,
            ‖forwardTerm coordinate + backwardTerm coordinate‖ :=
          norm_sum_le _ _
        _ ≤ _ :=
          Finset.sum_le_sum (fun coordinate _ => norm_add_le _ _)
    calc
      ‖torusMatrix potential source target‖ =
          ‖-(∑ coordinate : Fin dimension,
              (forwardTerm coordinate + backwardTerm coordinate)) + diagonalTerm‖ := rfl
      _ ≤ ‖-(∑ coordinate : Fin dimension,
              (forwardTerm coordinate + backwardTerm coordinate))‖ + ‖diagonalTerm‖ :=
        norm_add_le _ _
      _ = ‖∑ coordinate : Fin dimension,
              (forwardTerm coordinate + backwardTerm coordinate)‖ + ‖diagonalTerm‖ := by
        rw [norm_neg]
      _ ≤ (∑ coordinate : Fin dimension,
              (‖forwardTerm coordinate‖ + ‖backwardTerm coordinate‖)) + ‖diagonalTerm‖ :=
        add_le_add sumEstimate (le_refl ‖diagonalTerm‖)
      _ = _ := by
        simp only [forwardNorm, backwardNorm, diagonalNorm]
  calc
    (∑ target, ‖torusMatrix potential source target‖) ≤
        ∑ target,
          ((∑ coordinate : Fin dimension,
              ((if target = source + Pi.single coordinate 1 then (1 : ℝ) else 0) +
                (if target = source - Pi.single coordinate 1 then (1 : ℝ) else 0))) +
            (if source = target then |potential source| else 0)) :=
      Finset.sum_le_sum (fun target _ => entryEstimate target)
    _ = 2 * (dimension : ℝ) + |potential source| := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp [Finset.sum_add_distrib, mul_comm] <;> ring
    _ ≤ 2 * (dimension : ℝ) + potentialBound :=
      add_le_add (le_refl (2 * (dimension : ℝ))) (potentialEstimate source)

/-- For modulus at least three, the shifted row has pivot coefficient exactly `-1`. -/
private lemma torusMatrix_pivot {dimension modulus : ℕ}
    [NeZero modulus]
    (modulusLower : 3 ≤ modulus)
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (source : Fin dimension → ZMod modulus) :
    torusMatrix potential (source + Pi.single direction 1) source = -1 := by
  classical
  have smallCastNonzero (value : ℕ) (valuePositive : 0 < value)
      (valueSmall : value < modulus) : (value : ZMod modulus) ≠ 0 := by
    intro castEquality
    have valueZero : value = 0 := by
      calc
        value = (value : ZMod modulus).val :=
          (ZMod.val_natCast_of_lt valueSmall).symm
        _ = (0 : ZMod modulus).val := congrArg ZMod.val castEquality
        _ = 0 := by simp
    omega
  have oneNonzero : (1 : ZMod modulus) ≠ 0 := by
    simpa using smallCastNonzero 1 (by omega) (by omega)
  have twoNonzero : (2 : ZMod modulus) ≠ 0 := by
    simpa using smallCastNonzero 2 (by omega) (by omega)
  have noFixedAdd (coordinateValue increment : ZMod modulus)
      (incrementNonzero : increment ≠ 0) :
      coordinateValue ≠ coordinateValue + increment := by
    intro fixedEquality
    have cancellationEquality :
        coordinateValue + (0 : ZMod modulus) = coordinateValue + increment := by
      simpa only [add_zero] using fixedEquality
    exact incrementNonzero (add_left_cancel cancellationEquality).symm
  have shiftedNeSource :
      source + Pi.single direction (1 : ZMod modulus) ≠ source := by
    intro shiftedEquality
    apply noFixedAdd (source direction) 1 oneNonzero
    simpa using (congrFun shiftedEquality direction).symm
  have forwardAbsent (coordinate : Fin dimension) :
      source ≠ source + Pi.single direction 1 + Pi.single coordinate 1 := by
    intro forwardEquality
    by_cases sameDirection : coordinate = direction
    · apply noFixedAdd (source direction) 2 twoNonzero
      calc
        source direction = source direction + 1 + 1 := by
          simpa [Pi.single_apply, sameDirection] using
            congrFun forwardEquality direction
        _ = source direction + 2 := by ring
    · apply noFixedAdd (source direction) 1 oneNonzero
      simpa [Pi.single_apply, sameDirection, Ne.symm sameDirection] using
        congrFun forwardEquality direction
  have backwardAbsent (coordinate : Fin dimension)
      (differentDirection : coordinate ≠ direction) :
      source ≠ source + Pi.single direction 1 - Pi.single coordinate 1 := by
    intro backwardEquality
    apply noFixedAdd (source direction) 1 oneNonzero
    simpa [Pi.single_apply, differentDirection, Ne.symm differentDirection] using
      congrFun backwardEquality direction
  have backwardCharacterization (coordinate : Fin dimension) :
      (source = source + Pi.single direction 1 - Pi.single coordinate 1) ↔
        coordinate = direction := by
    constructor
    · intro backwardEquality
      by_contra differentDirection
      exact backwardAbsent coordinate differentDirection backwardEquality
    · intro sameDirection
      subst coordinate
      simp
  simp [torusMatrix, shiftedNeSource, forwardAbsent, backwardCharacterization]

attribute [local instance] Classical.propDecidable

/-- If the entry of the operator at the pivot is `-1`, the equation of this row expresses the value
at the pivot through the other values of the row. -/
private lemma recovery_row_identity {indexType : Type*} [Fintype indexType]
    (operator : Matrix indexType indexType ℂ)
    (rowSite pivotSite : indexType)
    (pivotEntry : operator rowSite pivotSite = -1)
    (vector : indexType → ℂ) :
    vector pivotSite = -(operator.mulVec vector rowSite) +
      ∑ column, if column = pivotSite then 0 else
        operator rowSite column * vector column := by
  classical
  have rowEquation :
      operator.mulVec vector rowSite =
        -vector pivotSite +
          ∑ column, if column = pivotSite then 0 else
            operator rowSite column * vector column := by
    change (∑ column, operator rowSite column * vector column) = _
    calc
      _ = ∑ column,
          ((if column = pivotSite then -vector pivotSite else 0) +
            (if column = pivotSite then 0 else
              operator rowSite column * vector column)) := by
        apply Finset.sum_congr rfl
        intro column columnMembership
        by_cases columnEquality : column = pivotSite
        · subst column
          simp [pivotEntry]
        · simp [columnEquality]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp
  rw [rowEquation]
  ring

/-- The nearest-neighbour equation solved for the value at the pivot site. -/
private lemma torusMatrix_recovery_row_identity
    {dimension modulus : ℕ} [NeZero modulus]
    (modulusLower : 3 ≤ modulus)
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (source : Fin dimension → ZMod modulus)
    (vector : (Fin dimension → ZMod modulus) → ℂ) :
    vector source =
      -((torusMatrix potential).mulVec vector (source + Pi.single direction 1)) +
        ∑ target, if target = source then 0 else
          torusMatrix potential (source + Pi.single direction 1) target * vector target := by
  classical
  convert recovery_row_identity (torusMatrix potential)
    (source + Pi.single direction 1) source
    (torusMatrix_pivot modulusLower potential direction source) vector using 1 <;>
    congr 1 <;>
    apply Finset.sum_congr rfl <;>
    intro target targetMembership <;>
    split_ifs <;> rfl

/-- Propagation radii add under matrix multiplication. -/
private lemma matrix_mul_within
    {dimension modulus firstRadius secondRadius : ℕ} [NeZero modulus]
    (firstMatrix secondMatrix :
      Matrix (Fin dimension → ZMod modulus) (Fin dimension → ZMod modulus) ℂ)
    (firstPropagation : ∀ source target, firstMatrix source target ≠ 0 →
      within firstRadius source target)
    (secondPropagation : ∀ source target, secondMatrix source target ≠ 0 →
      within secondRadius source target) :
    ∀ source target, (firstMatrix * secondMatrix) source target ≠ 0 →
      within (firstRadius + secondRadius) source target := by
  classical
  intro source target productNonzero
  have middleExists : ∃ middle,
      firstMatrix source middle ≠ 0 ∧ secondMatrix middle target ≠ 0 := by
    by_contra noMiddle
    apply productNonzero
    change (∑ middle, firstMatrix source middle * secondMatrix middle target) = 0
    apply Finset.sum_eq_zero
    intro middle middleMembership
    by_cases firstZero : firstMatrix source middle = 0
    · simp only [firstZero, zero_mul]
    · have secondZero : secondMatrix middle target = 0 := by
        by_contra secondNonzero
        exact noMiddle ⟨middle, firstZero, secondNonzero⟩
      simp only [secondZero, mul_zero]
  obtain ⟨middle, firstNonzero, secondNonzero⟩ := middleExists
  exact within_trans
    (firstPropagation source middle firstNonzero)
    (secondPropagation middle target secondNonzero)

/-- A finite sum preserves a common propagation radius. -/
private lemma matrix_sum_within
    {dimension modulus radius : ℕ} [NeZero modulus]
    {summandType : Type*}
    (summands : Finset summandType)
    (matrices : summandType →
      Matrix (Fin dimension → ZMod modulus) (Fin dimension → ZMod modulus) ℂ)
    (propagation : ∀ summand ∈ summands, ∀ source target,
      matrices summand source target ≠ 0 → within radius source target) :
    ∀ source target, (∑ summand ∈ summands, matrices summand) source target ≠ 0 →
      within radius source target := by
  classical
  intro source target entryNonzero
  by_contra notReachable
  apply entryNonzero
  have summedZero :
      (∑ summand ∈ summands, matrices summand source target) = 0 := by
    apply Finset.sum_eq_zero
    intro summand summandMembership
    by_contra individualNonzero
    exact notReachable
      (propagation summand summandMembership source target individualNonzero)
  simpa only [Matrix.sum_apply] using summedZero

/-- Taking a power multiplies the propagation radius by the exponent. -/
private lemma matrix_power_within
    {dimension modulus radius : ℕ} [NeZero modulus]
    (transfer :
      Matrix (Fin dimension → ZMod modulus) (Fin dimension → ZMod modulus) ℂ)
    (transferPropagation : ∀ source target, transfer source target ≠ 0 →
      within radius source target) :
    ∀ exponent source target, (transfer ^ exponent) source target ≠ 0 →
      within (radius * exponent) source target := by
  classical
  intro exponent
  induction exponent with
  | zero =>
      intro source target entryNonzero
      have sourceEquality : source = target := by
        by_contra sitesDifferent
        apply entryNonzero
        simp [Matrix.one_apply, sitesDifferent]
      subst target
      simpa only [Nat.mul_zero] using within_refl source
  | succ exponent inductionHypothesis =>
      intro source target entryNonzero
      have radiusIdentity :
          radius + radius * exponent = radius * (exponent + 1) := by
        simp only [Nat.mul_add, Nat.mul_one]
        omega
      rw [← radiusIdentity]
      exact matrix_mul_within transfer (transfer ^ exponent)
        transferPropagation inductionHypothesis source target
        (by simpa only [pow_succ'] using entryNonzero)

/-- A matrix whose nonzero entries strictly decrease a natural-number rank has vanishing
powers in every row once the exponent exceeds that row's rank. -/
private lemma rank_decreasing_power_vanishes
    {indexType : Type*} [Fintype indexType] [DecidableEq indexType]
    (transfer : Matrix indexType indexType ℂ)
    (siteRank : indexType → ℕ)
    (rankDecrease : ∀ source target, transfer source target ≠ 0 →
      siteRank target < siteRank source) :
    ∀ (exponent : ℕ) (source target : indexType),
      siteRank source < exponent → (transfer ^ exponent) source target = 0 := by
  intro exponent
  induction exponent with
  | zero =>
      intro source target rankEstimate
      omega
  | succ exponent inductionHypothesis =>
      intro source target rankEstimate
      rw [pow_succ']
      change (∑ middle, transfer source middle * (transfer ^ exponent) middle target) = 0
      apply Finset.sum_eq_zero
      intro middle middleMembership
      by_cases entryZero : transfer source middle = 0
      · simp only [entryZero, zero_mul]
      · have middleRank : siteRank middle < siteRank source :=
          rankDecrease source middle entryZero
        have exponentBound : siteRank middle < exponent := by
          omega
        rw [inductionHypothesis middle target exponentBound, mul_zero]

/-- If the nonzero entries decrease the rank and the rows with a nonzero entry have rank at most
`n`, then the power `n + 1` of the matrix is zero. -/
private lemma rank_decreasing_matrix_nilpotent
    {indexType : Type*} [Fintype indexType] [DecidableEq indexType]
    (transfer : Matrix indexType indexType ℂ)
    (siteRank : indexType → ℕ) (depth : ℕ)
    (rankDecrease : ∀ source target, transfer source target ≠ 0 →
      siteRank target < siteRank source)
    (nonzeroRowRank : ∀ source target, transfer source target ≠ 0 →
      siteRank source ≤ depth) :
    transfer ^ (depth + 1) = 0 := by
  ext source target
  rw [pow_succ']
  change (∑ middle, transfer source middle * (transfer ^ depth) middle target) = 0
  apply Finset.sum_eq_zero
  intro middle middleMembership
  by_cases entryZero : transfer source middle = 0
  · simp only [entryZero, zero_mul]
  · have sourceRank : siteRank source ≤ depth :=
      nonzeroRowRank source middle entryZero
    have middleRank : siteRank middle < siteRank source :=
      rankDecrease source middle entryZero
    have exponentBound : siteRank middle < depth := by
      omega
    rw [rank_decreasing_power_vanishes transfer siteRank rankDecrease
      depth middle target exponentBound, mul_zero]

/-- The finite geometric series: `(∑_{k<n} Tᵏ) (1 - T) = 1 - Tⁿ`. -/
private lemma matrix_geometric_sum_mul_one_sub
    {indexType : Type*} [Fintype indexType] [DecidableEq indexType]
    (transfer : Matrix indexType indexType ℂ) (length : ℕ) :
    (∑ exponent ∈ Finset.range length, transfer ^ exponent) * (1 - transfer) =
      1 - transfer ^ length := by
  induction length with
  | zero =>
      simp
  | succ length inductionHypothesis =>
      rw [Finset.sum_range_succ, add_mul, inductionHypothesis, mul_sub, mul_one,
        ← pow_succ, sub_add_sub_cancel]

/-- The entries of the shifted equation, without the pivot, from kept sites to kept sites. -/
private noncomputable def recoveryTransfer {dimension modulus : ℕ}
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (kept : Finset (Fin dimension → ZMod modulus)) :
    Matrix (Fin dimension → ZMod modulus) (Fin dimension → ZMod modulus) ℂ :=
  fun source target =>
    if source ∈ kept ∧ target ∈ kept ∧ target ≠ source then
      torusMatrix potential (source + Pi.single direction 1) target
    else 0

private lemma recoveryTransfer_nonzero {dimension modulus : ℕ}
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (kept : Finset (Fin dimension → ZMod modulus))
    (source target : Fin dimension → ZMod modulus)
    (entryNonzero : recoveryTransfer potential direction kept source target ≠ 0) :
    source ∈ kept ∧ target ∈ kept ∧ target ≠ source ∧
      torusMatrix potential (source + Pi.single direction 1) target ≠ 0 := by
  classical
  by_cases membership : source ∈ kept ∧ target ∈ kept ∧ target ≠ source
  · have operatorNonzero :
        torusMatrix potential (source + Pi.single direction 1) target ≠ 0 := by
      simpa only [recoveryTransfer, if_pos membership] using entryNonzero
    exact ⟨membership.1, membership.2.1, membership.2.2, operatorNonzero⟩
  · exact False.elim
      (entryNonzero (by simp only [recoveryTransfer, if_neg membership]))

private lemma recoveryTransfer_within {dimension modulus : ℕ}
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (kept : Finset (Fin dimension → ZMod modulus))
    (source target : Fin dimension → ZMod modulus)
    (entryNonzero : recoveryTransfer potential direction kept source target ≠ 0) :
    within 2 source target := by
  obtain ⟨sourceKept, targetKept, targetDifferent, operatorNonzero⟩ :=
    recoveryTransfer_nonzero potential direction kept source target entryNonzero
  exact torusMatrix_off_pivot_within potential direction source target
    targetDifferent operatorNonzero

private lemma recoveryTransfer_row_sum_norm_le
    {dimension modulus : ℕ} [NeZero modulus]
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (kept : Finset (Fin dimension → ZMod modulus))
    (potentialBound : ℝ)
    (potentialEstimate : ∀ site, |potential site| ≤ potentialBound)
    (source : Fin dimension → ZMod modulus) :
    (∑ target, ‖recoveryTransfer potential direction kept source target‖) ≤
      2 * (dimension : ℝ) + potentialBound := by
  classical
  calc
    (∑ target, ‖recoveryTransfer potential direction kept source target‖) ≤
        ∑ target, ‖torusMatrix potential (source + Pi.single direction 1) target‖ := by
      apply Finset.sum_le_sum
      intro target targetMembership
      by_cases membership : source ∈ kept ∧ target ∈ kept ∧ target ≠ source
      · simp only [recoveryTransfer, if_pos membership, le_refl]
      · simpa only [recoveryTransfer, if_neg membership, norm_zero] using
          norm_nonneg (torusMatrix potential (source + Pi.single direction 1) target)
    _ ≤ 2 * (dimension : ℝ) + potentialBound :=
      torusMatrix_row_sum_norm_le potential potentialBound potentialEstimate
        (source + Pi.single direction 1)

/-- The kept-to-kept transfer is nilpotent by the strict rank decrease. -/
private lemma recoveryTransfer_nilpotent
    {dimension modulus : ℕ} [NeZero modulus]
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (active kept : Finset (Fin dimension → ZMod modulus))
    (siteRank : (Fin dimension → ZMod modulus) → ℕ)
    (depth : ℕ)
    (disjointSets : Disjoint active kept)
    (rankBound : ∀ site ∈ kept, siteRank site ≤ depth)
    (successorClosure : ∀ site ∈ kept, ∀ target ∈ successors direction site,
      target ∈ active ∨ (target ∈ kept ∧ siteRank target < siteRank site)) :
    recoveryTransfer potential direction kept ^ (depth + 1) = 0 := by
  classical
  refine rank_decreasing_matrix_nilpotent
    (recoveryTransfer potential direction kept) siteRank depth ?_ ?_
  · intro source target entryNonzero
    obtain ⟨sourceKept, targetKept, targetDifferent, operatorNonzero⟩ :=
      recoveryTransfer_nonzero potential direction kept source target entryNonzero
    have targetSuccessor : target ∈ successors direction source :=
      torusMatrix_off_pivot_successor potential direction source target
        targetDifferent operatorNonzero
    rcases successorClosure source sourceKept target targetSuccessor with
      targetActive | ⟨targetKeptAgain, rankDecrease⟩
    · exact False.elim
        (Finset.disjoint_left.mp disjointSets targetActive targetKept)
    · exact rankDecrease
  · intro source target entryNonzero
    exact rankBound source
      (recoveryTransfer_nonzero potential direction kept source target entryNonzero).1

/-- The identity on the rows of the active sites, and on the rows of the other kept sites the entries of the
shifted equation in the active columns. -/
private noncomputable def recoveryBoundary {dimension modulus : ℕ}
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (active kept : Finset (Fin dimension → ZMod modulus)) :
    Matrix (Fin dimension → ZMod modulus) (Fin dimension → ZMod modulus) ℂ :=
  fun source target =>
    if source ∈ active then
      if source = target then 1 else 0
    else if source ∈ kept ∧ target ∈ active then
      torusMatrix potential (source + Pi.single direction 1) target
    else 0

/-- The negative shifted pivot row. -/
private noncomputable def recoveryForcing {dimension modulus : ℕ}
    (direction : Fin dimension)
    (kept : Finset (Fin dimension → ZMod modulus)) :
    Matrix (Fin dimension → ZMod modulus) (Fin dimension → ZMod modulus) ℂ :=
  fun source target =>
    if source ∈ kept ∧ target = source + Pi.single direction 1 then -1 else 0

private lemma recoveryBoundary_column_zero {dimension modulus : ℕ}
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (active kept : Finset (Fin dimension → ZMod modulus))
    (source target : Fin dimension → ZMod modulus)
    (targetNotActive : target ∉ active) :
    recoveryBoundary potential direction active kept source target = 0 := by
  classical
  by_cases sourceActive : source ∈ active
  · have sourceNeTarget : source ≠ target := by
      intro sourceEquality
      exact targetNotActive (sourceEquality ▸ sourceActive)
    simp [recoveryBoundary, sourceActive, sourceNeTarget]
  · simp [recoveryBoundary, sourceActive, targetNotActive]

private lemma recoveryBoundary_within {dimension modulus : ℕ}
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (active kept : Finset (Fin dimension → ZMod modulus))
    (source target : Fin dimension → ZMod modulus)
    (entryNonzero : recoveryBoundary potential direction active kept source target ≠ 0) :
    within 2 source target := by
  classical
  by_cases sourceActive : source ∈ active
  · have sourceEquality : source = target := by
      by_contra sourceDifferent
      exact entryNonzero (by simp [recoveryBoundary, sourceActive, sourceDifferent])
    subst target
    exact within_mono (by omega : 0 ≤ 2) (within_refl source)
  · have membership : source ∈ kept ∧ target ∈ active := by
      by_contra membershipAbsent
      exact entryNonzero (by simp [recoveryBoundary, sourceActive, membershipAbsent])
    have targetDifferent : target ≠ source := by
      intro targetEquality
      exact sourceActive (targetEquality ▸ membership.2)
    have operatorNonzero :
        torusMatrix potential (source + Pi.single direction 1) target ≠ 0 := by
      simpa only [recoveryBoundary, if_neg sourceActive, if_pos membership] using
        entryNonzero
    exact torusMatrix_off_pivot_within potential direction source target
      targetDifferent operatorNonzero

private lemma recoveryForcing_within {dimension modulus : ℕ}
    (direction : Fin dimension)
    (kept : Finset (Fin dimension → ZMod modulus))
    (source target : Fin dimension → ZMod modulus)
    (entryNonzero : recoveryForcing direction kept source target ≠ 0) :
    within 1 source target := by
  classical
  by_cases membership : source ∈ kept ∧ target = source + Pi.single direction 1
  · rw [membership.2]
    exact within_add_single source direction
  · exact False.elim (entryNonzero (by simp [recoveryForcing, membership]))

/-- Right multiplication by a diagonal indicator fixes supported columns. -/
private lemma matrix_mul_indicator_diagonal
    {indexType : Type*} [Fintype indexType] [DecidableEq indexType]
    (operator : Matrix indexType indexType ℂ)
    (sites : Finset indexType)
    (columnSupport : ∀ source target, target ∉ sites → operator source target = 0) :
    operator * diagonal (fun site => if site ∈ sites then (1 : ℂ) else 0) =
      operator := by
  classical
  ext source target
  by_cases targetMembership : target ∈ sites
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, targetMembership]
  · simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, targetMembership,
      columnSupport source target targetMembership]

/-- A zero row of the transfer is an identity row of its finite geometric series. -/
private lemma matrix_geometric_sum_row_identity
    {indexType : Type*} [Fintype indexType] [DecidableEq indexType]
    (transfer : Matrix indexType indexType ℂ)
    (source : indexType)
    (zeroRow : ∀ target, transfer source target = 0)
    (depth : ℕ) (target : indexType) :
    (∑ exponent ∈ Finset.range (depth + 1), transfer ^ exponent) source target =
      if source = target then 1 else 0 := by
  classical
  induction depth with
  | zero =>
      simp [Matrix.one_apply]
  | succ depth inductionHypothesis =>
      have powerZero : (transfer ^ (depth + 1)) source target = 0 := by
        rw [pow_succ']
        change (∑ middle, transfer source middle * (transfer ^ depth) middle target) = 0
        simp [zeroRow]
      rw [Finset.sum_range_succ, Matrix.add_apply, inductionHypothesis,
        powerZero, add_zero]

private lemma matrix_mul_row_identity
    {indexType : Type*} [Fintype indexType] [DecidableEq indexType]
    (firstMatrix secondMatrix : Matrix indexType indexType ℂ)
    (source : indexType)
    (rowIdentity : ∀ middle,
      firstMatrix source middle = if source = middle then 1 else 0)
    (target : indexType) :
    (firstMatrix * secondMatrix) source target = secondMatrix source target := by
  classical
  change (∑ middle, firstMatrix source middle * secondMatrix middle target) = _
  simp [rowIdentity, ite_mul]

/-- One elimination step as a matrix identity: `(1 - T) Π = B + F (H - E)`, with the matrices
`recoveryTransfer`, `recoveryBoundary` and `recoveryForcing`. The torus has a side of at least 3, the active
and the kept sites are disjoint, and each successor of a kept site is active, or kept with a smaller rank. -/
private lemma recovery_base_equation
    {dimension modulus : ℕ} [NeZero modulus]
    (modulusLower : 3 ≤ modulus)
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (active kept : Finset (Fin dimension → ZMod modulus))
    (siteRank : (Fin dimension → ZMod modulus) → ℕ)
    (disjointSets : Disjoint active kept)
    (successorClosure : ∀ site ∈ kept, ∀ target ∈ successors direction site,
      target ∈ active ∨ (target ∈ kept ∧ siteRank target < siteRank site)) :
    (1 - recoveryTransfer potential direction kept) *
        diagonal (fun site => if site ∈ active ∪ kept then (1 : ℂ) else 0) =
      recoveryBoundary potential direction active kept +
        recoveryForcing direction kept * torusMatrix potential := by
  classical
  have transferRight :
      recoveryTransfer potential direction kept *
          diagonal (fun site => if site ∈ active ∪ kept then (1 : ℂ) else 0) =
        recoveryTransfer potential direction kept := by
    apply matrix_mul_indicator_diagonal
    intro source target targetOutside
    have targetNotKept : target ∉ kept := by
      intro targetKept
      exact targetOutside (Finset.mem_union.mpr (Or.inr targetKept))
    simp [recoveryTransfer, targetNotKept]
  have forcingProduct (source target : Fin dimension → ZMod modulus) :
      (recoveryForcing direction kept * torusMatrix potential) source target =
        if source ∈ kept then
          -torusMatrix potential (source + Pi.single direction 1) target
        else 0 := by
    by_cases sourceKept : source ∈ kept
    · simp [Matrix.mul_apply, recoveryForcing, sourceKept, ite_mul]
    · simp [Matrix.mul_apply, recoveryForcing, sourceKept]
  rw [sub_mul, one_mul, transferRight]
  ext source target
  rw [Matrix.sub_apply, Matrix.add_apply, forcingProduct]
  by_cases sourceActive : source ∈ active
  · have sourceNotKept : source ∉ kept := by
      intro sourceKept
      exact Finset.disjoint_left.mp disjointSets sourceActive sourceKept
    simp [Matrix.diagonal_apply, recoveryTransfer, recoveryBoundary,
      sourceActive, sourceNotKept]
  · by_cases sourceKept : source ∈ kept
    · by_cases targetEquality : target = source
      · subst target
        simp [Matrix.diagonal_apply, recoveryTransfer, recoveryBoundary,
          sourceActive, sourceKept,
          torusMatrix_pivot modulusLower potential direction source]
      · by_cases targetActive : target ∈ active
        · have targetNotKept : target ∉ kept := by
            intro targetKept
            exact Finset.disjoint_left.mp disjointSets targetActive targetKept
          simp [Matrix.diagonal_apply, recoveryTransfer, recoveryBoundary,
            sourceActive, sourceKept, targetActive, targetNotKept,
            targetEquality, Ne.symm targetEquality]
        · by_cases targetKept : target ∈ kept
          · simp [Matrix.diagonal_apply, recoveryTransfer, recoveryBoundary,
              sourceActive, sourceKept, targetActive, targetKept,
              targetEquality, Ne.symm targetEquality]
          · have operatorZero :
                torusMatrix potential (source + Pi.single direction 1) target = 0 := by
              by_contra operatorNonzero
              have targetSuccessor : target ∈ successors direction source :=
                torusMatrix_off_pivot_successor potential direction source target
                  targetEquality operatorNonzero
              rcases successorClosure source sourceKept target targetSuccessor with
                activeMembership | ⟨keptMembership, rankDecrease⟩
              · exact targetActive activeMembership
              · exact targetKept keptMembership
            simp [Matrix.diagonal_apply, recoveryTransfer, recoveryBoundary,
              sourceActive, sourceKept, targetActive, targetKept,
              targetEquality, Ne.symm targetEquality, operatorZero]
    · simp [Matrix.diagonal_apply, recoveryTransfer, recoveryBoundary,
        sourceActive, sourceKept]

private lemma real_pow_le_pow_of_one_le {base : ℝ} (baseLower : 1 ≤ base)
    {smallExp largeExp : ℕ} (expLe : smallExp ≤ largeExp) :
    base ^ smallExp ≤ base ^ largeExp := by
  obtain ⟨diff, rfl⟩ := Nat.exists_eq_add_of_le expLe
  clear expLe
  induction diff with
  | zero => simp
  | succ diff inductionHypothesis =>
      rw [← Nat.add_assoc, pow_succ]
      have nonnegPower : 0 ≤ base ^ (smallExp + diff) :=
        pow_nonneg (by linarith) _
      calc
        base ^ smallExp ≤ base ^ (smallExp + diff) := inductionHypothesis
        _ = base ^ (smallExp + diff) * 1 := (mul_one _).symm
        _ ≤ base ^ (smallExp + diff) * base :=
          mul_le_mul_of_nonneg_left baseLower nonnegPower

private lemma matrix_mul_row_sum_norm_le
    {indexType : Type*} [Fintype indexType]
    (firstMatrix secondMatrix : Matrix indexType indexType ℂ)
    (firstBound secondBound : ℝ)
    (secondNonneg : 0 ≤ secondBound)
    (firstRowBound : ∀ source, (∑ target, ‖firstMatrix source target‖) ≤ firstBound)
    (secondRowBound : ∀ source, (∑ target, ‖secondMatrix source target‖) ≤ secondBound)
    (source : indexType) :
    (∑ target, ‖(firstMatrix * secondMatrix) source target‖) ≤ firstBound * secondBound := by
  calc
    (∑ target, ‖(firstMatrix * secondMatrix) source target‖)
      = ∑ target, ‖∑ middle, firstMatrix source middle * secondMatrix middle target‖ := by
          refine Finset.sum_congr rfl fun target _ => ?_
          rw [Matrix.mul_apply]
    _ ≤ ∑ target, ∑ middle, ‖firstMatrix source middle * secondMatrix middle target‖ :=
          Finset.sum_le_sum fun target _ => norm_sum_le _ _
    _ = ∑ target, ∑ middle, ‖firstMatrix source middle‖ * ‖secondMatrix middle target‖ := by
          refine Finset.sum_congr rfl fun target _ =>
            Finset.sum_congr rfl fun middle _ => norm_mul _ _
    _ = ∑ middle, ∑ target, ‖firstMatrix source middle‖ * ‖secondMatrix middle target‖ :=
          Finset.sum_comm
    _ = ∑ middle, ‖firstMatrix source middle‖ * ∑ target, ‖secondMatrix middle target‖ := by
          refine Finset.sum_congr rfl fun middle _ => by rw [Finset.mul_sum]
    _ ≤ ∑ middle, ‖firstMatrix source middle‖ * secondBound :=
          Finset.sum_le_sum fun middle _ =>
            mul_le_mul_of_nonneg_left (secondRowBound middle) (norm_nonneg _)
    _ = (∑ middle, ‖firstMatrix source middle‖) * secondBound := by
          rw [Finset.sum_mul]
    _ ≤ firstBound * secondBound :=
          mul_le_mul_of_nonneg_right (firstRowBound source) secondNonneg

private lemma matrix_power_row_sum_norm_le
    {indexType : Type*} [Fintype indexType] [DecidableEq indexType]
    (transfer : Matrix indexType indexType ℂ)
    (rowBound : ℝ) (boundNonneg : 0 ≤ rowBound)
    (transferRowBound : ∀ source, (∑ target, ‖transfer source target‖) ≤ rowBound) :
    ∀ exponent source, (∑ target, ‖(transfer ^ exponent) source target‖) ≤ rowBound ^ exponent := by
  intro exponent
  induction exponent with
  | zero =>
      intro source
      rw [pow_zero, pow_zero]
      have oneNorm (target : indexType) :
          ‖(1 : Matrix indexType indexType ℂ) source target‖ =
            if source = target then (1 : ℝ) else 0 := by
        by_cases sameSite : source = target
        · simp [Matrix.one_apply, sameSite]
        · simp [Matrix.one_apply, sameSite]
      simp [oneNorm]
  | succ exponent inductionHypothesis =>
      intro source
      rw [pow_succ', pow_succ']
      exact matrix_mul_row_sum_norm_le transfer (transfer ^ exponent) rowBound (rowBound ^ exponent)
        (pow_nonneg boundNonneg exponent) transferRowBound inductionHypothesis source

private lemma matrix_sum_row_sum_norm_le
    {indexType summandType : Type*} [Fintype indexType]
    (summands : Finset summandType)
    (matrices : summandType → Matrix indexType indexType ℂ)
    (bounds : summandType → ℝ)
    (rowBounds : ∀ summand ∈ summands, ∀ source,
      (∑ target, ‖matrices summand source target‖) ≤ bounds summand)
    (source : indexType) :
    (∑ target, ‖(∑ summand ∈ summands, matrices summand) source target‖) ≤
      ∑ summand ∈ summands, bounds summand := by
  calc
    (∑ target, ‖(∑ summand ∈ summands, matrices summand) source target‖)
      = ∑ target, ‖∑ summand ∈ summands, matrices summand source target‖ := by
          refine Finset.sum_congr rfl fun target _ => ?_
          rw [Matrix.sum_apply]
    _ ≤ ∑ target, ∑ summand ∈ summands, ‖matrices summand source target‖ :=
          Finset.sum_le_sum fun target _ => norm_sum_le _ _
    _ = ∑ summand ∈ summands, ∑ target, ‖matrices summand source target‖ :=
          Finset.sum_comm
    _ ≤ ∑ summand ∈ summands, bounds summand :=
          Finset.sum_le_sum fun summand summandMembership =>
            rowBounds summand summandMembership source

private lemma recoveryBoundary_row_sum_norm_le
    {dimension modulus : ℕ} [NeZero modulus]
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (direction : Fin dimension)
    (active kept : Finset (Fin dimension → ZMod modulus))
    (potentialBound : ℝ) (potentialLower : 1 ≤ potentialBound)
    (potentialEstimate : ∀ site, |potential site| ≤ potentialBound)
    (source : Fin dimension → ZMod modulus) :
    (∑ target, ‖recoveryBoundary potential direction active kept source target‖) ≤
      2 * (dimension : ℝ) + potentialBound := by
  classical
  by_cases sourceActive : source ∈ active
  · have entryNorm (target : Fin dimension → ZMod modulus) :
        ‖recoveryBoundary potential direction active kept source target‖ =
          if source = target then (1 : ℝ) else 0 := by
      by_cases sameSite : source = target
      · simp only [recoveryBoundary, if_pos sourceActive, if_pos sameSite, norm_one]
      · simp only [recoveryBoundary, if_pos sourceActive, if_neg sameSite, norm_zero]
    have sumEqOne :
        (∑ target, ‖recoveryBoundary potential direction active kept source target‖) = 1 := by
      simp [entryNorm]
    rw [sumEqOne]
    have dimensionNonneg : 0 ≤ (dimension : ℝ) := Nat.cast_nonneg dimension
    linarith
  · calc
      (∑ target, ‖recoveryBoundary potential direction active kept source target‖) ≤
          ∑ target, ‖torusMatrix potential (source + Pi.single direction 1) target‖ := by
        apply Finset.sum_le_sum
        intro target targetMembership
        by_cases membership : source ∈ kept ∧ target ∈ active
        · simp only [recoveryBoundary, if_neg sourceActive, if_pos membership, le_refl]
        · simpa only [recoveryBoundary, if_neg sourceActive, if_neg membership, norm_zero] using
            norm_nonneg (torusMatrix potential (source + Pi.single direction 1) target)
      _ ≤ 2 * (dimension : ℝ) + potentialBound :=
        torusMatrix_row_sum_norm_le potential potentialBound potentialEstimate
          (source + Pi.single direction 1)

private lemma recoveryForcing_row_sum_norm_le
    {dimension modulus : ℕ} [NeZero modulus]
    (direction : Fin dimension)
    (kept : Finset (Fin dimension → ZMod modulus))
    (source : Fin dimension → ZMod modulus) :
    (∑ target, ‖recoveryForcing direction kept source target‖) ≤ 1 := by
  classical
  by_cases sourceKept : source ∈ kept
  · have entryNorm (target : Fin dimension → ZMod modulus) :
        ‖recoveryForcing direction kept source target‖ =
          if target = source + Pi.single direction 1 then (1 : ℝ) else 0 := by
      by_cases shiftedEquality : target = source + Pi.single direction 1
      · simp [recoveryForcing, sourceKept, shiftedEquality]
      · simp [recoveryForcing, sourceKept, shiftedEquality]
    have sumEqOne :
        (∑ target, ‖recoveryForcing direction kept source target‖) = 1 := by
      simp [entryNorm]
    rw [sumEqOne]
  · have entryZero (target : Fin dimension → ZMod modulus) :
        ‖recoveryForcing direction kept source target‖ = 0 := by
      simp [recoveryForcing, sourceKept]
    simp [entryZero]

private lemma weighted_cauchy_schwarz
    {indexType : Type*} [Fintype indexType]
    (weight value : indexType → ℝ)
    (weightNonneg : ∀ site, 0 ≤ weight site) :
    (∑ site, weight site * value site) ^ 2 ≤
      (∑ site, weight site) * (∑ site, weight site * value site ^ 2) := by
  have nonnegDoubleSum :
      0 ≤ ∑ leftSite, ∑ rightSite,
        weight leftSite * weight rightSite * (value leftSite - value rightSite) ^ 2 := by
    refine Finset.sum_nonneg fun leftSite _ => Finset.sum_nonneg fun rightSite _ => ?_
    exact mul_nonneg (mul_nonneg (weightNonneg leftSite) (weightNonneg rightSite)) (sq_nonneg _)
  have identityDoubleSum :
      (∑ leftSite, ∑ rightSite,
          weight leftSite * weight rightSite * (value leftSite - value rightSite) ^ 2) =
        2 * ((∑ site, weight site) * (∑ site, weight site * value site ^ 2) -
          (∑ site, weight site * value site) ^ 2) := by
    have termExpand (leftSite rightSite : indexType) :
        weight leftSite * weight rightSite * (value leftSite - value rightSite) ^ 2 =
          ((weight leftSite * value leftSite ^ 2) * weight rightSite +
            weight leftSite * (weight rightSite * value rightSite ^ 2)) -
          2 * ((weight leftSite * value leftSite) * (weight rightSite * value rightSite)) := by
      ring
    have firstPart :
        (∑ leftSite, ∑ rightSite, (weight leftSite * value leftSite ^ 2) * weight rightSite) =
          (∑ site, weight site * value site ^ 2) * (∑ site, weight site) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have secondPart :
        (∑ leftSite, ∑ rightSite, weight leftSite * (weight rightSite * value rightSite ^ 2)) =
          (∑ site, weight site) * (∑ site, weight site * value site ^ 2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have thirdPart :
        (∑ leftSite, ∑ rightSite,
            2 * ((weight leftSite * value leftSite) * (weight rightSite * value rightSite))) =
          2 * ((∑ site, weight site * value site) * (∑ site, weight site * value site)) := by
      calc
        _ = ∑ leftSite, 2 * ∑ rightSite,
              (weight leftSite * value leftSite) * (weight rightSite * value rightSite) := by
            refine Finset.sum_congr rfl fun leftSite _ => by rw [Finset.mul_sum]
        _ = 2 * ∑ leftSite, ∑ rightSite,
              (weight leftSite * value leftSite) * (weight rightSite * value rightSite) := by
            rw [Finset.mul_sum]
        _ = 2 * ∑ leftSite,
              (weight leftSite * value leftSite) * ∑ rightSite, weight rightSite * value rightSite := by
            congr 1
            refine Finset.sum_congr rfl fun leftSite _ => by rw [Finset.mul_sum]
        _ = 2 * ((∑ site, weight site * value site) * (∑ site, weight site * value site)) := by
            rw [Finset.sum_mul]
    simp_rw [termExpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [firstPart, secondPart, thirdPart]
    ring
  linarith

private lemma card_within_le {dimension modulus : ℕ} [NeZero modulus]
    (radius : ℕ) (target : Fin dimension → ZMod modulus)
    [DecidablePred fun source => within radius source target] :
    (Finset.univ.filter (fun source => within radius source target)).card ≤
      (2 * radius + 1) ^ dimension := by
  let boxMap (coords : Fin dimension → Fin (2 * radius + 1)) :
      Fin dimension → ZMod modulus :=
    target + fun coordinate =>
      ((((coords coordinate).val : ℤ) - (radius : ℤ) : ℤ) : ZMod modulus)
  have subsetImage :
      Finset.univ.filter (fun source => within radius source target) ⊆
        Finset.univ.image boxMap := by
    intro source sourceMem
    have reachable : within radius source target := (Finset.mem_filter.mp sourceMem).2
    obtain ⟨steps, stepBound, endpoint⟩ := within_symm reachable
    have coordBound (coordinate : Fin dimension) :
        -(radius : ℤ) ≤ steps coordinate ∧ steps coordinate ≤ (radius : ℤ) := by
      have singleLe : |steps coordinate| ≤ ∑ idx : Fin dimension, |steps idx| :=
        Finset.single_le_sum (fun idx _ => abs_nonneg (steps idx)) (Finset.mem_univ coordinate)
      exact abs_le.mp (le_trans singleLe stepBound)
    let coords (coordinate : Fin dimension) : Fin (2 * radius + 1) :=
      ⟨(steps coordinate + (radius : ℤ)).toNat, by
        have bounds := coordBound coordinate
        omega⟩
    refine Finset.mem_image.mpr ⟨coords, Finset.mem_univ coords, ?_⟩
    rw [endpoint]
    ext coordinate
    have bounds := coordBound coordinate
    have valEq : (((coords coordinate).val : ℤ) - (radius : ℤ)) = steps coordinate := by
      dsimp only [coords]
      omega
    simp only [boxMap, Pi.add_apply]
    rw [valEq]
  calc
    (Finset.univ.filter (fun source => within radius source target)).card
      ≤ (Finset.univ.image boxMap).card := Finset.card_le_card subsetImage
    _ ≤ (Finset.univ : Finset (Fin dimension → Fin (2 * radius + 1))).card :=
          Finset.card_image_le
    _ = (2 * radius + 1) ^ dimension := by
          simp [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private lemma col_sum_norm_le_of_row_sum_of_within
    {dimension modulus : ℕ} [NeZero modulus]
    (matrix : Matrix (Fin dimension → ZMod modulus) (Fin dimension → ZMod modulus) ℂ)
    (rowBound : ℝ) (rowNonneg : 0 ≤ rowBound)
    (radius : ℕ)
    (rowSumBound : ∀ source, (∑ target, ‖matrix source target‖) ≤ rowBound)
    (propagation : ∀ source target, matrix source target ≠ 0 → within radius source target)
    (target : Fin dimension → ZMod modulus) :
    (∑ source, ‖matrix source target‖) ≤
      rowBound * (2 * (radius : ℝ) + 1) ^ dimension := by
  have entryBound (source : Fin dimension → ZMod modulus) :
      ‖matrix source target‖ ≤ rowBound := by
    have singleLe : ‖matrix source target‖ ≤ ∑ column, ‖matrix source column‖ :=
      Finset.single_le_sum (fun column _ => norm_nonneg (matrix source column))
        (Finset.mem_univ target)
    exact le_trans singleLe (rowSumBound source)
  let supportSet := Finset.univ.filter (fun source => within radius source target)
  have sumRestrict :
      (∑ source, ‖matrix source target‖) =
        ∑ source ∈ supportSet, ‖matrix source target‖ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ supportSet) ?_
    intro source _ notInSupport
    have entryZero : matrix source target = 0 := by
      by_contra entryNonzero
      exact notInSupport
        (Finset.mem_filter.mpr ⟨Finset.mem_univ source, propagation source target entryNonzero⟩)
    simp only [entryZero, norm_zero]
  have cardReal : (supportSet.card : ℝ) ≤ (2 * (radius : ℝ) + 1) ^ dimension := by
    have cardNat : supportSet.card ≤ (2 * radius + 1) ^ dimension :=
      card_within_le radius target
    have castLe : (supportSet.card : ℝ) ≤ (((2 * radius + 1) ^ dimension : ℕ) : ℝ) :=
      Nat.cast_le.mpr cardNat
    push_cast at castLe
    exact castLe
  calc
    (∑ source, ‖matrix source target‖)
      = ∑ source ∈ supportSet, ‖matrix source target‖ := sumRestrict
    _ ≤ ∑ _source ∈ supportSet, rowBound :=
        Finset.sum_le_sum fun source _ => entryBound source
    _ = (supportSet.card : ℝ) * rowBound := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = rowBound * (supportSet.card : ℝ) := mul_comm _ _
    _ ≤ rowBound * (2 * (radius : ℝ) + 1) ^ dimension :=
        mul_le_mul_of_nonneg_left cardReal rowNonneg

private lemma l2_opNorm_le_of_row_col_sum
    {indexType : Type*} [Fintype indexType] [DecidableEq indexType]
    (matrix : Matrix indexType indexType ℂ)
    (rowBound colBound : ℝ)
    (rowNonneg : 0 ≤ rowBound)
    (colNonneg : 0 ≤ colBound)
    (rowLeCol : rowBound ≤ colBound)
    (rowSumBound : ∀ source, (∑ target, ‖matrix source target‖) ≤ rowBound)
    (colSumBound : ∀ target, (∑ source, ‖matrix source target‖) ≤ colBound) :
    ‖matrix‖ ≤ colBound := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ colNonneg fun vector => ?_
  have applyEntry (source : indexType) :
      ((Matrix.toEuclideanLin matrix).toContinuousLinearMap vector) source =
        ∑ target, matrix source target * vector target := by
    first
    | rfl
    | simp [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
    | change (Matrix.toEuclideanLin matrix vector) source = _
      let basis := (EuclideanSpace.basisFun indexType ℂ).toBasis
      have reprApply (vec : EuclideanSpace ℂ indexType) (site : indexType) :
          basis.repr vec site = vec site := by
        simp [basis]
      calc
        (Matrix.toEuclideanLin matrix vector) source
          = basis.repr (Matrix.toEuclideanLin matrix vector) source := (reprApply _ _).symm
        _ = basis.repr
              (Matrix.toEuclideanLin matrix (∑ target, basis.repr vector target • basis target))
              source := by
              rw [basis.sum_repr]
        _ = basis.repr
              (∑ target, basis.repr vector target • Matrix.toEuclideanLin matrix (basis target))
              source := by
              rw [map_sum]
              congr 1
              refine Finset.sum_congr rfl fun target _ => map_smul _ _ _
        _ = basis.repr
              (∑ target, basis.repr vector target •
                ∑ rowSite, matrix rowSite target • basis rowSite) source := by
              congr 1
              refine Finset.sum_congr rfl fun target _ => ?_
              rw [Matrix.toEuclideanLin_eq_toLin, Matrix.toLin_self]
        _ = ∑ target, basis.repr vector target * matrix source target := by
              simp [map_sum, map_smul, basis.repr_self, Finsupp.single_apply, mul_ite]
        _ = ∑ target, matrix source target * vector target := by
              refine Finset.sum_congr rfl fun target _ => ?_
              rw [reprApply, mul_comm]
  have rowEstimate (source : indexType) :
      ‖((Matrix.toEuclideanLin matrix).toContinuousLinearMap vector) source‖ ^ 2 ≤
        rowBound * ∑ target, ‖matrix source target‖ * ‖vector target‖ ^ 2 := by
    have normSumBound :
        ‖((Matrix.toEuclideanLin matrix).toContinuousLinearMap vector) source‖ ≤
          ∑ target, ‖matrix source target‖ * ‖vector target‖ := by
      rw [applyEntry source]
      calc
        ‖∑ target, matrix source target * vector target‖
          ≤ ∑ target, ‖matrix source target * vector target‖ := norm_sum_le _ _
        _ = ∑ target, ‖matrix source target‖ * ‖vector target‖ :=
              Finset.sum_congr rfl fun target _ => norm_mul _ _
    have sqBound :
        ‖((Matrix.toEuclideanLin matrix).toContinuousLinearMap vector) source‖ ^ 2 ≤
          (∑ target, ‖matrix source target‖ * ‖vector target‖) ^ 2 := by
      have lhsNonneg :
          0 ≤ ‖((Matrix.toEuclideanLin matrix).toContinuousLinearMap vector) source‖ :=
        norm_nonneg _
      nlinarith
    calc
      ‖((Matrix.toEuclideanLin matrix).toContinuousLinearMap vector) source‖ ^ 2
        ≤ (∑ target, ‖matrix source target‖ * ‖vector target‖) ^ 2 := sqBound
      _ ≤ (∑ target, ‖matrix source target‖) *
            (∑ target, ‖matrix source target‖ * ‖vector target‖ ^ 2) :=
          weighted_cauchy_schwarz
            (fun target => ‖matrix source target‖)
            (fun target => ‖vector target‖)
            (fun target => norm_nonneg _)
      _ ≤ rowBound * ∑ target, ‖matrix source target‖ * ‖vector target‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right (rowSumBound source) ?_
          exact Finset.sum_nonneg fun target _ =>
            mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have sqInequality :
      ‖(Matrix.toEuclideanLin matrix).toContinuousLinearMap vector‖ ^ 2 ≤
        (colBound * ‖vector‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    calc
      (∑ source, ‖((Matrix.toEuclideanLin matrix).toContinuousLinearMap vector) source‖ ^ 2)
        ≤ ∑ source, rowBound * ∑ target, ‖matrix source target‖ * ‖vector target‖ ^ 2 :=
          Finset.sum_le_sum fun source _ => rowEstimate source
      _ = rowBound * ∑ source, ∑ target, ‖matrix source target‖ * ‖vector target‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ = rowBound * ∑ target, ∑ source, ‖matrix source target‖ * ‖vector target‖ ^ 2 := by
          rw [Finset.sum_comm]
      _ = rowBound * ∑ target, (∑ source, ‖matrix source target‖) * ‖vector target‖ ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun target _ => by rw [Finset.sum_mul]
      _ ≤ rowBound * ∑ target, colBound * ‖vector target‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ rowNonneg
          exact Finset.sum_le_sum fun target _ =>
            mul_le_mul_of_nonneg_right (colSumBound target) (sq_nonneg _)
      _ = (rowBound * colBound) * ∑ target, ‖vector target‖ ^ 2 := by
          rw [← Finset.mul_sum, ← mul_assoc]
      _ ≤ colBound ^ 2 * ∑ target, ‖vector target‖ ^ 2 := by
          have vecSqNonneg : 0 ≤ ∑ target, ‖vector target‖ ^ 2 :=
            Finset.sum_nonneg fun target _ => sq_nonneg _
          have boundSq : rowBound * colBound ≤ colBound ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right rowLeCol colNonneg
          exact mul_le_mul_of_nonneg_right boundSq vecSqNonneg
  by_contra notLe
  have strictLt :
      colBound * ‖vector‖ <
        ‖(Matrix.toEuclideanLin matrix).toContinuousLinearMap vector‖ :=
    lt_of_not_ge notLe
  have lhsNonneg :
      0 ≤ ‖(Matrix.toEuclideanLin matrix).toContinuousLinearMap vector‖ :=
    norm_nonneg _
  have rhsNonneg : 0 ≤ colBound * ‖vector‖ :=
    mul_nonneg colNonneg (norm_nonneg vector)
  have diffPos :
      0 < ‖(Matrix.toEuclideanLin matrix).toContinuousLinearMap vector‖ -
            colBound * ‖vector‖ :=
    sub_pos.mpr strictLt
  have sumPos :
      0 < ‖(Matrix.toEuclideanLin matrix).toContinuousLinearMap vector‖ +
            colBound * ‖vector‖ := by
    linarith
  have prodPos :
      0 < (‖(Matrix.toEuclideanLin matrix).toContinuousLinearMap vector‖ -
            colBound * ‖vector‖) *
          (‖(Matrix.toEuclideanLin matrix).toContinuousLinearMap vector‖ +
            colBound * ‖vector‖) :=
    mul_pos diffPos sumPos
  have prodExpand :
      (‖(Matrix.toEuclideanLin matrix).toContinuousLinearMap vector‖ -
            colBound * ‖vector‖) *
          (‖(Matrix.toEuclideanLin matrix).toContinuousLinearMap vector‖ +
            colBound * ‖vector‖) =
        ‖(Matrix.toEuclideanLin matrix).toContinuousLinearMap vector‖ ^ 2 -
          (colBound * ‖vector‖) ^ 2 := by
    ring
  linarith

private lemma norm_le_of_row_sum_of_within
    {dimension modulus : ℕ} [NeZero modulus]
    (matrix : Matrix (Fin dimension → ZMod modulus) (Fin dimension → ZMod modulus) ℂ)
    (rowBound : ℝ) (rowNonneg : 0 ≤ rowBound)
    (radius : ℕ)
    (rowSumBound : ∀ source, (∑ target, ‖matrix source target‖) ≤ rowBound)
    (propagation : ∀ source target, matrix source target ≠ 0 → within radius source target) :
    ‖matrix‖ ≤ rowBound * (2 * (radius : ℝ) + 1) ^ dimension := by
  let colBound : ℝ := rowBound * (2 * (radius : ℝ) + 1) ^ dimension
  have factorLower : (1 : ℝ) ≤ (2 * (radius : ℝ) + 1) ^ dimension := by
    have baseLower : (1 : ℝ) ≤ 2 * (radius : ℝ) + 1 := by
      have radiusNonneg : 0 ≤ (radius : ℝ) := Nat.cast_nonneg radius
      linarith
    simpa only [pow_zero] using real_pow_le_pow_of_one_le baseLower (Nat.zero_le dimension)
  have colNonneg : 0 ≤ colBound :=
    mul_nonneg rowNonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) factorLower)
  have rowLeCol : rowBound ≤ colBound := by
    dsimp only [colBound]
    nlinarith
  exact l2_opNorm_le_of_row_col_sum matrix rowBound colBound rowNonneg colNonneg rowLeCol
    rowSumBound
    (col_sum_norm_le_of_row_sum_of_within matrix rowBound rowNonneg radius rowSumBound propagation)

/-- The two matrices of the recovery, which are finite geometric series, have norms that are bounded
independently of the size of the torus. -/
private lemma recovery_geometric_norm_bounds
    (dimension : ℕ) (direction : Fin dimension)
    (potentialBound : ℝ) (potentialLower : 1 ≤ potentialBound) (depth : ℕ)
    (modulus : ℕ) [NeZero modulus] (modulusLower : 3 ≤ modulus)
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (potentialEstimate : ∀ site, |potential site| ≤ potentialBound)
    (active kept : Finset (Fin dimension → ZMod modulus))
    (siteRank : (Fin dimension → ZMod modulus) → ℕ)
    (disjointSets : Disjoint active kept)
    (rankBound : ∀ site ∈ kept, siteRank site ≤ depth)
    (successorClosure : ∀ site ∈ kept, ∀ target ∈ successors direction site,
      target ∈ active ∨ (target ∈ kept ∧ siteRank target < siteRank site)) :
    let inverse :=
      ∑ exponent ∈ Finset.range (depth + 1),
        recoveryTransfer potential direction kept ^ exponent
    ‖inverse * recoveryBoundary potential direction active kept‖ ≤
        ((depth : ℝ) + 2) * (2 * (dimension : ℝ) + potentialBound) ^ (depth + 1) *
          (4 * (depth : ℝ) + 5) ^ dimension ∧
      ‖inverse * recoveryForcing direction kept‖ ≤
        ((depth : ℝ) + 2) * (2 * (dimension : ℝ) + potentialBound) ^ (depth + 1) *
          (4 * (depth : ℝ) + 5) ^ dimension := by
  classical
  dsimp only
  let transfer := recoveryTransfer potential direction kept
  let inverse := ∑ exponent ∈ Finset.range (depth + 1), transfer ^ exponent
  let boundary := recoveryBoundary potential direction active kept
  let forcing := recoveryForcing direction kept
  let rowBase : ℝ := 2 * (dimension : ℝ) + potentialBound
  have dimensionNonneg : 0 ≤ (dimension : ℝ) := Nat.cast_nonneg dimension
  have rowBaseLower : 1 ≤ rowBase := by
    dsimp only [rowBase]
    linarith
  have rowBaseNonneg : 0 ≤ rowBase := by linarith
  have transferRowBound : ∀ source, (∑ target, ‖transfer source target‖) ≤ rowBase :=
    recoveryTransfer_row_sum_norm_le potential direction kept potentialBound potentialEstimate
  have inverseRowBound (source : Fin dimension → ZMod modulus) :
      (∑ target, ‖inverse source target‖) ≤ ((depth : ℝ) + 1) * rowBase ^ depth := by
    calc
      (∑ target, ‖inverse source target‖)
        ≤ ∑ exponent ∈ Finset.range (depth + 1), rowBase ^ exponent :=
          matrix_sum_row_sum_norm_le (Finset.range (depth + 1))
            (fun exponent => transfer ^ exponent)
            (fun exponent => rowBase ^ exponent)
            (fun exponent _ rowSite =>
              matrix_power_row_sum_norm_le transfer rowBase rowBaseNonneg
                transferRowBound exponent rowSite)
            source
      _ ≤ ∑ _exponent ∈ Finset.range (depth + 1), rowBase ^ depth := by
          refine Finset.sum_le_sum fun exponent exponentMembership => ?_
          have exponentLe : exponent ≤ depth := by
            have rangeBound := Finset.mem_range.mp exponentMembership
            omega
          exact real_pow_le_pow_of_one_le rowBaseLower exponentLe
      _ = ((depth : ℝ) + 1) * rowBase ^ depth := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have inversePropagation :
      ∀ source target, inverse source target ≠ 0 → within (2 * depth) source target := by
    refine matrix_sum_within (Finset.range (depth + 1))
      (fun exponent => transfer ^ exponent) ?_
    intro exponent exponentMembership source target entryNonzero
    have exponentBound : exponent ≤ depth := by
      have rangeBound := Finset.mem_range.mp exponentMembership
      omega
    have powerPropagation :=
      matrix_power_within transfer
        (recoveryTransfer_within potential direction kept)
        exponent source target entryNonzero
    exact within_mono (Nat.mul_le_mul_left 2 exponentBound) powerPropagation
  have boundaryRowBound : ∀ source, (∑ target, ‖boundary source target‖) ≤ rowBase :=
    recoveryBoundary_row_sum_norm_le potential direction active kept
      potentialBound potentialLower potentialEstimate
  have forcingRowBound : ∀ source, (∑ target, ‖forcing source target‖) ≤ 1 :=
    recoveryForcing_row_sum_norm_le direction kept
  have rowCapNonneg : 0 ≤ ((depth : ℝ) + 2) * rowBase ^ (depth + 1) := by
    have depthNonneg : 0 ≤ (depth : ℝ) := Nat.cast_nonneg depth
    exact mul_nonneg (by linarith) (pow_nonneg rowBaseNonneg (depth + 1))
  have recoveryRowBound (source : Fin dimension → ZMod modulus) :
      (∑ target, ‖(inverse * boundary) source target‖) ≤
        ((depth : ℝ) + 2) * rowBase ^ (depth + 1) := by
    calc
      (∑ target, ‖(inverse * boundary) source target‖)
        ≤ (((depth : ℝ) + 1) * rowBase ^ depth) * rowBase :=
          matrix_mul_row_sum_norm_le inverse boundary
            (((depth : ℝ) + 1) * rowBase ^ depth) rowBase
            rowBaseNonneg inverseRowBound boundaryRowBound source
      _ = ((depth : ℝ) + 1) * rowBase ^ (depth + 1) := by
          rw [mul_assoc, ← pow_succ]
      _ ≤ ((depth : ℝ) + 2) * rowBase ^ (depth + 1) := by
          have powNonneg : 0 ≤ rowBase ^ (depth + 1) := pow_nonneg rowBaseNonneg (depth + 1)
          nlinarith
  have forcingProductRowBound (source : Fin dimension → ZMod modulus) :
      (∑ target, ‖(inverse * forcing) source target‖) ≤
        ((depth : ℝ) + 2) * rowBase ^ (depth + 1) := by
    have powStep : rowBase ^ depth ≤ rowBase ^ (depth + 1) :=
      real_pow_le_pow_of_one_le rowBaseLower (Nat.le_succ depth)
    have depthNonneg : 0 ≤ (depth : ℝ) := Nat.cast_nonneg depth
    have powNonneg : 0 ≤ rowBase ^ (depth + 1) := pow_nonneg rowBaseNonneg (depth + 1)
    calc
      (∑ target, ‖(inverse * forcing) source target‖)
        ≤ (((depth : ℝ) + 1) * rowBase ^ depth) * 1 :=
          matrix_mul_row_sum_norm_le inverse forcing
            (((depth : ℝ) + 1) * rowBase ^ depth) 1
            (by norm_num) inverseRowBound forcingRowBound source
      _ = ((depth : ℝ) + 1) * rowBase ^ depth := mul_one _
      _ ≤ ((depth : ℝ) + 1) * rowBase ^ (depth + 1) :=
          mul_le_mul_of_nonneg_left powStep (by linarith)
      _ ≤ ((depth : ℝ) + 2) * rowBase ^ (depth + 1) := by
          nlinarith
  have recoveryPropagation :
      ∀ source target, (inverse * boundary) source target ≠ 0 →
        within (2 * depth + 2) source target :=
    matrix_mul_within inverse boundary inversePropagation
      (recoveryBoundary_within potential direction active kept)
  have forcingProductPropagation :
      ∀ source target, (inverse * forcing) source target ≠ 0 →
        within (2 * depth + 2) source target := by
    intro source target entryNonzero
    exact within_mono (by omega : 2 * depth + 1 ≤ 2 * depth + 2)
      (matrix_mul_within inverse forcing inversePropagation
        (recoveryForcing_within direction kept) source target entryNonzero)
  have factorEq :
      (2 * ((2 * depth + 2 : ℕ) : ℝ) + 1) ^ dimension = (4 * (depth : ℝ) + 5) ^ dimension := by
    congr 1
    push_cast
    ring
  constructor
  · have boundStep :=
      norm_le_of_row_sum_of_within (inverse * boundary)
        (((depth : ℝ) + 2) * rowBase ^ (depth + 1)) rowCapNonneg
        (2 * depth + 2) recoveryRowBound recoveryPropagation
    rw [factorEq] at boundStep
    exact boundStep
  · have boundStep :=
      norm_le_of_row_sum_of_within (inverse * forcing)
        (((depth : ℝ) + 2) * rowBase ^ (depth + 1)) rowCapNonneg
        (2 * depth + 2) forcingProductRowBound forcingProductPropagation
    rw [factorEq] at boundStep
    exact boundStep

/-- The local recovery with an explicit constant that does not depend on the size of the torus. -/
private lemma local_recovery_with_bound
    (dimension : ℕ) (direction : Fin dimension)
    (potentialBound : ℝ) (potentialLower : 1 ≤ potentialBound) (depth : ℕ)
    (modulus : ℕ) [NeZero modulus] (modulusLower : 3 ≤ modulus)
    (potential : (Fin dimension → ZMod modulus) → ℝ)
    (potentialEstimate : ∀ site, |potential site| ≤ potentialBound)
    (active kept : Finset (Fin dimension → ZMod modulus))
    (siteRank : (Fin dimension → ZMod modulus) → ℕ)
    (disjointSets : Disjoint active kept)
    (rankBound : ∀ site ∈ kept, siteRank site ≤ depth)
    (successorClosure : ∀ site ∈ kept, ∀ target ∈ successors direction site,
      target ∈ active ∨ (target ∈ kept ∧ siteRank target < siteRank site)) :
    ∃ recovery errorMatrix :
        Matrix (Fin dimension → ZMod modulus) (Fin dimension → ZMod modulus) ℂ,
      diagonal (fun site => if site ∈ active ∪ kept then (1 : ℂ) else 0) =
        recovery * diagonal (fun site => if site ∈ active then (1 : ℂ) else 0) +
          errorMatrix * torusMatrix potential ∧
      (∀ source target, target ∉ active → recovery source target = 0) ∧
      (∀ source target, source ∉ active ∪ kept → recovery source target = 0) ∧
      (∀ source ∈ active, ∀ target,
        recovery source target = if source = target then 1 else 0) ∧
      (∀ source target, recovery source target ≠ 0 →
        within (2 * depth + 2) source target) ∧
      (∀ source target, errorMatrix source target ≠ 0 →
        within (2 * depth + 2) source target) ∧
      ‖recovery‖ ≤
        ((depth : ℝ) + 2) * (2 * (dimension : ℝ) + potentialBound) ^ (depth + 1) *
          (4 * (depth : ℝ) + 5) ^ dimension ∧
      ‖errorMatrix‖ ≤
        ((depth : ℝ) + 2) * (2 * (dimension : ℝ) + potentialBound) ^ (depth + 1) *
          (4 * (depth : ℝ) + 5) ^ dimension := by
  classical
  let transfer := recoveryTransfer potential direction kept
  have transferNilpotent : transfer ^ (depth + 1) = 0 :=
    recoveryTransfer_nilpotent potential direction active kept siteRank depth
      disjointSets rankBound successorClosure
  have transferInverse :
      (∑ exponent ∈ Finset.range (depth + 1), transfer ^ exponent) *
        (1 - transfer) = 1 := by
    rw [matrix_geometric_sum_mul_one_sub, transferNilpotent, sub_zero]
  have inversePropagation :
      ∀ source target,
        (∑ exponent ∈ Finset.range (depth + 1), transfer ^ exponent) source target ≠ 0 →
          within (2 * depth) source target := by
    refine matrix_sum_within (Finset.range (depth + 1))
      (fun exponent => transfer ^ exponent) ?_
    intro exponent exponentMembership source target entryNonzero
    have exponentBound : exponent ≤ depth := by
      have rangeBound := Finset.mem_range.mp exponentMembership
      omega
    have powerPropagation :=
      matrix_power_within transfer
        (recoveryTransfer_within potential direction kept)
        exponent source target entryNonzero
    exact within_mono (Nat.mul_le_mul_left 2 exponentBound) powerPropagation
  let inverse := ∑ exponent ∈ Finset.range (depth + 1), transfer ^ exponent
  let boundary := recoveryBoundary potential direction active kept
  let forcing := recoveryForcing direction kept
  let recovery := inverse * boundary
  let errorMatrix := inverse * forcing
  have boundaryRight :
      boundary * diagonal (fun site => if site ∈ active then (1 : ℂ) else 0) =
        boundary := by
    apply matrix_mul_indicator_diagonal
    intro source target targetNotActive
    exact recoveryBoundary_column_zero potential direction active kept
      source target targetNotActive
  have inverseRow (source : Fin dimension → ZMod modulus)
      (sourceNotKept : source ∉ kept) (target : Fin dimension → ZMod modulus) :
      inverse source target = if source = target then 1 else 0 := by
    refine matrix_geometric_sum_row_identity transfer source ?_ depth target
    intro column
    simp [transfer, recoveryTransfer, sourceNotKept]
  have recoveryRow (source : Fin dimension → ZMod modulus)
      (sourceNotKept : source ∉ kept) (target : Fin dimension → ZMod modulus) :
      recovery source target = boundary source target := by
    exact matrix_mul_row_identity inverse boundary source
      (inverseRow source sourceNotKept) target
  have normEstimates := recovery_geometric_norm_bounds dimension direction
    potentialBound potentialLower depth modulus modulusLower potential potentialEstimate
    active kept siteRank disjointSets rankBound successorClosure
  refine ⟨recovery, errorMatrix, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change diagonal (fun site => if site ∈ active ∪ kept then (1 : ℂ) else 0) =
      (inverse * boundary) *
          diagonal (fun site => if site ∈ active then (1 : ℂ) else 0) +
        (inverse * forcing) * torusMatrix potential
    calc
      diagonal (fun site => if site ∈ active ∪ kept then (1 : ℂ) else 0) =
          (inverse * (1 - transfer)) *
            diagonal (fun site => if site ∈ active ∪ kept then (1 : ℂ) else 0) := by
        rw [show inverse * (1 - transfer) = 1 from transferInverse, one_mul]
      _ = inverse *
          ((1 - transfer) *
            diagonal (fun site => if site ∈ active ∪ kept then (1 : ℂ) else 0)) :=
        mul_assoc _ _ _
      _ = inverse * (boundary + forcing * torusMatrix potential) := by
        congr 1
        exact recovery_base_equation modulusLower potential direction active kept
          siteRank disjointSets successorClosure
      _ = inverse * boundary + (inverse * forcing) * torusMatrix potential := by
        simp only [mul_add, mul_assoc]
      _ = (inverse * boundary) *
            diagonal (fun site => if site ∈ active then (1 : ℂ) else 0) +
          (inverse * forcing) * torusMatrix potential := by
        simp only [mul_assoc, boundaryRight]
  · intro source target targetNotActive
    change (∑ middle, inverse source middle * boundary middle target) = 0
    apply Finset.sum_eq_zero
    intro middle middleMembership
    have boundaryZero : boundary middle target = 0 :=
      recoveryBoundary_column_zero potential direction active kept
        middle target targetNotActive
    rw [boundaryZero, mul_zero]
  · intro source target sourceOutside
    have sourceNotKept : source ∉ kept := by
      intro sourceKept
      exact sourceOutside (Finset.mem_union.mpr (Or.inr sourceKept))
    have sourceNotActive : source ∉ active := by
      intro sourceActive
      exact sourceOutside (Finset.mem_union.mpr (Or.inl sourceActive))
    rw [recoveryRow source sourceNotKept target]
    simp [boundary, recoveryBoundary, sourceNotActive, sourceNotKept]
  · intro source sourceActive target
    have sourceNotKept : source ∉ kept := by
      intro sourceKept
      exact Finset.disjoint_left.mp disjointSets sourceActive sourceKept
    rw [recoveryRow source sourceNotKept target]
    simp [boundary, recoveryBoundary, sourceActive]
  · intro source target entryNonzero
    exact matrix_mul_within inverse boundary inversePropagation
      (recoveryBoundary_within potential direction active kept)
      source target entryNonzero
  · intro source target entryNonzero
    exact within_mono (by omega : 2 * depth + 1 ≤ 2 * depth + 2)
      (matrix_mul_within inverse forcing inversePropagation
        (recoveryForcing_within direction kept) source target entryNonzero)
  · exact normEstimates.1
  · exact normEstimates.2

/-- **Lemma 5.1** for one potential. `A` are the active sites, `K` the terminal sites that are kept.
All successors of a kept site are active or kept, and `rank` decreases along the kept ones. -/
theorem local_recovery (d : ℕ) (j₀ : Fin d) (M : ℝ) (hM : 1 ≤ M) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (v : (Fin d → ZMod L) → ℝ),
      (∀ x, |v x| ≤ M) → ∀ (A K : Finset (Fin d → ZMod L)) (rank : (Fin d → ZMod L) → ℕ),
      Disjoint A K → (∀ x ∈ K, rank x ≤ n) →
      (∀ x ∈ K, ∀ y ∈ successors j₀ x, y ∈ A ∨ (y ∈ K ∧ rank y < rank x)) →
      ∃ Lam J : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ,
        diagonal (fun i => if i ∈ A ∪ K then (1 : ℂ) else 0) =
          Lam * diagonal (fun i => if i ∈ A then (1 : ℂ) else 0) + J * torusMatrix v ∧
        (∀ i k, k ∉ A → Lam i k = 0) ∧ (∀ i k, i ∉ A ∪ K → Lam i k = 0) ∧
        (∀ i ∈ A, ∀ k, Lam i k = if i = k then 1 else 0) ∧
        (∀ i k, Lam i k ≠ 0 → within (2 * n + 2) i k) ∧
        (∀ i k, J i k ≠ 0 → within (2 * n + 2) i k) ∧ ‖Lam‖ ≤ C ∧ ‖J‖ ≤ C := by
  let bound : ℝ :=
    ((n : ℝ) + 2) * (2 * (d : ℝ) + M) ^ (n + 1) *
      (4 * (n : ℝ) + 5) ^ d
  have dimensionNonnegative : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  have basePositive : 0 < 2 * (d : ℝ) + M := by
    linarith
  refine ⟨bound, ?_, ?_⟩
  · dsimp only [bound]
    positivity
  · intro modulus modulusNonzero modulusLower potential potentialEstimate
      active kept siteRank disjointSets rankBound successorClosure
    exact local_recovery_with_bound d j₀ M hM n modulus modulusLower
      potential potentialEstimate active kept siteRank disjointSets rankBound
      successorClosure

end AndersonDiffusion.Fixed
