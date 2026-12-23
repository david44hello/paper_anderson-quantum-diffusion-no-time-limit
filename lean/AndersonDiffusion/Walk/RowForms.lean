-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements

/-!
# Proposition 3.4(1) from the comparison of the inverse forms

The construction gives the comparison (3.4) of the inverse form of the Ward Laplacian on the active
sites with the reference form `τ X₀ + (1 - τ) P⁻²` of (3.3). By duality the Ward Laplacian is
compared with the Schur complement of `P² (1 - Q)`, and the bound (3.10) for the rows of the walk
follows from the plane-wave step `prop_3_4_1`.
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open Matrix

/-- The value at the charge `y` of the form that is dual to the quadratic form of `M`, if the supremum is finite. Lean
gives `0` otherwise. -/
noncomputable def dualForm {V : Type*} [Fintype V] (M : Matrix V V ℝ) (y : V → ℝ) : ℝ :=
  sSup (Set.range fun f : V → ℝ => 2 * (y ⬝ᵥ f) - f ⬝ᵥ M *ᵥ f)

private noncomputable def avgMatrix (Idx : Type*) [Fintype Idx] : Matrix Idx Idx ℝ :=
  Matrix.of fun _ _ => (Fintype.card Idx : ℝ)⁻¹

private theorem dotProduct_comm_eq {Idx : Type*} [Fintype Idx] (vec1 vec2 : Idx → ℝ) :
    vec1 ⬝ᵥ vec2 = vec2 ⬝ᵥ vec1 := by
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun idx _ => mul_comm (vec1 idx) (vec2 idx)

private theorem mulVec_mulVec_eq {Idx : Type*} [Fintype Idx]
    (matA matB : Matrix Idx Idx ℝ) (vec : Idx → ℝ) :
    matA *ᵥ (matB *ᵥ vec) = (matA * matB) *ᵥ vec := by
  ext idx
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun jdx _ =>
    Finset.sum_congr rfl fun kdx _ => by ring

private theorem isSymm_apply {Idx : Type*} {matM : Matrix Idx Idx ℝ}
    (hSymm : matM.IsSymm) (idx jdx : Idx) : matM jdx idx = matM idx jdx := by
  have hEq : matMᵀ = matM := hSymm
  have hEntry : matMᵀ idx jdx = matM idx jdx :=
    congrArg (fun mat : Matrix Idx Idx ℝ => mat idx jdx) hEq
  simpa only [Matrix.transpose_apply] using hEntry

private theorem quad_symm {Idx : Type*} [Fintype Idx] {matM : Matrix Idx Idx ℝ}
    (hSymm : matM.IsSymm) (vec1 vec2 : Idx → ℝ) :
    vec1 ⬝ᵥ (matM *ᵥ vec2) = vec2 ⬝ᵥ (matM *ᵥ vec1) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun jdx _ => ?_
  have hEntry : matM jdx idx = matM idx jdx := isSymm_apply hSymm idx jdx
  rw [hEntry]
  ring

private theorem quad_sub {Idx : Type*} [Fintype Idx] {matM : Matrix Idx Idx ℝ}
    (hSymm : matM.IsSymm) (vec1 vec2 : Idx → ℝ) :
    (vec1 - vec2) ⬝ᵥ (matM *ᵥ (vec1 - vec2)) =
      vec1 ⬝ᵥ (matM *ᵥ vec1) - 2 * (vec1 ⬝ᵥ (matM *ᵥ vec2)) + vec2 ⬝ᵥ (matM *ᵥ vec2) := by
  have hSub : matM *ᵥ (vec1 - vec2) = matM *ᵥ vec1 - matM *ᵥ vec2 := by
    ext idx
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hExpand : ∀ uVec1 uVec2 vVec1 vVec2 : Idx → ℝ,
      (uVec1 - uVec2) ⬝ᵥ (vVec1 - vVec2) =
        uVec1 ⬝ᵥ vVec1 - uVec1 ⬝ᵥ vVec2 - uVec2 ⬝ᵥ vVec1 + uVec2 ⬝ᵥ vVec2 := by
    intro uVec1 uVec2 vVec1 vVec2
    simp only [dotProduct, Pi.sub_apply]
    have hTerm : ∀ idx : Idx,
        (uVec1 idx - uVec2 idx) * (vVec1 idx - vVec2 idx) =
          uVec1 idx * vVec1 idx - uVec1 idx * vVec2 idx -
            uVec2 idx * vVec1 idx + uVec2 idx * vVec2 idx := fun idx => by ring
    simp only [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hSub, hExpand, quad_symm hSymm vec2 vec1]
  ring

private theorem quad_smul_sub {Idx : Type*} [Fintype Idx] {matM : Matrix Idx Idx ℝ}
    (hSymm : matM.IsSymm) (coeff : ℝ) (vec1 vec2 : Idx → ℝ) :
    (coeff • vec1 - vec2) ⬝ᵥ (matM *ᵥ (coeff • vec1 - vec2)) =
      coeff ^ 2 * (vec1 ⬝ᵥ (matM *ᵥ vec1)) - 2 * coeff * (vec2 ⬝ᵥ (matM *ᵥ vec1)) +
        vec2 ⬝ᵥ (matM *ᵥ vec2) := by
  rw [quad_sub hSymm (coeff • vec1) vec2]
  have hSmulVec : matM *ᵥ (coeff • vec1) = coeff • (matM *ᵥ vec1) := by
    ext idx
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun jdx _ => by ring
  have hSmulDot1 : (coeff • vec1) ⬝ᵥ (matM *ᵥ (coeff • vec1)) =
      coeff ^ 2 * (vec1 ⬝ᵥ (matM *ᵥ vec1)) := by
    rw [hSmulVec]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx _ => by ring
  have hSmulDot2 : (coeff • vec1) ⬝ᵥ (matM *ᵥ vec2) = coeff * (vec2 ⬝ᵥ (matM *ᵥ vec1)) := by
    rw [← quad_symm hSymm vec1 vec2]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun idx _ => by ring
  rw [hSmulDot1, hSmulDot2]
  ring

private theorem avgMatrix_isSymm (Idx : Type*) [Fintype Idx] : (avgMatrix Idx).IsSymm := by
  ext idx jdx
  simp [avgMatrix]

private theorem avgMatrix_mulVec_apply {Idx : Type*} [Fintype Idx] (vec : Idx → ℝ) (idx : Idx) :
    (avgMatrix Idx *ᵥ vec) idx = (Fintype.card Idx : ℝ)⁻¹ * ∑ jdx : Idx, vec jdx := by
  simp only [Matrix.mulVec, dotProduct, avgMatrix, Matrix.of_apply, Finset.mul_sum]

private theorem avgMatrix_mulVec_of_sum_zero {Idx : Type*} [Fintype Idx] {vec : Idx → ℝ}
    (hSum : ∑ idx : Idx, vec idx = 0) : avgMatrix Idx *ᵥ vec = 0 := by
  ext idx
  rw [avgMatrix_mulVec_apply, hSum, mul_zero, Pi.zero_apply]

private theorem avgMatrix_mul_avgMatrix (Idx : Type*) [Fintype Idx] [Nonempty Idx] :
    avgMatrix Idx * avgMatrix Idx = avgMatrix Idx := by
  have hCardNe : (Fintype.card Idx : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext idx jdx
  simp only [Matrix.mul_apply, avgMatrix, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  calc (Fintype.card Idx : ℝ) * ((Fintype.card Idx : ℝ)⁻¹ * (Fintype.card Idx : ℝ)⁻¹)
      = ((Fintype.card Idx : ℝ) * (Fintype.card Idx : ℝ)⁻¹) * (Fintype.card Idx : ℝ)⁻¹ := by ring
    _ = 1 * (Fintype.card Idx : ℝ)⁻¹ := by rw [mul_inv_cancel₀ hCardNe]
    _ = (Fintype.card Idx : ℝ)⁻¹ := one_mul _

private theorem quad_avgMatrix {Idx : Type*} [Fintype Idx] (vec : Idx → ℝ) :
    vec ⬝ᵥ (avgMatrix Idx *ᵥ vec) = (Fintype.card Idx : ℝ)⁻¹ * (∑ idx : Idx, vec idx) ^ 2 := by
  simp only [dotProduct, avgMatrix_mulVec_apply]
  rw [← Finset.sum_mul]
  ring

private theorem dotProduct_avgMatrix_of_sum_zero {Idx : Type*} [Fintype Idx]
    {charge : Idx → ℝ} (hSum : ∑ idx : Idx, charge idx = 0) (vec : Idx → ℝ) :
    charge ⬝ᵥ (avgMatrix Idx *ᵥ vec) = 0 := by
  simp only [dotProduct, avgMatrix_mulVec_apply]
  rw [← Finset.sum_mul, hSum, zero_mul]

private theorem one_sub_avgMatrix_mulVec {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (vec : Idx → ℝ) : (1 - avgMatrix Idx) *ᵥ vec = vec - avgMatrix Idx *ᵥ vec := by
  ext idx
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, sub_mul,
    Finset.sum_sub_distrib, Pi.sub_apply]
  have hOneVec : ∑ jdx : Idx, (if idx = jdx then (1 : ℝ) else 0) * vec jdx = vec idx := by
    have hTerm : ∀ jdx : Idx,
        (if idx = jdx then (1 : ℝ) else 0) * vec jdx = if jdx = idx then vec idx else 0 := by
      intro jdx
      by_cases hEq : idx = jdx
      · subst hEq; simp
      · simp [hEq, Ne.symm hEq]
    simp [hTerm]
  rw [hOneVec]

private theorem mul_avgMatrix_eq_zero {Idx : Type*} [Fintype Idx] {matM : Matrix Idx Idx ℝ}
    (hOne : matM *ᵥ (fun _ => 1) = 0) : matM * avgMatrix Idx = 0 := by
  ext idx jdx
  simp only [Matrix.mul_apply, avgMatrix, Matrix.of_apply, Matrix.zero_apply]
  rw [← Finset.sum_mul]
  have hRow : ∑ kdx : Idx, matM idx kdx = 0 := by
    have hAt := congr_fun hOne idx
    simpa [Matrix.mulVec, dotProduct] using hAt
  rw [hRow, zero_mul]

private theorem avgMatrix_mul_eq_zero {Idx : Type*} [Fintype Idx] {matM : Matrix Idx Idx ℝ}
    (hSymm : matM.IsSymm) (hOne : matM *ᵥ (fun _ => 1) = 0) : avgMatrix Idx * matM = 0 := by
  calc avgMatrix Idx * matM
      = (avgMatrix Idx)ᵀ * matMᵀ := by rw [avgMatrix_isSymm, hSymm]
    _ = (matM * avgMatrix Idx)ᵀ := (Matrix.transpose_mul matM (avgMatrix Idx)).symm
    _ = (0 : Matrix Idx Idx ℝ)ᵀ := by rw [mul_avgMatrix_eq_zero hOne]
    _ = 0 := Matrix.transpose_zero

private theorem sum_mulVec_eq_zero {Idx : Type*} [Fintype Idx] {matM : Matrix Idx Idx ℝ}
    (hSymm : matM.IsSymm) (hOne : matM *ᵥ (fun _ => 1) = 0) (vec : Idx → ℝ) :
    ∑ idx : Idx, (matM *ᵥ vec) idx = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun jdx _ => ?_
  rw [← Finset.sum_mul]
  have hRow : ∑ idx : Idx, matM idx jdx = 0 := by
    have hAt := congr_fun hOne jdx
    have hSwap : ∀ idx : Idx, matM idx jdx = matM jdx idx := fun idx =>
      isSymm_apply hSymm jdx idx
    simp_rw [hSwap]
    simpa [Matrix.mulVec, dotProduct] using hAt
  rw [hRow, zero_mul]

private theorem exists_neutral_inv {Idx : Type*} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]
    (matM : Matrix Idx Idx ℝ) (hSymm : matM.IsSymm)
    (hPos : ∀ vec : Idx → ℝ, 0 ≤ vec ⬝ᵥ (matM *ᵥ vec))
    (hOne : matM *ᵥ (fun _ => 1) = 0)
    (hKer : ∀ vec : Idx → ℝ, matM *ᵥ vec = 0 → ∀ idx jdx, vec idx = vec jdx) :
    ∃ matX : Matrix Idx Idx ℝ,
      matX.IsSymm ∧ matX * matM = 1 - avgMatrix Idx ∧ matM * matX = 1 - avgMatrix Idx := by
  let matA : Matrix Idx Idx ℝ := matM + avgMatrix Idx
  have hASymm : matA.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, hSymm, avgMatrix_isSymm]
  have hKerA : ∀ vec : Idx → ℝ, matA *ᵥ vec = 0 → vec = 0 := by
    intro vec hZero
    have hDot : vec ⬝ᵥ (matA *ᵥ vec) = 0 := by
      simp [hZero, dotProduct]
    have hSplit : vec ⬝ᵥ (matA *ᵥ vec) =
        vec ⬝ᵥ (matM *ᵥ vec) + vec ⬝ᵥ (avgMatrix Idx *ᵥ vec) := by
      simp only [dotProduct, Matrix.mulVec, matA, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib, mul_add]
    have hCardPos : (0 : ℝ) < (Fintype.card Idx : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hJNonneg : 0 ≤ vec ⬝ᵥ (avgMatrix Idx *ᵥ vec) := by
      rw [quad_avgMatrix]
      positivity
    have hJZero : vec ⬝ᵥ (avgMatrix Idx *ᵥ vec) = 0 := by
      linarith [hPos vec]
    rw [quad_avgMatrix] at hJZero
    have hSqZero : (∑ idx : Idx, vec idx) ^ 2 = 0 :=
      (mul_eq_zero.mp hJZero).resolve_left (inv_ne_zero hCardPos.ne')
    have hSumZero : ∑ idx : Idx, vec idx = 0 := sq_eq_zero_iff.mp hSqZero
    have hJVec : avgMatrix Idx *ᵥ vec = 0 := avgMatrix_mulVec_of_sum_zero hSumZero
    have hMVec : matM *ᵥ vec = 0 := by
      ext idx
      have hAt := congr_fun hZero idx
      have hJAt := congr_fun hJVec idx
      have hAddAt : (matA *ᵥ vec) idx = (matM *ᵥ vec) idx + (avgMatrix Idx *ᵥ vec) idx := by
        simp only [Matrix.mulVec, dotProduct, matA, Matrix.add_apply, add_mul,
          Finset.sum_add_distrib]
      rw [hAddAt, hJAt, Pi.zero_apply, add_zero] at hAt
      exact hAt
    have hConst := hKer vec hMVec
    obtain ⟨baseIdx⟩ := ‹Nonempty Idx›
    have hSumConst : ∑ idx : Idx, vec idx = (Fintype.card Idx : ℝ) * vec baseIdx := by
      calc ∑ idx : Idx, vec idx
          = ∑ _idx : Idx, vec baseIdx := Finset.sum_congr rfl fun idx _ => hConst idx baseIdx
        _ = (Fintype.card Idx : ℝ) * vec baseIdx := by
            simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hSumConst] at hSumZero
    have hBaseZero : vec baseIdx = 0 := (mul_eq_zero.mp hSumZero).resolve_left hCardPos.ne'
    ext idx
    rw [hConst idx baseIdx, hBaseZero, Pi.zero_apply]
  let linA : (Idx → ℝ) →ₗ[ℝ] (Idx → ℝ) :=
    { toFun := fun vec => matA *ᵥ vec
      map_add' := fun vec1 vec2 => by
        ext idx
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun scalar vec => by
        ext idx
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun jdx _ => by ring }
  have hInj : Function.Injective linA := by
    intro vec1 vec2 hEq
    have hSubZero : matA *ᵥ (vec1 - vec2) = 0 := by
      ext idx
      have hAt := congr_fun hEq idx
      change (matA *ᵥ vec1) idx = (matA *ᵥ vec2) idx at hAt
      have hSubAt : (matA *ᵥ (vec1 - vec2)) idx = (matA *ᵥ vec1) idx - (matA *ᵥ vec2) idx := by
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hSubAt, hAt, sub_self, Pi.zero_apply]
    exact sub_eq_zero.mp (hKerA (vec1 - vec2) hSubZero)
  have hSurj : Function.Surjective linA := LinearMap.injective_iff_surjective.mp hInj
  let cols : Idx → (Idx → ℝ) := fun jdx => Classical.choose (hSurj (Pi.single jdx (1 : ℝ)))
  have hCols : ∀ jdx : Idx, matA *ᵥ cols jdx = Pi.single jdx (1 : ℝ) :=
    fun jdx => Classical.choose_spec (hSurj (Pi.single jdx (1 : ℝ)))
  let matInv : Matrix Idx Idx ℝ := Matrix.of fun idx jdx => cols jdx idx
  have hRightInv : matA * matInv = 1 := by
    ext idx jdx
    have hEntry : (matA * matInv) idx jdx = (matA *ᵥ cols jdx) idx := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, matInv, Matrix.of_apply]
    rw [hEntry, hCols jdx]
    by_cases hEq : idx = jdx
    · subst hEq; simp [Pi.single_apply, Matrix.one_apply]
    · simp [Pi.single_apply, Matrix.one_apply, hEq, Ne.symm hEq]
  have hLeftInvT : matInvᵀ * matA = 1 := by
    calc matInvᵀ * matA
        = matInvᵀ * matAᵀ := by rw [hASymm]
      _ = (matA * matInv)ᵀ := (Matrix.transpose_mul matA matInv).symm
      _ = (1 : Matrix Idx Idx ℝ)ᵀ := by rw [hRightInv]
      _ = 1 := Matrix.transpose_one
  have hInvSymm : matInv.IsSymm := by
    calc matInvᵀ
        = matInvᵀ * 1 := (mul_one _).symm
      _ = matInvᵀ * (matA * matInv) := by rw [hRightInv]
      _ = (matInvᵀ * matA) * matInv := (mul_assoc _ _ _).symm
      _ = 1 * matInv := by rw [hLeftInvT]
      _ = matInv := one_mul _
  have hLeftInv : matInv * matA = 1 := by
    rwa [hInvSymm] at hLeftInvT
  have hInvJ : matInv * avgMatrix Idx = avgMatrix Idx := by
    have hAJ : matA * avgMatrix Idx = avgMatrix Idx := by
      rw [add_mul, mul_avgMatrix_eq_zero hOne, zero_add, avgMatrix_mul_avgMatrix]
    calc matInv * avgMatrix Idx
        = matInv * (matA * avgMatrix Idx) := by rw [hAJ]
      _ = (matInv * matA) * avgMatrix Idx := (mul_assoc _ _ _).symm
      _ = 1 * avgMatrix Idx := by rw [hLeftInv]
      _ = avgMatrix Idx := one_mul _
  let matX : Matrix Idx Idx ℝ := matInv - avgMatrix Idx
  have hXSymm : matX.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, hInvSymm, avgMatrix_isSymm]
  have hMatM : matM = matA - avgMatrix Idx := (add_sub_cancel_right matM (avgMatrix Idx)).symm
  have hXLeft : matX * matM = 1 - avgMatrix Idx := by
    calc (matInv - avgMatrix Idx) * matM
        = matInv * matM - avgMatrix Idx * matM := sub_mul _ _ _
      _ = matInv * matM - 0 := by rw [avgMatrix_mul_eq_zero hSymm hOne]
      _ = matInv * (matA - avgMatrix Idx) := by rw [sub_zero, hMatM]
      _ = matInv * matA - matInv * avgMatrix Idx := mul_sub _ _ _
      _ = 1 - avgMatrix Idx := by rw [hLeftInv, hInvJ]
  have hXRight : matM * matX = 1 - avgMatrix Idx := by
    calc matM * matX
        = matMᵀ * matXᵀ := by rw [hSymm, hXSymm]
      _ = (matX * matM)ᵀ := (Matrix.transpose_mul matX matM).symm
      _ = (1 - avgMatrix Idx)ᵀ := by rw [hXLeft]
      _ = 1 - avgMatrix Idx := by
          rw [Matrix.transpose_sub, Matrix.transpose_one, avgMatrix_isSymm]
  exact ⟨matX, hXSymm, hXLeft, hXRight⟩

private theorem dualForm_eq_of_neutral_inv {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {matM matX : Matrix Idx Idx ℝ} (hSymm : matM.IsSymm)
    (hPos : ∀ vec : Idx → ℝ, 0 ≤ vec ⬝ᵥ (matM *ᵥ vec))
    (hRight : matM * matX = 1 - avgMatrix Idx)
    {charge : Idx → ℝ} (hNeutral : ∑ idx : Idx, charge idx = 0) :
    dualForm matM charge = charge ⬝ᵥ (matX *ᵥ charge) ∧
      ∀ vec : Idx → ℝ, 2 * (charge ⬝ᵥ vec) - vec ⬝ᵥ (matM *ᵥ vec) ≤ dualForm matM charge := by
  let sol : Idx → ℝ := matX *ᵥ charge
  have hSol : matM *ᵥ sol = charge := by
    calc matM *ᵥ sol
        = (matM * matX) *ᵥ charge := mulVec_mulVec_eq matM matX charge
      _ = (1 - avgMatrix Idx) *ᵥ charge := by rw [hRight]
      _ = charge - avgMatrix Idx *ᵥ charge := one_sub_avgMatrix_mulVec charge
      _ = charge := by rw [avgMatrix_mulVec_of_sum_zero hNeutral, sub_zero]
  have hBound : ∀ vec : Idx → ℝ,
      2 * (charge ⬝ᵥ vec) - vec ⬝ᵥ (matM *ᵥ vec) ≤ charge ⬝ᵥ sol := by
    intro vec
    have hQuad : 0 ≤ (vec - sol) ⬝ᵥ (matM *ᵥ (vec - sol)) := hPos (vec - sol)
    rw [quad_sub hSymm vec sol, hSol] at hQuad
    have hDot1 : vec ⬝ᵥ charge = charge ⬝ᵥ vec := dotProduct_comm_eq vec charge
    have hDot2 : sol ⬝ᵥ charge = charge ⬝ᵥ sol := dotProduct_comm_eq sol charge
    linarith
  have hAttain : 2 * (charge ⬝ᵥ sol) - sol ⬝ᵥ (matM *ᵥ sol) = charge ⬝ᵥ sol := by
    rw [hSol, dotProduct_comm_eq sol charge]
    ring
  have hSup : dualForm matM charge = charge ⬝ᵥ sol := by
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro val ⟨vec, rfl⟩
      exact hBound vec
    · apply le_csSup
      · refine ⟨charge ⬝ᵥ sol, ?_⟩
        rintro val ⟨vec, rfl⟩
        exact hBound vec
      · exact ⟨sol, hAttain⟩
  exact ⟨hSup, fun vec => by rw [hSup]; exact hBound vec⟩

private theorem dualForm_mulVec {Idx : Type*} [Fintype Idx] {matM : Matrix Idx Idx ℝ}
    (hSymm : matM.IsSymm) (hPos : ∀ vec : Idx → ℝ, 0 ≤ vec ⬝ᵥ (matM *ᵥ vec))
    (testVec : Idx → ℝ) :
    dualForm matM (matM *ᵥ testVec) = testVec ⬝ᵥ (matM *ᵥ testVec) := by
  have hBound : ∀ vec : Idx → ℝ,
      2 * ((matM *ᵥ testVec) ⬝ᵥ vec) - vec ⬝ᵥ (matM *ᵥ vec) ≤ testVec ⬝ᵥ (matM *ᵥ testVec) := by
    intro vec
    have hQuad : 0 ≤ (vec - testVec) ⬝ᵥ (matM *ᵥ (vec - testVec)) := hPos (vec - testVec)
    rw [quad_sub hSymm vec testVec] at hQuad
    have hDot : (matM *ᵥ testVec) ⬝ᵥ vec = vec ⬝ᵥ (matM *ᵥ testVec) :=
      dotProduct_comm_eq (matM *ᵥ testVec) vec
    linarith
  have hAttain : 2 * ((matM *ᵥ testVec) ⬝ᵥ testVec) - testVec ⬝ᵥ (matM *ᵥ testVec) =
      testVec ⬝ᵥ (matM *ᵥ testVec) := by
    rw [dotProduct_comm_eq (matM *ᵥ testVec) testVec]
    ring
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro val ⟨vec, rfl⟩
    exact hBound vec
  · apply le_csSup
    · refine ⟨testVec ⬝ᵥ (matM *ᵥ testVec), ?_⟩
      rintro val ⟨vec, rfl⟩
      exact hBound vec
    · exact ⟨testVec, hAttain⟩

private theorem laplacian_mulVec_apply {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (matK : Matrix Idx Idx ℝ) (scale : ℝ) (vec : Idx → ℝ) (idx : Idx) :
    ((scale ^ 2 • (1 - matK)) *ᵥ vec) idx = scale ^ 2 * (vec idx - (matK *ᵥ vec) idx) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul]
  calc ∑ jdx : Idx, scale ^ 2 * ((if idx = jdx then (1 : ℝ) else 0) - matK idx jdx) * vec jdx
      = scale ^ 2 * ∑ jdx : Idx, ((if idx = jdx then vec jdx else 0) - matK idx jdx * vec jdx) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun jdx _ => ?_
        by_cases hEq : idx = jdx <;> simp [hEq] <;> ring
    _ = scale ^ 2 * (vec idx - ∑ jdx : Idx, matK idx jdx * vec jdx) := by
        rw [Finset.sum_sub_distrib]
        simp

private theorem wardForm_mulVec_one {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (vecP vecQ : Idx → ℝ) (matF : Matrix Idx Idx ℝ) (hWard : matF *ᵥ vecP = vecQ) :
    wardForm vecP vecQ matF *ᵥ (fun _ => 1) = 0 := by
  ext idx
  simp only [survivorrows_ward_apply, Pi.zero_apply, mul_one]
  have hQ : vecQ idx = ∑ jdx : Idx, matF idx jdx * vecP jdx := by
    rw [← hWard]; rfl
  rw [hQ, sub_self]

private theorem wardForm_psd {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (vecP vecQ : Idx → ℝ) (matF : Matrix Idx Idx ℝ)
    (hPPos : ∀ idx, 0 < vecP idx) (hFSymm : matF.IsSymm)
    (hFPos : ∀ idx jdx, 0 ≤ matF idx jdx) (hWard : matF *ᵥ vecP = vecQ)
    (vec : Idx → ℝ) :
    0 ≤ vec ⬝ᵥ (wardForm vecP vecQ matF *ᵥ vec) := by
  have hSingle : vec ⬝ᵥ (wardForm vecP vecQ matF *ᵥ vec) =
      ∑ idx : Idx, ∑ jdx : Idx,
        matF idx jdx * vecP idx * vecP jdx * (vec idx ^ 2 - vec idx * vec jdx) := by
    simp only [dotProduct, survivorrows_ward_apply]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hQ : vecQ idx = ∑ jdx : Idx, matF idx jdx * vecP jdx := by
      rw [← hWard]; rfl
    rw [hQ]
    simp only [mul_sub, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun jdx _ => by ring
  have hSwap : vec ⬝ᵥ (wardForm vecP vecQ matF *ᵥ vec) =
      ∑ idx : Idx, ∑ jdx : Idx,
        matF idx jdx * vecP idx * vecP jdx * (vec jdx ^ 2 - vec jdx * vec idx) := by
    rw [hSingle, Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun jdx _ => ?_
    have hSymmEntry : matF jdx idx = matF idx jdx := isSymm_apply hFSymm idx jdx
    rw [hSymmEntry]
    ring
  have hTwice : 2 * (vec ⬝ᵥ (wardForm vecP vecQ matF *ᵥ vec)) =
      ∑ idx : Idx, ∑ jdx : Idx,
        matF idx jdx * vecP idx * vecP jdx * (vec idx - vec jdx) ^ 2 := by
    calc 2 * (vec ⬝ᵥ (wardForm vecP vecQ matF *ᵥ vec))
        = vec ⬝ᵥ (wardForm vecP vecQ matF *ᵥ vec) + vec ⬝ᵥ (wardForm vecP vecQ matF *ᵥ vec) := by
          ring
      _ = (∑ idx : Idx, ∑ jdx : Idx,
            matF idx jdx * vecP idx * vecP jdx * (vec idx ^ 2 - vec idx * vec jdx)) +
          (∑ idx : Idx, ∑ jdx : Idx,
            matF idx jdx * vecP idx * vecP jdx * (vec jdx ^ 2 - vec jdx * vec idx)) :=
          congrArg₂ (· + ·) hSingle hSwap
      _ = ∑ idx : Idx, ∑ jdx : Idx,
            matF idx jdx * vecP idx * vecP jdx * (vec idx - vec jdx) ^ 2 := by
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun jdx _ => by ring
  have hNonneg : 0 ≤ ∑ idx : Idx, ∑ jdx : Idx,
      matF idx jdx * vecP idx * vecP jdx * (vec idx - vec jdx) ^ 2 :=
    Finset.sum_nonneg fun idx _ => Finset.sum_nonneg fun jdx _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hFPos idx jdx) (hPPos idx).le) (hPPos jdx).le)
        (sq_nonneg _)
  linarith

private theorem sum_subtype_eq_univ {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (setA : Finset Idx) (val : Idx → ℝ) (hZero : ∀ idx, idx ∉ setA → val idx = 0) :
    ∑ sub : setA, val sub = ∑ idx : Idx, val idx := by
  rw [Finset.sum_coe_sort setA val]
  exact Finset.sum_subset (Finset.subset_univ setA) fun idx _ hNotIn => hZero idx hNotIn

/-- **Proposition 3.4(1)** at a plane wave `χ` with `F₀ χ = s χ`, from the comparison (3.4) of the
inverse forms on the neutral charges that sit on the active sites, and from `F p = q` and `|pᵢqᵢ - P²| ≤ ρ P²`. -/
theorem row_from_forms {V : Type*} [Fintype V] [DecidableEq V] (F₀ : Matrix V V ℝ) (hsymm : F₀.IsSymm)
    (hpos : ∀ x y, 0 ≤ F₀ x y) (hrow : ∀ x, ∑ y, F₀ x y = 1)
    (hker : ∀ f : V → ℝ, F₀ *ᵥ f = f → ∀ x y, f x = f y) (A : Finset V) (hA : A.Nonempty)
    (P τ ε ρ s : ℝ) (hP : 0 < P) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (χ : V → ℂ) (hχ : ∀ x, ‖χ x‖ = 1)
    (hχ₀ : F₀.map Complex.ofReal *ᵥ χ = (s : ℂ) • χ)
    (p q : A → ℝ) (F : Matrix A A ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hF : F.IsSymm) (hFpos : ∀ i j, 0 ≤ F i j) (hward : F *ᵥ p = q)
    (hpq : ∀ i, |p i * q i - P ^ 2| ≤ ρ * P ^ 2)
    (hkerA : ∀ f : A → ℝ, wardForm p q F *ᵥ f = 0 → ∀ x y, f x = f y)
    (hform : ∀ y : V → ℝ, (∀ x, x ∉ A → y x = 0) → ∑ x, y x = 0 →
      (1 - ε) * (τ * dualForm (P ^ 2 • (1 - F₀)) y + (1 - τ) * (P ^ 2)⁻¹ * ∑ x, y x ^ 2) ≤
          dualForm (wardForm p q F) (fun i : A => y i) ∧
        dualForm (wardForm p q F) (fun i : A => y i) ≤
          (1 + ε) * (τ * dualForm (P ^ 2 • (1 - F₀)) y + (1 - τ) * (P ^ 2)⁻¹ * ∑ x, y x ^ 2)) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : A,
        ‖∑ j : A, ((F i j * p j / q i : ℝ) : ℂ) * (χ j / χ i) - ((1 - mTau τ s : ℝ) : ℂ)‖ ^ 2 ≤
      64 * (ε ^ 2 + ((Aᶜ.card : ℝ) / Fintype.card V)) + 8 * ρ ^ 2 := by
  haveI : Nonempty V := let ⟨baseSite, _⟩ := hA; ⟨baseSite⟩
  haveI : Nonempty A := let ⟨baseSite, hBaseSite⟩ := hA; ⟨⟨baseSite, hBaseSite⟩⟩
  let matD0 : Matrix V V ℝ := P ^ 2 • (1 - F₀)
  have hD0Symm : matD0.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, hsymm]
  have hD0Pos : ∀ vec : V → ℝ, 0 ≤ vec ⬝ᵥ (matD0 *ᵥ vec) := by
    intro vec
    rw [survivorrows_form_eq]
    exact mul_nonneg (sq_nonneg P) (survivorrows_form_bounds hsymm hpos hrow vec).1
  have hD0One : matD0 *ᵥ (fun _ => 1) = 0 := by
    ext idx
    rw [laplacian_mulVec_apply F₀ P (fun _ => 1) idx, Pi.zero_apply]
    have hF0One : (F₀ *ᵥ (fun _ => 1)) idx = 1 := by
      simpa [Matrix.mulVec, dotProduct] using hrow idx
    rw [hF0One, sub_self, mul_zero]
  have hD0Ker : ∀ vec : V → ℝ, matD0 *ᵥ vec = 0 → ∀ idx jdx, vec idx = vec jdx := by
    intro vec hZero
    apply hker vec
    ext idx
    have hAt := congr_fun hZero idx
    rw [laplacian_mulVec_apply F₀ P vec idx, Pi.zero_apply] at hAt
    have hDiff : vec idx - (F₀ *ᵥ vec) idx = 0 :=
      (mul_eq_zero.mp hAt).resolve_left (pow_ne_zero 2 hP.ne')
    linarith
  obtain ⟨matX0, hX0Symm, hX0Left, hX0Right⟩ :=
    exists_neutral_inv matD0 hD0Symm hD0Pos hD0One hD0Ker
  obtain ⟨matQ, hQSum, hQSymm, hQPos, hQRow, hQInv⟩ :=
    lemma_3_2_2 F₀ matX0 P τ hP hτ hsymm hpos hrow hX0Left
  let matD : Matrix V V ℝ := P ^ 2 • (1 - matQ)
  let matXr : Matrix V V ℝ := τ • matX0 + ((1 - τ) * (P ^ 2)⁻¹) • (1 - avgMatrix V)
  have hDSymm : matD.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, hQSymm]
  have hDPos : ∀ vec : V → ℝ, 0 ≤ vec ⬝ᵥ (matD *ᵥ vec) := by
    intro vec
    rw [survivorrows_form_eq]
    exact mul_nonneg (sq_nonneg P) (survivorrows_form_bounds hQSymm hQPos hQRow vec).1
  have hDOne : matD *ᵥ (fun _ => 1) = 0 := by
    ext idx
    rw [laplacian_mulVec_apply matQ P (fun _ => 1) idx, Pi.zero_apply]
    have hQOne : (matQ *ᵥ (fun _ => 1)) idx = 1 := by
      simpa [Matrix.mulVec, dotProduct] using hQRow idx
    rw [hQOne, sub_self, mul_zero]
  have hXrSymm : matXr.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_sub, Matrix.transpose_one, hX0Symm, avgMatrix_isSymm]
  have hXrD : matXr * matD = 1 - avgMatrix V := hQInv
  have hDXr : matD * matXr = 1 - avgMatrix V := by
    calc matD * matXr
        = matDᵀ * matXrᵀ := by rw [hDSymm, hXrSymm]
      _ = (matXr * matD)ᵀ := (Matrix.transpose_mul matXr matD).symm
      _ = (1 - avgMatrix V)ᵀ := by rw [hXrD]
      _ = 1 - avgMatrix V := by
          rw [Matrix.transpose_sub, Matrix.transpose_one, avgMatrix_isSymm]
  have hKerQ : ∀ vec : V → ℝ, matQ *ᵥ vec = vec → ∀ idx jdx, vec idx = vec jdx := by
    intro vec hFixed idx jdx
    have hDZero : matD *ᵥ vec = 0 := by
      ext kdx
      rw [laplacian_mulVec_apply matQ P vec kdx, hFixed, sub_self, mul_zero, Pi.zero_apply]
    have hSubAvg : vec - avgMatrix V *ᵥ vec = 0 := by
      calc vec - avgMatrix V *ᵥ vec
          = (1 - avgMatrix V) *ᵥ vec := (one_sub_avgMatrix_mulVec vec).symm
        _ = (matXr * matD) *ᵥ vec := by rw [hXrD]
        _ = matXr *ᵥ (matD *ᵥ vec) := (mulVec_mulVec_eq matXr matD vec).symm
        _ = matXr *ᵥ 0 := by rw [hDZero]
        _ = 0 := by ext kdx; simp [Matrix.mulVec, dotProduct]
    have hEqAvg : vec = avgMatrix V *ᵥ vec := sub_eq_zero.mp hSubAvg
    rw [hEqAvg, avgMatrix_mulVec_apply, avgMatrix_mulVec_apply]
  have ⟨hDChi, hmTau, _⟩ := lemma_3_2_3 F₀ matQ P τ s χ hτ hs hQSum hχ₀
  have hQChi : matQ.map Complex.ofReal *ᵥ χ = ((1 - mTau τ s : ℝ) : ℂ) • χ := by
    ext idx
    have hAt := congr_fun hDChi idx
    have hLhs : ((P ^ 2 • (1 - matQ)).map Complex.ofReal *ᵥ χ) idx =
        ((P ^ 2 : ℝ) : ℂ) * (χ idx - (matQ.map Complex.ofReal *ᵥ χ) idx) := by
      have hSum1 : ∑ jdx : V, ((if idx = jdx then (1 : ℝ) else 0 : ℝ) : ℂ) * χ jdx = χ idx := by
        have hSingle : ∀ jdx : V,
            ((if idx = jdx then (1 : ℝ) else 0 : ℝ) : ℂ) * χ jdx =
              if jdx = idx then χ idx else 0 := by
          intro jdx
          by_cases hEq : idx = jdx
          · subst hEq; simp
          · simp [hEq, Ne.symm hEq]
        simp [hSingle]
      calc ((P ^ 2 • (1 - matQ)).map Complex.ofReal *ᵥ χ) idx
          = ∑ jdx : V, ((P ^ 2 : ℝ) : ℂ) *
              (((if idx = jdx then (1 : ℝ) else 0 : ℝ) : ℂ) * χ jdx -
                (matQ idx jdx : ℂ) * χ jdx) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply,
              Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun jdx _ => ?_
            rw [Complex.ofReal_mul, Complex.ofReal_sub]
            ring
        _ = ((P ^ 2 : ℝ) : ℂ) *
              (∑ jdx : V, ((if idx = jdx then (1 : ℝ) else 0 : ℝ) : ℂ) * χ jdx -
                ∑ jdx : V, (matQ idx jdx : ℂ) * χ jdx) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        _ = ((P ^ 2 : ℝ) : ℂ) * (χ idx - (matQ.map Complex.ofReal *ᵥ χ) idx) := by
            rw [hSum1]
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    have hP2Ne : ((P ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hP.ne')
    have hEq1 : ((P ^ 2 : ℝ) : ℂ) * (χ idx - (matQ.map Complex.ofReal *ᵥ χ) idx) =
        ((P ^ 2 : ℝ) : ℂ) * (((mTau τ s : ℝ) : ℂ) * χ idx) := by
      rw [← hLhs, hAt]
      simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    have hEq2 : χ idx - (matQ.map Complex.ofReal *ᵥ χ) idx = ((mTau τ s : ℝ) : ℂ) * χ idx :=
      mul_left_cancel₀ hP2Ne hEq1
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination -hEq2
  let matW : Matrix A A ℝ := wardForm p q F
  have hWSymm : matW.IsSymm := survivorrows_ward_symm p q hF
  have hWPos : ∀ vecA : A → ℝ, 0 ≤ vecA ⬝ᵥ (matW *ᵥ vecA) := wardForm_psd p q F hp hF hFpos hward
  have hWOne : matW *ᵥ (fun _ => 1) = 0 := wardForm_mulVec_one p q F hward
  obtain ⟨matXW, _, _, hXWRight⟩ := exists_neutral_inv matW hWSymm hWPos hWOne hkerA
  have hXrQuad : ∀ charge : V → ℝ, ∑ idx : V, charge idx = 0 →
      charge ⬝ᵥ (matXr *ᵥ charge) =
        τ * dualForm matD0 charge + (1 - τ) * (P ^ 2)⁻¹ * ∑ idx : V, charge idx ^ 2 := by
    intro charge hNeutral
    have hOneSubJ : (1 - avgMatrix V) *ᵥ charge = charge := by
      rw [one_sub_avgMatrix_mulVec, avgMatrix_mulVec_of_sum_zero hNeutral, sub_zero]
    have hXrVec : matXr *ᵥ charge = τ • (matX0 *ᵥ charge) + ((1 - τ) * (P ^ 2)⁻¹) • charge := by
      ext idx
      have hAt := congr_fun hOneSubJ idx
      simp only [Matrix.mulVec, dotProduct, matXr, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, add_mul, Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply]
      have hPart1 : ∑ jdx : V, τ * matX0 idx jdx * charge jdx = τ * (matX0 *ᵥ charge) idx := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun jdx _ => by ring
      have hPart2 : ∑ jdx : V, (1 - τ) * (P ^ 2)⁻¹ * (1 - avgMatrix V) idx jdx * charge jdx =
          (1 - τ) * (P ^ 2)⁻¹ * charge idx := by
        rw [← hAt]
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun jdx _ => by ring
      rw [hPart1, hPart2]
      simp only [Matrix.mulVec, dotProduct]
    rw [hXrVec]
    have hDotExpand : charge ⬝ᵥ (τ • (matX0 *ᵥ charge) + ((1 - τ) * (P ^ 2)⁻¹) • charge) =
        τ * (charge ⬝ᵥ (matX0 *ᵥ charge)) + (1 - τ) * (P ^ 2)⁻¹ * (charge ⬝ᵥ charge) := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun idx _ => by ring
    rw [hDotExpand, (dualForm_eq_of_neutral_inv hD0Symm hD0Pos hX0Right hNeutral).1]
    have hDotSq : charge ⬝ᵥ charge = ∑ idx : V, charge idx ^ 2 := by
      simp only [dotProduct]
      exact Finset.sum_congr rfl fun idx _ => (sq (charge idx)).symm
    rw [hDotSq]
  have hLow : ∀ func : V → ℝ, (∀ idx, idx ∉ A → (matQ *ᵥ func) idx = func idx) →
      (1 + ε)⁻¹ * (func ⬝ᵥ (matD *ᵥ func)) ≤
        (fun sub : A => func sub) ⬝ᵥ (matW *ᵥ fun sub : A => func sub) := by
    intro func hHarm
    let funcA : A → ℝ := fun sub => func sub
    let charge : V → ℝ := matD *ᵥ func
    let chargeA : A → ℝ := fun sub => charge sub
    have hSupp : ∀ idx : V, idx ∉ A → charge idx = 0 := by
      intro idx hNotIn
      change ((P ^ 2 • (1 - matQ)) *ᵥ func) idx = 0
      rw [laplacian_mulVec_apply matQ P func idx, hHarm idx hNotIn, sub_self, mul_zero]
    have hNeutral : ∑ idx : V, charge idx = 0 := sum_mulVec_eq_zero hDSymm hDOne func
    have hNeutralA : ∑ sub : A, chargeA sub = 0 := by
      rw [sum_subtype_eq_univ A charge hSupp, hNeutral]
    have hChargeXr : charge ⬝ᵥ (matXr *ᵥ charge) = func ⬝ᵥ (matD *ᵥ func) := by
      have hXrCharge : matXr *ᵥ charge = func - avgMatrix V *ᵥ func := by
        calc matXr *ᵥ charge
            = (matXr * matD) *ᵥ func := mulVec_mulVec_eq matXr matD func
          _ = (1 - avgMatrix V) *ᵥ func := by rw [hXrD]
          _ = func - avgMatrix V *ᵥ func := one_sub_avgMatrix_mulVec func
      rw [hXrCharge]
      have hSubDot : charge ⬝ᵥ (func - avgMatrix V *ᵥ func) =
          charge ⬝ᵥ func - charge ⬝ᵥ (avgMatrix V *ᵥ func) := by
        simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [hSubDot, dotProduct_avgMatrix_of_sum_zero hNeutral func, sub_zero,
        dotProduct_comm_eq charge func]
    have hDualUpp : dualForm matW chargeA ≤ (1 + ε) * (func ⬝ᵥ (matD *ᵥ func)) := by
      have hFormUpp := (hform charge hSupp hNeutral).2
      rw [← hXrQuad charge hNeutral, hChargeXr] at hFormUpp
      exact hFormUpp
    have hDualLow :
        2 * (chargeA ⬝ᵥ ((1 + ε) • funcA)) -
          ((1 + ε) • funcA) ⬝ᵥ (matW *ᵥ ((1 + ε) • funcA)) ≤ dualForm matW chargeA :=
      (dualForm_eq_of_neutral_inv hWSymm hWPos hXWRight hNeutralA).2 ((1 + ε) • funcA)
    have hDotEq : chargeA ⬝ᵥ ((1 + ε) • funcA) = (1 + ε) * (func ⬝ᵥ (matD *ᵥ func)) := by
      have hProdSupp : ∀ idx : V, idx ∉ A → charge idx * func idx = 0 := fun idx hNotIn => by
        rw [hSupp idx hNotIn, zero_mul]
      have hDotA : chargeA ⬝ᵥ funcA = func ⬝ᵥ (matD *ᵥ func) := by
        calc chargeA ⬝ᵥ funcA
            = ∑ sub : A, charge sub * func sub := rfl
          _ = ∑ idx : V, charge idx * func idx :=
              sum_subtype_eq_univ A (fun idx => charge idx * func idx) hProdSupp
          _ = charge ⬝ᵥ func := rfl
          _ = func ⬝ᵥ (matD *ᵥ func) := dotProduct_comm_eq charge func
      calc chargeA ⬝ᵥ ((1 + ε) • funcA)
          = (1 + ε) * (chargeA ⬝ᵥ funcA) := by
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun sub _ => by ring
        _ = (1 + ε) * (func ⬝ᵥ (matD *ᵥ func)) := by rw [hDotA]
    have hQuadEq : ((1 + ε) • funcA) ⬝ᵥ (matW *ᵥ ((1 + ε) • funcA)) =
        (1 + ε) ^ 2 * (funcA ⬝ᵥ (matW *ᵥ funcA)) := by
      have hSmulW : matW *ᵥ ((1 + ε) • funcA) = (1 + ε) • (matW *ᵥ funcA) := by
        ext sub
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun sub2 _ => by ring
      rw [hSmulW]
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun sub _ => by ring
    have hEpsPos : (0 : ℝ) < 1 + ε := by linarith [hε.1]
    have hIneq : (1 + ε) * (func ⬝ᵥ (matD *ᵥ func)) ≤
        (1 + ε) ^ 2 * (funcA ⬝ᵥ (matW *ᵥ funcA)) := by
      linarith
    have hMul : (1 + ε) ^ 2 * ((1 + ε)⁻¹ * (func ⬝ᵥ (matD *ᵥ func))) ≤
        (1 + ε) ^ 2 * (funcA ⬝ᵥ (matW *ᵥ funcA)) := by
      have hSimp : (1 + ε) ^ 2 * ((1 + ε)⁻¹ * (func ⬝ᵥ (matD *ᵥ func))) =
          (1 + ε) * (func ⬝ᵥ (matD *ᵥ func)) := by
        calc (1 + ε) ^ 2 * ((1 + ε)⁻¹ * (func ⬝ᵥ (matD *ᵥ func)))
            = (1 + ε) * ((1 + ε) * (1 + ε)⁻¹) * (func ⬝ᵥ (matD *ᵥ func)) := by ring
          _ = (1 + ε) * 1 * (func ⬝ᵥ (matD *ᵥ func)) := by rw [mul_inv_cancel₀ hEpsPos.ne']
          _ = (1 + ε) * (func ⬝ᵥ (matD *ᵥ func)) := by ring
      linarith
    exact le_of_mul_le_mul_left hMul (sq_pos_of_pos hEpsPos)
  have hUpp : ∀ func : V → ℝ, (∀ idx, idx ∉ A → (matQ *ᵥ func) idx = func idx) →
      (fun sub : A => func sub) ⬝ᵥ (matW *ᵥ fun sub : A => func sub) ≤
        (1 - ε)⁻¹ * (func ⬝ᵥ (matD *ᵥ func)) := by
    intro func _
    let funcA : A → ℝ := fun sub => func sub
    let chargeA : A → ℝ := matW *ᵥ funcA
    let charge : V → ℝ := fun idx => if hMem : idx ∈ A then chargeA ⟨idx, hMem⟩ else 0
    have hSupp : ∀ idx : V, idx ∉ A → charge idx = 0 := fun idx hNotIn => dif_neg hNotIn
    have hRestr : (fun sub : A => charge sub) = chargeA := by
      ext sub
      exact dif_pos sub.2
    have hNeutralA : ∑ sub : A, chargeA sub = 0 := sum_mulVec_eq_zero hWSymm hWOne funcA
    have hNeutral : ∑ idx : V, charge idx = 0 := by
      rw [← sum_subtype_eq_univ A charge hSupp]
      simpa [hRestr] using hNeutralA
    have hDualW : dualForm matW (fun sub : A => charge sub) = funcA ⬝ᵥ (matW *ᵥ funcA) := by
      rw [hRestr]
      exact dualForm_mulVec hWSymm hWPos funcA
    have hLowForm : (1 - ε) * (charge ⬝ᵥ (matXr *ᵥ charge)) ≤ funcA ⬝ᵥ (matW *ᵥ funcA) := by
      have hFormLow := (hform charge hSupp hNeutral).1
      rw [← hXrQuad charge hNeutral, hDualW] at hFormLow
      exact hFormLow
    have hChargeDot : func ⬝ᵥ charge = funcA ⬝ᵥ (matW *ᵥ funcA) := by
      have hProdSupp : ∀ idx : V, idx ∉ A → func idx * charge idx = 0 := fun idx hNotIn => by
        rw [hSupp idx hNotIn, mul_zero]
      calc func ⬝ᵥ charge
          = ∑ idx : V, func idx * charge idx := rfl
        _ = ∑ sub : A, func sub * charge sub :=
            (sum_subtype_eq_univ A (fun idx => func idx * charge idx) hProdSupp).symm
        _ = ∑ sub : A, funcA sub * chargeA sub :=
            Finset.sum_congr rfl fun sub _ =>
              congrArg (fun val => func sub * val) (congr_fun hRestr sub)
        _ = funcA ⬝ᵥ (matW *ᵥ funcA) := rfl
    have hDU : matD *ᵥ (matXr *ᵥ charge) = charge := by
      calc matD *ᵥ (matXr *ᵥ charge)
          = (matD * matXr) *ᵥ charge := mulVec_mulVec_eq matD matXr charge
        _ = (1 - avgMatrix V) *ᵥ charge := by rw [hDXr]
        _ = charge - avgMatrix V *ᵥ charge := one_sub_avgMatrix_mulVec charge
        _ = charge := by rw [avgMatrix_mulVec_of_sum_zero hNeutral, sub_zero]
    have hNonneg : 0 ≤ ((1 - ε) • (matXr *ᵥ charge) - func) ⬝ᵥ
        (matD *ᵥ ((1 - ε) • (matXr *ᵥ charge) - func)) :=
      hDPos ((1 - ε) • (matXr *ᵥ charge) - func)
    rw [quad_smul_sub hDSymm (1 - ε) (matXr *ᵥ charge) func, hDU,
      dotProduct_comm_eq (matXr *ᵥ charge) charge, hChargeDot] at hNonneg
    have hOneSubPos : (0 : ℝ) < 1 - ε := by linarith [hε.2]
    have hScaled : (1 - ε) ^ 2 * (charge ⬝ᵥ (matXr *ᵥ charge)) ≤
        (1 - ε) * (funcA ⬝ᵥ (matW *ᵥ funcA)) := by
      calc (1 - ε) ^ 2 * (charge ⬝ᵥ (matXr *ᵥ charge))
          = (1 - ε) * ((1 - ε) * (charge ⬝ᵥ (matXr *ᵥ charge))) := by ring
        _ ≤ (1 - ε) * (funcA ⬝ᵥ (matW *ᵥ funcA)) :=
            mul_le_mul_of_nonneg_left hLowForm hOneSubPos.le
    have hStep : (1 - ε) * (funcA ⬝ᵥ (matW *ᵥ funcA)) ≤ func ⬝ᵥ (matD *ᵥ func) := by
      linarith
    have hMul : (1 - ε) * (funcA ⬝ᵥ (matW *ᵥ funcA)) ≤
        (1 - ε) * ((1 - ε)⁻¹ * (func ⬝ᵥ (matD *ᵥ func))) := by
      have hSimp : (1 - ε) * ((1 - ε)⁻¹ * (func ⬝ᵥ (matD *ᵥ func))) =
          func ⬝ᵥ (matD *ᵥ func) := by
        calc (1 - ε) * ((1 - ε)⁻¹ * (func ⬝ᵥ (matD *ᵥ func)))
            = ((1 - ε) * (1 - ε)⁻¹) * (func ⬝ᵥ (matD *ᵥ func)) := by ring
          _ = 1 * (func ⬝ᵥ (matD *ᵥ func)) := by rw [mul_inv_cancel₀ hOneSubPos.ne']
          _ = func ⬝ᵥ (matD *ᵥ func) := one_mul _
      linarith
    exact le_of_mul_le_mul_left hMul hOneSubPos
  exact prop_3_4_1 matQ hQSymm hQPos hQRow hKerQ A hA P (mTau τ s) ε ρ hP hmTau hε
    χ hχ hQChi p q F hp hq hF hFpos hward hpq hLow hUpp

end AndersonDiffusion.Walk
