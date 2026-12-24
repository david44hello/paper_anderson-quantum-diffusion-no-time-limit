-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Bridge.DampedForms
public import AndersonDiffusion.Walk.DampedWalk
public import AndersonAC.S9Fin.Columns
public import AndersonAC.AgentS78.StageStep
public import AndersonAC.S78.PhysicalCertificate

/-!
# The last matrix of the construction is the damped matrix

For the final state `z` of a completed run the matrix `dampedMatrix H A r η` is `η g` with the
damped resolvent `g` of that state. So the energy of the state is the form of the Ward Laplacian
(2.2), and the facts on the state give the structure `DampedPoint`, which Section 3 uses.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Bridge

open Matrix
open OAI.Anderson (Torus TorusConfiguration sideLength periodicHamiltonian)
open AndersonAC.S78 (Endpoint IsDampedEndpoint endpointEnergy neutral constantKernel inverseEnergy normalizedInverse)
open AndersonAC.AgentS78 (Xof)

variable {d m : ℕ}

theorem shifted_matrix (g E : ℝ) (V : TorusConfiguration d m) :
    Fixed.torusMatrix (Walk.shiftedPotential g E V) = periodicHamiltonian g V - (E : ℂ) • 1 := by
  ext x y
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  unfold Fixed.torusMatrix periodicHamiltonian Walk.shiftedPotential OAI.Anderson.torusBasisVector
  by_cases h : x = y
  · simp only [h, ite_true, smul_eq_mul, mul_one]
    push_cast
    ring
  · simp only [h, ite_false, smul_eq_mul, mul_zero, sub_zero]

/-- `X (1 - r X)⁻¹ = s g` for an invertible `S`, `X = s S⁻¹` and `(S - s r) g = 1`. -/
theorem damped_inverse {n : Type} [Fintype n] [DecidableEq n] (S G : Matrix n n ℂ) (r : n → ℂ) (s : ℂ) (hS : IsUnit S)
    (hG : (S - s • diagonal r) * G = 1) :
    (s • S⁻¹) * (1 - diagonal r * (s • S⁻¹))⁻¹ = s • G := by
  have hdet := (Matrix.isUnit_iff_isUnit_det S).1 hS
  have h1 : 1 - diagonal r * (s • S⁻¹) = (S - s • diagonal r) * S⁻¹ := by
    rw [sub_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : (1 - diagonal r * (s • S⁻¹))⁻¹ = S * G := by
    apply Matrix.inv_eq_right_inv
    rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, hG]
  rw [h2, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- If `B` and its block on the complement of `A` are invertible, the inverse of the Schur complement is the
compression of the inverse. The proof is adapted from Yao Xu's library anderson-ac-lean4 (Apache License 2.0),
see `NOTICE`. -/
theorem schur_inverse {n : Type} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (A : Finset n)
    (hB : IsUnit B) (hT : IsUnit (AndersonAC.S9.compress Aᶜ B)) :
    IsUnit (AndersonAC.SolS78.activeSchur B A) ∧
      (AndersonAC.SolS78.activeSchur B A)⁻¹ = AndersonAC.S9.compress A B⁻¹ := by
  classical
  let T := {i : n // i ∉ A}
  let U := AndersonAC.S9.compress A B
  let V := B.submatrix (fun i : A => i.val) (fun i : T => i.val)
  let W := B.submatrix (fun i : T => i.val) (fun i : A => i.val)
  let D := B.submatrix (fun i : T => i.val) (fun i : T => i.val)
  let S := AndersonAC.SolS78.activeSchur B A
  let e : A ⊕ T ≃ n := Equiv.Set.sumCompl (A : Set n)
  let a : T ≃ ↥(Aᶜ : Finset n) := Equiv.subtypeEquivRight (fun i => Finset.mem_compl.symm)
  have hd : IsUnit D := (Matrix.isUnit_submatrix_equiv a a).mpr hT
  have hblock : B.submatrix e e = Matrix.fromBlocks U V W D := by
    ext (i|i) (j|j) <;> rfl
  have hm := (Matrix.isUnit_submatrix_equiv e e).mpr hB
  rw [hblock] at hm
  let _ := hd.invertible
  have hS : IsUnit (U - V * ⅟D * W) := Matrix.isUnit_fromBlocks_iff_of_invertible₂₂.mp hm
  have hid : U - V * ⅟D * W = S := by rw [Matrix.invOf_eq_nonsing_inv]; rfl
  let _ := hm.invertible
  let _ := hS.invertible
  refine ⟨by change IsUnit S; rw [← hid]; exact hS,?_⟩
  have he : (B⁻¹).submatrix e e = (Matrix.fromBlocks U V W D)⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv B e e, hblock]
  ext i j
  have htop := congrArg (fun K : Matrix (A ⊕ T) (A ⊕ T) ℂ => K (Sum.inl i) (Sum.inl j))
    (Matrix.invOf_fromBlocks₂₂_eq U V W D)
  simp only [Matrix.invOf_eq_nonsing_inv,Matrix.fromBlocks_apply₁₁] at htop
  exact htop.symm.trans (congrArg (fun K => K (Sum.inl i) (Sum.inl j)) he.symm)

/-- What the final state `z` of a completed run says about the operator `B = H - E`. -/
structure ActiveState (v : Torus d m → ℝ) (z : Endpoint (Torus d m)) (r : Torus d m → ℂ) (s : ℝ) : Prop where
  unit : IsUnit (Fixed.torusMatrix v)
  terminal : IsUnit (AndersonAC.S9.compress z.activeᶜ (Fixed.torusMatrix v))
  schur : z.M.submatrix (fun i : z.active => i.val) (fun i : z.active => i.val) =
    AndersonAC.SolS78.activeSchur (Fixed.torusMatrix v) z.active
  damped : IsDampedEndpoint z r s
  pos : 0 < s
  im_pos : ∀ i ∈ z.active, 0 < (r i).im

variable {v : Torus d m → ℝ} {z : Endpoint (Torus d m)} {r : Torus d m → ℂ} {s : ℝ}

theorem ActiveState.matrix_eq (h : ActiveState v z r s) (i j : z.active) :
    Walk.dampedMatrix (Fixed.torusMatrix v) z.active r s i j = (s : ℂ) * z.g i j := by
  obtain ⟨hS, hSi⟩ := schur_inverse (Fixed.torusMatrix v) z.active h.unit h.terminal
  have hX : ((s : ℂ) • (Fixed.torusMatrix v)⁻¹).submatrix Subtype.val Subtype.val =
      (s : ℂ) • (AndersonAC.SolS78.activeSchur (Fixed.torusMatrix v) z.active)⁻¹ := by
    rw [hSi]
    rfl
  have hG := h.damped.2.2.1
  rw [h.schur] at hG
  have key : Walk.dampedMatrix (Fixed.torusMatrix v) z.active r s =
      (s : ℂ) • z.g.submatrix (fun i : z.active => i.val) (fun i : z.active => i.val) := by
    unfold Walk.dampedMatrix
    simp only [hX]
    exact damped_inverse _ _ _ _ hS hG
  rw [key]
  rfl

theorem ActiveState.symm (h : ActiveState v z r s) (i j : z.active) : z.g i j = z.g j i := by
  set B := z.M.submatrix (fun i : z.active => i.val) (fun i : z.active => i.val) -
    (s : ℂ) • Matrix.diagonal (fun i : z.active => r i.val) with hB
  set G := z.g.submatrix (fun i : z.active => i.val) (fun i : z.active => i.val) with hG
  have h1 : B * G = 1 := h.damped.2.2.1
  have hBt : Bᵀ = B := by
    rw [hB, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.diagonal_transpose]
    congr 1
    ext a b
    exact (h.damped.1 b a).1
  have h3 : Gᵀ * B = 1 := by
    have := congrArg Matrix.transpose h1
    rwa [Matrix.transpose_mul, Matrix.transpose_one, hBt] at this
  have h4 : Gᵀ = G := by
    calc Gᵀ = Gᵀ * (B * G) := by rw [h1, Matrix.mul_one]
      _ = G := by rw [← Matrix.mul_assoc, h3, Matrix.one_mul]
  exact (congrFun (congrFun h4 j) i)

theorem ActiveState.ward (h : ActiveState v z r s) (i : z.active) :
    (z.g i i).im = ∑ j : z.active, (r j).im * (s * ‖z.g j i‖ ^ 2) := by
  have hH : (z.M.submatrix (fun i : z.active => i.val) (fun i : z.active => i.val)).IsHermitian := by
    apply Matrix.IsHermitian.submatrix
    ext i j
    obtain ⟨he, hi⟩ := h.damped.1 j i
    simp [Matrix.conjTranspose_apply, ← he, Complex.conj_eq_iff_im, hi]
  have hinv := Matrix.inv_eq_right_inv h.damped.2.2.1
  have hw := AndersonAC.SolS9.weighted_ward_diag _ hH s h.pos (fun i : z.active => r i) (fun i => h.im_pos i i.2) i
  rw [hinv] at hw
  refine Eq.trans hw ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.submatrix_apply]; ring

/-- The energy of the state is the form of the Ward Laplacian of the damped matrix. -/
theorem ActiveState.energy (h : ActiveState v z r s) (f : Torus d m → ℝ) :
    endpointEnergy z r s f = 1 / 2 * ∑ i : z.active, ∑ j : z.active,
      (r i).im * (r j).im * (s * ‖z.g i j‖ ^ 2) * (f i - f j) ^ 2 := by
  unfold endpointEnergy AndersonAC.S78.wardEnergy normalizedInverse
  rw [← Finset.sum_coe_sort z.active]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort z.active]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt h.pos.le]

theorem ActiveState.dual (h : ActiveState v z r s) (y : Torus d m → ℝ) :
    Walk.dualForm (wardForm (fun i : z.active => (r i).im)
        (fun i : z.active => (Walk.dampedMatrix (Fixed.torusMatrix v) z.active r s i i / s).im)
        (fun i j => ‖Walk.dampedMatrix (Fixed.torusMatrix v) z.active r s i j‖ ^ 2 / s))
      (fun i : z.active => y i) = Xof z r s y := by
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
  have hF : ∀ i j : z.active, ‖Walk.dampedMatrix (Fixed.torusMatrix v) z.active r s i j‖ ^ 2 / s =
      s * ‖z.g i j‖ ^ 2 := by
    intro i j
    rw [h.matrix_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
    have := h.pos.ne'
    field_simp
  refine dualForm_active z.active _ _ (fun f => ?_) y
  refine Eq.trans ?_ (wardForm_quad (fun i : z.active => (r i).im)
    (fun i : z.active => (Walk.dampedMatrix (Fixed.torusMatrix v) z.active r s i i / s).im)
    (fun i j => ‖Walk.dampedMatrix (Fixed.torusMatrix v) z.active r s i j‖ ^ 2 / s) ?_ ?_ (fun i : z.active => f i)).symm
  · rw [h.energy]
    simp only [hF]
  · intro i j
    simp only [hF]
    rw [h.symm i j]
  · intro i
    simp only [hF]
    rw [h.matrix_eq, mul_div_cancel_left₀ _ hs]
    exact h.ward i

/-- Bounds for the damping and the diagonal, together with the comparison of the inverse forms, give
`DampedPoint`. -/
theorem ActiveState.point (h : ActiveState v z r s) {p P ε E t₀ : ℝ} {r₀ : ℂ}
    (hr : ∀ i ∈ z.active, p ≤ (r i).im ∧ ‖r i‖ ≤ P ∧ ‖r i - r₀‖ ≤ ε)
    (hg : ∀ i ∈ z.active, ‖z.g i i - r₀‖ ≤ ε) (hker : constantKernel z.active (endpointEnergy z r s))
    (hform : ∀ y, neutral z.active y →
      let X := s / t₀ * Walk.dualForm (r₀.im ^ 2 • (1 - Walk.freeKernel E t₀ r₀)) y +
        (1 - s / t₀) * (r₀.im ^ 2)⁻¹ * ∑ x, y x ^ 2
      (1 - ε) * X ≤ Xof z r s y ∧ Xof z r s y ≤ (1 + ε) * X) :
    Walk.DampedPoint p P ε s E t₀ r₀ v z.active r where
  unit := h.unit
  damping := hr
  diagonal i := by
    have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
    rw [h.matrix_eq, mul_div_cancel_left₀ _ hs]
    exact hg i i.2
  kernel f hf := by
    classical
    let f' : Torus d m → ℝ := fun i => if hi : i ∈ z.active then f ⟨i, hi⟩ else 0
    have he : ∀ i : z.active, f' i = f i := fun i => by simp [f', i.2]
    have h0 : endpointEnergy z r s f' = 0 := by
      rw [h.energy]
      simp_rw [he]
      have hsum : ∑ i : z.active, ∑ j : z.active, (r i).im * (r j).im *
          ‖Walk.dampedMatrix (Fixed.torusMatrix v) z.active r s i j‖ ^ 2 * (f i - f j) ^ 2 =
          s * ∑ i : z.active, ∑ j : z.active, (r i).im * (r j).im * (s * ‖z.g i j‖ ^ 2) * (f i - f j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h.matrix_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
        ring
      rw [hsum] at hf
      rw [(mul_eq_zero.1 hf).resolve_left h.pos.ne', mul_zero]
    obtain ⟨c, hc⟩ := (hker f').1 h0
    intro i j
    rw [← he i, ← he j, hc i i.2, hc j j.2]
  form y hy hsum := by
    have hn : neutral z.active y := ⟨fun i hi => hy i hi, by
      rw [← hsum]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hy i hi⟩
    have hd := h.dual y
    intro W X
    have hW : Walk.dualForm W (fun i : z.active => y i) = Xof z r s y := hd
    rw [hW]
    exact hform y hn

end AndersonDiffusion.Bridge
