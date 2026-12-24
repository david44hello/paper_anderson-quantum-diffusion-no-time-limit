-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVWeight_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
/- Adapted from Yao Xu, S78/PhysicalCertificate, S9Schur/Schur, S78Comm/Commutator and S78Var/FrobeniusBounds. Apache-2.0, 27247591f6ccabad193e530c2babcffe4fc7fd96. -/
open AndersonAC.S78 AndersonAC.S9 AndersonAC.SolS9
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace IV.Compression
variable {n : Type} [Fintype n] [DecidableEq n]

theorem restrict_real (B : Matrix n n ℂ) (A : Finset n)
    (hB : IsUnit B) (hT : IsUnit (compress Aᶜ B)) :
    IsUnit (AndersonAC.SolS78.activeSchur B A) ∧
      (AndersonAC.SolS78.activeSchur B A)⁻¹ = compress A B⁻¹ := by
  classical
  let T := {i : n // i ∉ A}
  let U := compress A B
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
  letI := hd.invertible
  have hS : IsUnit (U - V * ⅟D * W) := Matrix.isUnit_fromBlocks_iff_of_invertible₂₂.mp hm
  have hid : U - V * ⅟D * W = S := by rw [Matrix.invOf_eq_nonsing_inv]; rfl
  letI := hm.invertible
  letI := hS.invertible
  refine ⟨by change IsUnit S; rw [← hid]; exact hS,?_⟩
  have he : (B⁻¹).submatrix e e = (Matrix.fromBlocks U V W D)⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv B e e, hblock]
  ext i j
  have htop := congrArg (fun K : Matrix (A ⊕ T) (A ⊕ T) ℂ => K (Sum.inl i) (Sum.inl j))
    (Matrix.invOf_fromBlocks₂₂_eq U V W D)
  simp only [Matrix.invOf_eq_nonsing_inv,Matrix.fromBlocks_apply₁₁] at htop
  exact htop.symm.trans (congrArg (fun K => K (Sum.inl i) (Sum.inl j)) he.symm)

def supported (A : Finset n) (G : Matrix n n ℂ) :=
  ∀ i j, i ∉ A ∨ j ∉ A → G i j = 0

theorem mul_top (A : Finset n) (G X : Matrix n n ℂ) (hg : supported A G) :
    compress A (G * X) = compress A G * compress A X := by
  ext i j
  change (G * X) i.val j.val = _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun x _ hx => by rw [hg _ x (.inr hx),zero_mul])]
  exact (Finset.sum_attach A (fun x => G i.val x * X x j.val)).symm

theorem identify (B : Matrix n n ℂ) (A : Finset n) (η : ℝ) (hb : B.IsHermitian)
    (hB : IsUnit B) (hT : IsUnit (compress Aᶜ B)) :
    let GP := F η (mask A * B⁻¹ * mask A)
    supported A GP ∧ compress A GP =
      (AndersonAC.SolS78.activeSchur B A - (η*Complex.I) • 1)⁻¹ := by
  let X := mask A * B⁻¹ * mask A
  let z := (η:ℂ)*Complex.I
  let G := F η X
  have hx : X.IsHermitian := by
    have hp := (mask_rules A).1
    unfold X Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hp.eq,hb.inv.eq,Matrix.mul_assoc]
  have hz := damping_isUnit X hx η
  have he : G - z • (G * X) = X := by
    rw [← Matrix.mul_smul]
    conv => lhs; lhs; rw [← mul_one G]
    rw [← mul_sub]
    exact (show X * (1-z • X)⁻¹ * (1-z • X) = X by
      rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hz),mul_one])
  have hg : supported A G := by
    rintro i j (hi|hj)
    · unfold G F
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by simp [X,mask,hi]
    · have h := congrArg (fun M => M i j) he
      have h0 : (G * X) i j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ => by simp [X,mask,hj]
      simpa [h0,show X i j = 0 by simp [X,mask,hj]] using h
  refine ⟨hg,?_⟩
  obtain ⟨hS,hSi⟩ := restrict_real B A hB hT
  let S := AndersonAC.SolS78.activeSchur B A
  have hs : compress A X = S⁻¹ := by
    unfold S
    rw [hSi]
    ext i j
    simp [compress,X,mask,i.prop,j.prop]
  have hh : compress A G - z • (compress A G * S⁻¹) = S⁻¹ := by
    have h := congrArg (compress A) he
    change compress A G - z • compress A (G * X) = compress A X at h
    rwa [mul_top A G X hg,hs] at h
  change compress A G = (S - z • 1)⁻¹
  symm
  apply Matrix.inv_eq_left_inv
  have hu : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)
  have h := congrArg (fun M => M * S) hh
  simp only [sub_mul,Matrix.smul_mul,Matrix.mul_assoc,hu,mul_one] at h
  rwa [mul_sub,Matrix.mul_smul,mul_one]
end IV.Compression


