-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Cayley_v001
public import QuantumEscape.H1Trace_v001
@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace IV.Compression
variable {n : Type} [Fintype n] [DecidableEq n]

theorem projected (B P : Matrix n n ℂ) (h : (P*B*P).IsHermitian) (hp : P * P = P)
    (η : ℝ) :
    let A := 1 - (η * Complex.I) • B
    let C := P + (η * Complex.I) • F η (P*B*P)
    P*C = C ∧ P*A*C = P := by
  let z := (η:ℂ) * Complex.I
  let M := P*B*P
  let S := 1 - z • M
  let C := P + z • F η M
  have hl : P*M = M := by unfold M; rw [← mul_assoc,← mul_assoc,hp]
  have hr : M*P = M := by unfold M;rw [mul_assoc _ P P,hp]
  have hc : P*C = C := by
    unfold C F
    rw [mul_add,hp,Matrix.mul_smul,← mul_assoc,hl]
  have hs : S * C = P := by
    have hid : C = S⁻¹ - (1-P) := by
      change C = (1 - (η * Complex.I) • M)⁻¹ - (1-P)
      rw [reserve_id η M h]
      change P + z • F η M = 1 + z • F η M - (1 - P)
      abel
    have hq : S * (1-P) = 1-P := by
      unfold S
      rw [sub_mul,one_mul,Matrix.smul_mul,mul_sub,mul_one,hr,sub_self,smul_zero,sub_zero]
    have hu : IsUnit S := damping_isUnit M h η
    rw [hid,mul_sub,hq,Matrix.mul_nonsing_inv _ (S.isUnit_iff_isUnit_det.mp hu)]
    abel
  have hm : M*C = P*B*C := by unfold M;rw [mul_assoc _ P C,hc]
  refine ⟨hc,?_⟩
  change P * (1-z • B) * C = P
  unfold S at hs
  rw [sub_mul,one_mul,Matrix.smul_mul,hm] at hs
  rw [mul_sub,mul_one,Matrix.mul_smul,sub_mul,hc,Matrix.smul_mul,hs]

theorem compressed : Bound := by
  intro ι _ _ B P hB hP hp η hη
  let z := (η:ℂ) * Complex.I
  let A := 1 - z • B
  let R := A⁻¹
  let C := P + z • F η (P*B*P)
  let Q := 1-P
  have ha : Aᴴ + A = 1 + 1 := by
    have hz : star z = -z := by simp [z]
    unfold A
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,hB.eq,
      hz,neg_smul]
    abel
  have hq : Qᴴ = Q := by unfold Q;rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hP.eq]
  have he : Q*Q = Q := by unfold Q;rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]
  have hm : (P*B*P).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hP.eq,hB.eq,← mul_assoc]
  obtain ⟨hc,hpc⟩ := projected B P hm hp η
  have hu : IsUnit A := damping_isUnit B hB η
  have hh := A.isUnit_iff_isUnit_det.mp hu
  have ht : hs (R-C) ≤ (Q.rank : ℝ) :=
    difference A R C P ha (Matrix.nonsing_inv_mul A hh) (Matrix.mul_nonsing_inv A hh) hP.eq hc hpc
  have hr : R = 1 + z • F η B := reserve_id η B hB
  have hqc : Q * C = 0 := by
    change (1-P)*C = 0
    rw [sub_mul,one_mul,show P*C = C from hc,sub_self]
  refine trace_loss (R-C) Q (F η B) η hη hq he ht ?_ _ ?_
  · rw [mul_sub,hqc,sub_zero,hr,mul_add,mul_one,Matrix.mul_smul]
  · change R-C-Q = z • (F η B - F η (P*B*P))
    rw [hr,smul_sub]
    unfold C Q
    abel

end IV.Compression
