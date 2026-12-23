-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Rank_v001
@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace IV.Compression
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Apply the Cayley transform on the range of P and extend by minus the identity. -/
theorem cayley (A C P : Matrix n n ℂ) (ha : Aᴴ + A = 1 + 1)
    (hp : Pᴴ = P) (hc : P*C = C) (he : P*A*C = P) :
    ‖C + C - 1‖ ≤ 1 := by
  have hl : Cᴴ * P = Cᴴ := by
    have h := congrArg Matrix.conjTranspose hc
    rwa [Matrix.conjTranspose_mul,hp] at h
  have ht : Cᴴ * A * C = Cᴴ := by
    calc
      _ = Cᴴ * (P * A * C) := by rw [← mul_assoc,← mul_assoc,hl]
      _ = Cᴴ := by rw [he,hl]
  have hr := congrArg Matrix.conjTranspose ht
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    ← mul_assoc] at hr
  have hq : C + Cᴴ = Cᴴ * C + Cᴴ * C := by
    calc
      C + Cᴴ = Cᴴ * (Aᴴ+A) * C := by rw [mul_add,add_mul,hr,ht]
      _ = _ := by rw [ha,mul_add,mul_one,add_mul]
  have hunit : ∀ U : Matrix n n ℂ, U ∈ unitary (Matrix n n ℂ) → ‖U‖ ≤ 1 := by
    intro U hU
    rcases subsingleton_or_nontrivial (Matrix n n ℂ) with h | h
    · rw [Subsingleton.elim U 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_of_mem_unitary hU).le
  apply hunit
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_sub,Matrix.conjTranspose_add,
    Matrix.conjTranspose_one,sub_mul,mul_sub,one_mul,mul_one,add_mul,mul_add]
  rw [← hq]
  abel

theorem difference (A R C P : Matrix n n ℂ) (ha : Aᴴ + A = 1 + 1)
    (hi : R * A = 1) (hi' : A * R = 1)
    (hp : Pᴴ = P) (hc : P*C = C) (he : P*A*C = P) :
    hs (R-C) ≤ ((1-P).rank : ℝ) := by
  have h1 := cayley A R 1 ha Matrix.conjTranspose_one (one_mul _) (by rw [one_mul,hi'])
  have h2 := cayley A C P ha hp hc he
  have hnorm : ‖R-C‖ ≤ 1 := by
    have h := (norm_sub_le (R+R-1) (C+C-1)).trans (add_le_add h1 h2)
    rw [show R+R-1-(C+C-1) = (2:ℝ) • (R-C) by rw [two_smul];abel,
      norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    linarith
  have hz : P*(A*(R-C)) = 0 := by rw [mul_sub,hi',mul_sub,mul_one,← mul_assoc,he,sub_self]
  have hr : (R-C).rank ≤ (1-P).rank := by
    have heq : R-C = R * ((1-P) * (A * (R-C))) := by
      rw [sub_mul,one_mul,hz,sub_zero,← mul_assoc,hi,one_mul]
    rw [heq]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
  refine (rank_hs _).trans ?_
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [one_pow] at hsq
  exact (mul_le_mul (by exact_mod_cast hr) hsq (sq_nonneg _) (Nat.cast_nonneg _)).trans
    (mul_one _).le

theorem reserve_id (η : ℝ) (B : Matrix n n ℂ) (hB : B.IsHermitian) :
    (1 - (η * Complex.I) • B)⁻¹ = 1 + (η * Complex.I) • F η B := by
  have h := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (damping_isUnit B hB η))
  rw [sub_mul,one_mul,Matrix.smul_mul] at h
  exact sub_eq_iff_eq_add.mp h

end IV.Compression
