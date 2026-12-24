-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVSchur_v001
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

def comm (f : n → ℂ) (G : Matrix n n ℂ) := Matrix.diagonal f * G - G * Matrix.diagonal f

theorem change_comm (A B X Y : Matrix n n ℂ) (f : n → ℂ)
    (hx : A * X = 1 ∧ X * A = 1) (hy : B * Y = 1 ∧ Y * B = 1)
    (hz : Matrix.diagonal f * (B-A) = (B-A) * Matrix.diagonal f) :
    comm f X = X*B * comm f Y * (B*X) := by
  let U := Matrix.diagonal f
  have he : B*U - U*B = A*U - U*A := by
    change U * (B-A) = (B-A) * U at hz
    rw [mul_sub,sub_mul] at hz
    linear_combination (norm := abel) -hz
  have fac : X*(A*U-U*A)*X = comm f X := by
    calc
      _ = (X*A)*U*X-X*U*(A*X) := by noncomm_ring
      _ = _ := by rw [hx.2,hx.1,one_mul,mul_one];rfl
  have fac' : B*comm f Y*B = B*U-U*B := by
    calc
      _ = B*U*(Y*B)-(B*Y)*U*B := by unfold comm U; noncomm_ring
      _ = _ := by rw [hy.2,hy.1,mul_one,one_mul]
  rw [← fac,← he,← fac']
  simp only [Matrix.mul_assoc]

theorem one_bound (n : Type) [Fintype n] [DecidableEq n] :
    ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one,Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by simp

def damp (S : Matrix n n ℂ) (t : ℝ) (r : n → ℂ) :=
  S - (t : ℂ) • Matrix.diagonal r

def factor (p P : ℝ) := 1 + (2 * P) / p

theorem compare (S X Y : Matrix n n ℂ) (hS : S.IsHermitian) (f r s : n → ℂ)
    {t p P : ℝ} (ht : 0 < t) (hp : 0 < p) (hP : 0 < P)
    (hr : ∀ i, p ≤ (r i).im) (hr' : ∀ i, ‖r i‖ ≤ P) (hs' : ∀ i, ‖s i‖ ≤ P)
    (hx : damp S t r * X = 1 ∧ X * damp S t r = 1)
    (hy : damp S t s * Y = 1 ∧ Y * damp S t s = 1) :
    hs (comm f X) ≤ factor p P ^ 4 * hs (comm f Y) := by
  let A := damp S t r
  let B := damp S t s
  have he : B-A = (t:ℂ) • Matrix.diagonal (r-s) := by
    unfold A B damp
    rw [show Matrix.diagonal (r-s) = Matrix.diagonal r - Matrix.diagonal s from (Matrix.diagonal_sub r s).symm,smul_sub]
    abel
  have hc : Matrix.diagonal f * (B-A) = (B-A)*Matrix.diagonal f := by
    rw [he,Matrix.mul_smul,Matrix.smul_mul,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact congrArg _ (congrArg Matrix.diagonal (funext fun i => mul_comm _ _))
  have hz : ‖B-A‖ ≤ t * (2*P) := by
    rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,Matrix.l2_opNorm_diagonal]
    apply mul_le_mul_of_nonneg_left _ ht.le
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*P)).mpr fun i => ?_
    rw [Pi.sub_apply,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hr' i) (hs' i))
  have hu : ‖X‖ ≤ (t*p)⁻¹ := by
    rw [← Matrix.inv_eq_right_inv hx.1]
    exact dissipative_inverse_bound_proof S hS t p ht hp r hr
  have hb : ‖X‖ * ‖B-A‖ ≤ 2*P/p := by
    refine (mul_le_mul hu hz (norm_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by field_simp)
  have hl : ‖X*B‖ ≤ factor p P := by
    rw [show X*B = 1 + X*(B-A) by rw [mul_sub,show X*A=1 from hx.2];abel]
    exact (norm_add_le _ _).trans (add_le_add (one_bound n) ((norm_mul_le _ _).trans hb))
  have hR : ‖B*X‖ ≤ factor p P := by
    rw [show B*X = 1 + (B-A)*X by rw [sub_mul,show A*X=1 from hx.1];abel]
    exact (norm_add_le _ _).trans (add_le_add (one_bound n)
      ((norm_mul_le _ _).trans (by rw [mul_comm];exact hb)))
  have hs0 (M : Matrix n n ℂ) : hs M = AndersonAC.SolS78Var.hsSq M :=
    Finset.sum_comm
  rw [change_comm A B X Y f hx hy hc,hs0,hs0]
  exact AndersonAC.SolS78Var.hsSq_two_mul _ _ _ _ (by unfold factor; positivity) hl hR
end IV.Compression


