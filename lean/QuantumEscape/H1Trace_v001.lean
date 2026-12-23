-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Rank_v001
@[expose] public section
noncomputable section
open scoped Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace IV.Compression
variable {n : Type} [Fintype n] [DecidableEq n]

theorem hs_scale (η : ℝ) (M : Matrix n n ℂ) :
    hs ((η * Complex.I) • M) = η^2 * hs M := by
  simp only [hs,Matrix.smul_apply,smul_eq_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

theorem trace_loss (D Q G : Matrix n n ℂ) (η : ℝ) (hη : 0 < η)
    (hq : Qᴴ = Q) (he : Q*Q = Q) (hr : hs D ≤ (Q.rank : ℝ))
    (hG : Q*D = Q + (η * Complex.I) • (Q*G))
    (T : Matrix n n ℂ) (hT : D-Q = (η * Complex.I) • T) :
    η * hs T ≤ 2 * (Q*G).trace.im := by
  have hh : hs (D-Q) = hs D + Q.trace.re - 2 * (Q*D).trace.re := by
    have hx : (Dᴴ * Q).trace.re = (Q * D).trace.re := by
      have ht := Matrix.trace_conjTranspose (Q*D)
      rw [Matrix.conjTranspose_mul,hq] at ht
      rw [ht,Complex.star_def,Complex.conj_re]
    rw [hs_trace,Matrix.conjTranspose_sub,hq,sub_mul,mul_sub,mul_sub,he,Matrix.trace_sub,
      Matrix.trace_sub,Matrix.trace_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re,hx,hs_trace]
    ring
  rw [hT,hs_scale,hG,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,Complex.add_re,
    Complex.mul_re,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re,
    projection_trace Q he] at hh
  apply le_of_mul_le_mul_left _ hη
  linarith
end IV.Compression
