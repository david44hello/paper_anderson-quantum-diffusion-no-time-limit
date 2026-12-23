-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVBridge_v001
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

theorem J_nonneg {t : ℝ} (ht : 0 < t) (f : n → ℂ) (M : Matrix n n ℂ) :
    0 ≤ J t f M := by unfold J hs; positivity

theorem J_split {t : ℝ} (ht : 0 < t) (f : n → ℂ) (G P : Matrix n n ℂ) :
    J t f G ≤ 2 * J t f P + 2 * J t f (G-P) ∧
    J t f P ≤ 2 * J t f G + 2 * J t f (G-P) := by
  have hb (x y : ℂ) : ‖x‖^2 ≤ 2*‖y‖^2+2*‖x-y‖^2 := by
    have he := norm_sub_le (x-y) (-y)
    rw [sub_neg_eq_add, sub_add_cancel,norm_neg] at he
    nlinarith [sq_nonneg (‖x-y‖ - ‖y‖),norm_nonneg x,norm_nonneg y,norm_nonneg (x-y)]
  have hd : comm f (G-P) = comm f G - comm f P := by unfold comm;noncomm_ring
  let a := t / (2 * (Fintype.card n:ℝ))
  have ha : 0 ≤ a := by unfold a; positivity
  change a * hs (comm f G) ≤ 2*(a*hs (comm f P)) + 2*(a*hs (comm f (G-P))) ∧
    a * hs (comm f P) ≤ 2*(a*hs (comm f G)) + 2*(a*hs (comm f (G-P)))
  rw [hd]
  constructor
  all_goals
    rw [mul_left_comm 2 a, mul_left_comm 2 a,← mul_add]
    apply mul_le_mul_of_nonneg_left _ ha
    simp only [hs,Finset.mul_sum,← Finset.sum_add_distrib,Matrix.sub_apply]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  · exact hb _ _
  · rw [norm_sub_rev];exact hb _ _

theorem J_max [Nonempty n] (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (E t : ℝ) (ht : 0 < t) (f : n → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    J t f (matrixResolvent H E t) ≤ 2/t := by
  let G := matrixResolvent H E t
  have hG : matrixOpNorm G ≤ t⁻¹ := matrixResolvent_norm_pos H hH E t ht
  let N := (Fintype.card n:ℝ)
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have hb : hs G ≤ N*(t⁻¹)^2 := by
    have hb (i : n) : columnNormSq G i ≤ (t⁻¹)^2 := by
      rw [columnNormSq_eq_norm]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (G.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans (by
        simpa [matrixOpNorm] using hG)
    refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hb i).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left ((hcomm f hf G).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))) (by positivity :
      0 ≤ t/(2*N))).trans ?_
  exact le_of_eq (by field_simp;ring)
end IV.Compression

