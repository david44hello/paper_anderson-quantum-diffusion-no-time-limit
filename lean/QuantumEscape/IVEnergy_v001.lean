-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVDamping_v001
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

theorem restrict_comm (A : Finset n) (f : n → ℂ) (G : Matrix n n ℂ) (hg : supported A G) :
    hs (comm f G) = hs (comm (fun i : A => f i) (compress A G)) := by
  have h (i j : n) (h : i ∉ A ∨ j ∉ A) : ‖comm f G i j‖ ^ 2 = 0 := by
    simp [comm,hg i j h]
  unfold hs
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun i _ hi =>
    Finset.sum_eq_zero fun j _ => h j i (.inr hi)), ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun j _ hj =>
    h j i.val (.inl hj)), ← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro j _
  simp [comm,compress]

theorem energy (s : Endpoint n) (r f : n → ℂ) {t : ℝ} (ht : 0 < t) :
    complexify (endpointEnergy s r t) f =
      t / 2 * (∑ i : s.active, ∑ j : s.active, (r i).im * (r j).im *
        ‖comm (fun k : s.active => f k) (compress s.active s.g) i j‖^2) := by
  unfold complexify endpointEnergy wardEnergy
  rw [← mul_add,← Finset.sum_add_distrib,← Finset.sum_attach,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib,← Finset.sum_attach,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : comm (fun k : s.active => f k) (compress s.active s.g) i j =
      (f i - f j) * s.g i j := by
    simp [comm,compress,sub_mul,mul_comm]
  rw [he,norm_mul,mul_pow,Complex.sq_norm (f i - f j),Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  simp only [normalizedInverse,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg t),Real.sq_sqrt ht.le]
  ring

theorem energy_bounds (s : Endpoint n) (r f : n → ℂ) {t p P : ℝ}
    (ht : 0 < t) (hp : 0 < p)
    (hr : ∀ i ∈ s.active, p ≤ (r i).im ∧ (r i).im ≤ P) :
    let g := comm (fun k : s.active => f k) (compress s.active s.g)
    let D := complexify (endpointEnergy s r t) f
    p^2 * (t/2 * hs g) ≤ D ∧ D ≤ P^2 * (t/2 * hs g) := by
  intro g D
  have he : hs g = ∑ i, ∑ j, ‖g i j‖^2 := Finset.sum_comm
  unfold D
  rw [he,energy s r f ht, mul_left_comm (p^2),mul_left_comm (P^2)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [sq]
    exact mul_le_mul (hr i i.prop).1 (hr j j.prop).1 hp.le (hp.le.trans (hr i i.prop).1)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [sq]
    exact mul_le_mul (hr i i.prop).2 (hr j j.prop).2 (hp.le.trans (hr j j.prop).1)
      ((hp.le.trans (hr i i.prop).1).trans (hr i i.prop).2)
end IV.Compression
