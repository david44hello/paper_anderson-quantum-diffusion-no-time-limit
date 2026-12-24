-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1ModeTarget_v001
@[expose] public section

/- Appendix G. Orthogonal projection onto the unit disk, independent of mask and height. -/
noncomputable section
set_option autoImplicit false
namespace IV
def disk (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else ‖z‖⁻¹ • z

theorem disk_norm (z : ℂ) : ‖disk z‖ ≤ 1 := by
  unfold disk
  split
  · assumption
  · next h =>
    have hp : 0 < ‖z‖ := by linarith
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']

theorem disk_normal (z w : ℂ) (hw : ‖w‖ ≤ 1) :
    (star (z - disk z) * (w - disk z)).re ≤ 0 := by
  by_cases h : ‖z‖ ≤ 1
  · simp [disk,h]
  have hp : 0 < ‖z‖ := by linarith
  have he : ‖disk z‖ = 1 := by
    rw [disk,ite_eq_right h,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have hz : z - disk z = ((‖z‖ - 1 : ℝ) : ℂ) * disk z := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul,show (↑‖z‖ : ℂ) * disk z = ‖z‖ • disk z from (RCLike.real_smul_eq_coe_mul ‖z‖ (disk z)).symm]
    congr 1
    rw [disk,ite_eq_right h,smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hu : (star (disk z) * disk z).re = 1 := by
    rw [AndersonAC.S3H.star_mul_self_re,he]
    norm_num
  have hv := Complex.re_le_norm (star (disk z) * w)
  rw [norm_mul,norm_star,he,one_mul] at hv
  rw [hz,star_mul',show star ((‖z‖ - 1 : ℝ) : ℂ) = ((‖z‖ - 1 : ℝ) : ℂ) by simp,mul_assoc,Complex.re_ofReal_mul,
    mul_sub,Complex.sub_re,hu]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem disk_contract (z w : ℂ) : ‖disk z - disk w‖ ≤ ‖z - w‖ := by
  have ha := disk_normal z _ (disk_norm w)
  have hb := disk_normal w _ (disk_norm z)
  have h : ‖disk z - disk w‖ ^ 2 ≤ (star (z - w) * (disk z - disk w)).re := by
    rw [AndersonAC.S3H.norm_sq_eq_re_im]
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,
      Complex.sub_im] at ha hb ⊢
    linarith
  have he := h.trans (Complex.re_le_norm _)
  rw [norm_mul,norm_star,sq] at he
  rcases (norm_nonneg (disk z - disk w)).eq_or_lt with h0|h0
  · rw [← h0];exact norm_nonneg _
  exact le_of_mul_le_mul_right he h0

open AndersonAC.S3
variable {d L : ℕ} [NeZero L]
theorem disk_energy (v : Torus d L → ℂ) :
    gradientEnergy (disk ∘ v) ≤ gradientEnergy v := by
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (norm_nonneg _) (disk_contract _ _) 2

theorem fill_mask (A : Finset (Torus d L)) (f v : Torus d L → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    normSq (fun x => f x - disk (v x)) ≤
      (∑ x ∈ A, ‖f x - v x‖ ^ 2) + 4 * (Aᶜ.card : ℝ) := by
  unfold normSq
  rw [← Finset.sum_add_sum_compl A]
  refine add_le_add (Finset.sum_le_sum fun x _ => ?_) ?_
  · have h := disk_contract (f x) (v x)
    rw [show disk (f x) = f x by exact ite_eq_left (hf x)] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · have h := Aᶜ.sum_le_card_nsmul (fun x => ‖f x - disk (v x)‖ ^ 2) (4:ℝ) (by
      intro x _
      have hu := (norm_sub_le (f x) (disk (v x))).trans (add_le_add (hf x) (disk_norm _))
      exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (by norm_num))
    simpa only [nsmul_eq_mul,mul_comm] using h

end IV
