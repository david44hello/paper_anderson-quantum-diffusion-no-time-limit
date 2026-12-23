-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Compression_v001
@[expose] public section
/- The scalar inverse identity is adapted from Yao Xu, S9Fin/Schur.lean,
anderson-ac-lean4 27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. -/
noncomputable section
open scoped Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace IV.Compression
variable {n : Type} [Fintype n] [DecidableEq n]

def mask (A : Finset n) : Matrix n n ℂ :=
  Matrix.diagonal fun i => if i ∈ A then 1 else 0

theorem mask_rules (A : Finset n) :
    (mask A).IsHermitian ∧ mask A * mask A = mask A := by
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    by_cases h : i = j
    · subst j; by_cases ha : i ∈ A <;> simp [mask,ha]
    simp [mask,h,Ne.symm h]
  · ext i j
    by_cases hij : i = j
    · subst j; by_cases h : i ∈ A <;> simp [mask,h]
    simp [mask,hij]

theorem mask_loss (A : Finset n) (M : Matrix n n ℂ) :
    ((1-mask A)*M).trace.im = ∑ i ∈ Aᶜ, (M i i).im := by
  rw [sub_mul,one_mul,Matrix.trace,Complex.im_sum,
    ← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => i ∈ Aᶜ)
      (by intro i _ hi; by_contra h; have ha : i ∈ A := by simpa using h
          simp [mask,Matrix.diagonal_mul,ha] at hi)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [mask,Matrix.diagonal_mul,Finset.mem_compl.mp hi]

theorem hcomm (f : n → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (M : Matrix n n ℂ) :
    hs (Matrix.diagonal f * M - M * Matrix.diagonal f) ≤ 4 * hs M := by
  simp only [hs, Finset.mul_sum, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [mul_comm (M j i),← sub_mul,norm_mul,mul_pow]
  have h := (norm_sub_le (f j) (f i)).trans (add_le_add (hf j) (hf i))
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)) (sq_nonneg _)

def J (η : ℝ) (f : n → ℂ) (M : Matrix n n ℂ) :=
  η / (2 * (Fintype.card n : ℝ)) * hs (Matrix.diagonal f * M - M * Matrix.diagonal f)

/-- Here S denotes H minus E, prior to any elimination.
The conclusion is pointwise in the mask, even if chosen using S. -/
theorem physical (S : Matrix n n ℂ) (hH : S.IsHermitian) (hS : IsUnit S)
    (η : ℝ) (hη : 0 < η) (A : Finset n) (f : n → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    let G := (S - (η * Complex.I) • (1 : Matrix n n ℂ))⁻¹
    let GP := F η (mask A * S⁻¹ * mask A)
    η * hs (G-GP) ≤ 2 * ∑ i ∈ Aᶜ, (G i i).im ∧
    J η f (G-GP) ≤ 4 * (∑ i ∈ Aᶜ, (G i i).im) / (Fintype.card n : ℝ) := by
  have hfac : S - (η * Complex.I) • 1 = (1 - (η * Complex.I) • S⁻¹) * S := by
    rw [sub_mul, one_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS)]
  have hid : (S - (η * Complex.I) • 1)⁻¹ = F η S⁻¹ := by rw [hfac,Matrix.mul_inv_rev]; rfl
  obtain ⟨hp,he⟩ := mask_rules A
  have hh := compressed n S⁻¹ (mask A) hH.inv hp he η hη
  rw [mask_loss] at hh
  dsimp only
  rw [hid]
  refine ⟨hh,?_⟩
  let M := F η S⁻¹ - F η (mask A * S⁻¹ * mask A)
  let N := (Fintype.card n : ℝ)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  calc
    J η f M ≤ η / (2*N) * (4 * hs M) :=
      mul_le_mul_of_nonneg_left (hcomm f hf M) (by positivity)
    _ = (2 * (η * hs M)) / N := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by unfold M; linarith only [hh]) hn
end IV.Compression
