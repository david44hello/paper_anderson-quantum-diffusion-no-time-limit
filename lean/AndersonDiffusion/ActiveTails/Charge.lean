-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import AndersonAC.S3.ChargeEstimate
public import AndersonAC.AgentS78.InitialComparison

/-!
# The inverse Laplacian on a neutral charge

For `d ≥ 3`, a neutral charge `y` on the torus and `0 < a ≤ 1`, the form `⟨y, Λ⁺ y⟩` is at most
`C (a^(d-2) ‖y‖₁² + a⁻² ‖y‖₂²)`. This is the splitting of the Fourier sum in the proof of
Lemma 5.3(2). The sum over the low frequencies is `ball_frequency_sum_pow` of Yao Xu's library
anderson-ac-lean4 (Apache License 2.0).
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
open AndersonAC.AgentS78 AndersonAC.S78
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace IV
open AndersonAC.S3H in
/-- For `d ≥ 3`: the torus form of the inverse Laplacian, split at any frequency `0 < a ≤ 1`. -/
theorem charge_split_complex {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 4 ≤ L → ∀ v : AndersonAC.S3.Torus d L → ℂ,
      ∀ a : ℝ, 0 < a → a ≤ 1 →
        AndersonAC.S3.form (AndersonAC.S3.laplacianPlus (d := d) (L := L)) v ≤
          C * (a ^ (d-2) * AndersonAC.S3.normOne v ^ 2 + (a ^ 2)⁻¹ * AndersonAC.S3.normSq v) := by
  have hC := AndersonAC.S3.circulantCalculus_proof
  obtain ⟨C₁, hC₁, hball⟩ := AndersonAC.S3.ball_frequency_sum_pow (d := d) hd
  have hpi := Real.pi_pos
  refine ⟨C₁ + Real.pi ^ 2 / 4, by positivity, fun L _ hL v a ha0 ha1 => ?_⟩
  set M1 := AndersonAC.S3.normOne v with hM1
  set S2 := AndersonAC.S3.normSq v with hS2
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [AndersonAC.S3.form_laplacianPlus hC hL v]
  have hfl (k : AndersonAC.S3.Torus d L) : ‖AndersonAC.S3.fourier v k‖ ≤ M1 := by
    unfold AndersonAC.S3.fourier
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, norm_star, AndersonAC.S3.norm_character, mul_one]
  have hpt : ∀ k : AndersonAC.S3.Torus d L,
      (if k = 0 then 0 else (AndersonAC.S3.laplacianSymbol (AndersonAC.S3.gridAngle k))⁻¹) *
          ‖AndersonAC.S3.fourier v k‖ ^ 2 ≤
        M1 ^ 2 * (if 0 < AndersonAC.S3.radius (AndersonAC.S3.gridAngle k) ∧
            AndersonAC.S3.radius (AndersonAC.S3.gridAngle k) ≤ a
          then (AndersonAC.S3.laplacianSymbol (AndersonAC.S3.gridAngle k))⁻¹ else 0) +
        Real.pi ^ 2 / (4 * a ^ 2) * ‖AndersonAC.S3.fourier v k‖ ^ 2 := by
    intro k
    have hF2 : ‖AndersonAC.S3.fourier v k‖ ^ 2 ≤ M1 ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hfl k) 2
    have hsec : 0 ≤ Real.pi ^ 2 / (4 * a ^ 2) * ‖AndersonAC.S3.fourier v k‖ ^ 2 := by positivity
    by_cases hk : k = 0
    · simp only [ite_eq_left hk, zero_mul]
      refine add_nonneg (mul_nonneg (sq_nonneg _) ?_) hsec
      split_ifs
      · exact inv_nonneg.mpr (le_trans (by positivity) (AndersonAC.S3.laplacianSymbol_ge_radius k))
      · exact le_rfl
    · rw [ite_eq_right hk]
      have hr := AndersonAC.S3.radius_pos_of_ne hk
      have hℓ := AndersonAC.S3.laplacianSymbol_ge_radius k
      have hℓpos : 0 < AndersonAC.S3.laplacianSymbol (AndersonAC.S3.gridAngle k) :=
        lt_of_lt_of_le (by positivity) hℓ
      by_cases hra : AndersonAC.S3.radius (AndersonAC.S3.gridAngle k) ≤ a
      · rw [ite_eq_left ⟨hr, hra⟩]
        have : (AndersonAC.S3.laplacianSymbol (AndersonAC.S3.gridAngle k))⁻¹ *
            ‖AndersonAC.S3.fourier v k‖ ^ 2 ≤
            M1 ^ 2 * (AndersonAC.S3.laplacianSymbol (AndersonAC.S3.gridAngle k))⁻¹ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hF2 (by positivity)
        linarith
      · rw [ite_eq_right (fun h => hra h.2)]
        push Not at hra
        have h1 : (AndersonAC.S3.laplacianSymbol (AndersonAC.S3.gridAngle k))⁻¹ ≤
            Real.pi ^ 2 / (4 * a ^ 2) := by
          rw [inv_le_comm₀ hℓpos (by positivity), inv_div]
          have : 4 / Real.pi ^ 2 * a ^ 2 ≤
              AndersonAC.S3.laplacianSymbol (AndersonAC.S3.gridAngle k) := by
            refine le_trans ?_ hℓ
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0.le hra.le 2) (by positivity)
          calc 4 * a ^ 2 / Real.pi ^ 2 = 4 / Real.pi ^ 2 * a ^ 2 := by ring
            _ ≤ _ := this
        have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖AndersonAC.S3.fourier v k‖)
        simp only [mul_zero, zero_add]
        exact this
  have hP : AndersonAC.S3.gridAvgReal
      (fun k : AndersonAC.S3.Torus d L => ‖AndersonAC.S3.fourier v k‖ ^ 2) = S2 := by
    obtain ⟨-, h2, -⟩ := hC d L hL
    rw [← h2 v]
  refine (AndersonAC.S3.gridAvgReal_mono hpt).trans ?_
  rw [AndersonAC.S3.gridAvgReal_add, AndersonAC.S3.gridAvgReal_mul_left,
    AndersonAC.S3.gridAvgReal_mul_left, hP]
  have h1 := mul_le_mul_of_nonneg_left (hball L hL a ha0 ha1) (sq_nonneg M1)
  have h2 : Real.pi ^ 2 / (4 * a ^ 2) * S2 = Real.pi ^ 2 / 4 * ((a ^ 2)⁻¹ * S2) := by
    field_simp
  have h3 : 0 ≤ a ^ (d-2) * M1 ^ 2 := by positivity
  have h4 : 0 ≤ (a ^ 2)⁻¹ * S2 := by positivity
  rw [h2]
  nlinarith [mul_nonneg hC₁.le h4, mul_nonneg (by positivity : 0 ≤ Real.pi ^ 2 / 4) h3]

/-- For `d ≥ 3` and `0 < a ≤ 1`: `⟨y, Λ⁺ y⟩ ≤ C (a^(d-2) ‖y‖₁² + a⁻² ‖y‖₂²)` for every neutral real charge on
the torus. -/
theorem charge_split {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ y : Torus d m → ℝ, ∑ i, y i = 0 →
      ∀ a : ℝ, 0 < a → a ≤ 1 →
        inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y ≤
          C * (a ^ (d-2) * (∑ i, |y i|) ^ 2 + (a ^ 2)⁻¹ * ∑ i, y i ^ 2) := by
  obtain ⟨C, hC, h⟩ := charge_split_complex (d := d) hd
  refine ⟨C, hC, fun m hm y hy a ha ha1 => ?_⟩
  rw [lambda_eq_laplacianPlus hm y hy]
  refine (h (OAI.Anderson.sideLength m) (sideLength_ge_four hm) (cx y) a ha ha1).trans (le_of_eq ?_)
  have h1 : AndersonAC.S3.normOne (cx y) = ∑ i, |y i| := by
    unfold AndersonAC.S3.normOne cx
    exact Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 : AndersonAC.S3.normSq (cx y) = ∑ i, y i ^ 2 := by
    unfold AndersonAC.S3.normSq cx
    exact Finset.sum_congr rfl fun x _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h1, h2]

/-- For `d ≥ 3` and `r ≥ 1`, a neutral charge with `‖y‖₁` and `‖y‖₂²` of order `r^d` has inverse gradient
energy of order `r^(d+2)`. This is the bound for the charge of a cube of side `r`. -/
theorem charge_cube {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → ∀ y : Torus d m → ℝ, ∑ i, y i = 0 →
      ∀ r M : ℝ, 1 ≤ r → 0 ≤ M → ∑ i, |y i| ≤ M * r ^ d → ∑ i, y i ^ 2 ≤ M * r ^ d →
        inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y ≤
          C * ((M ^ 2 + M) * r ^ (d+2)) := by
  obtain ⟨C, hC, h⟩ := charge_split (d := d) hd
  refine ⟨C, hC, fun m hm y hy r M hr hM h1 h2 => ?_⟩
  have hr0 : 0 < r := by linarith
  refine (h m hm y hy r⁻¹ (by positivity) (inv_le_one_of_one_le₀ hr)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC.le
  have h0 : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e1 : (r⁻¹) ^ (d-2) * (∑ i, |y i|) ^ 2 ≤ M ^ 2 * r ^ (d+2) := by
    calc (r⁻¹) ^ (d-2) * (∑ i, |y i|) ^ 2 ≤ (r⁻¹) ^ (d-2) * (M * r ^ d) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by positivity)
      _ = M ^ 2 * r ^ (d+2) := by
          have e : r ^ d * r ^ d = r ^ (d-2) * r ^ (d+2) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          rw [inv_pow, mul_pow, sq (r ^ d), e]
          field_simp
  have e2 : ((r⁻¹) ^ 2)⁻¹ * ∑ i, y i ^ 2 ≤ M * r ^ (d+2) := by
    calc ((r⁻¹) ^ 2)⁻¹ * ∑ i, y i ^ 2 ≤ ((r⁻¹) ^ 2)⁻¹ * (M * r ^ d) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = M * r ^ (d+2) := by rw [inv_pow, inv_inv, pow_add]; ring
  linarith
end IV
