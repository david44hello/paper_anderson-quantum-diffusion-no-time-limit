-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import AndersonAC.AgentS78.InitialComparison
public import AndersonAC.S3H.Fourier
public import AndersonAC.S78.Definitions

/-!
# The far tail of the active matrix, for one matrix

The second moment of the squared entries in the direction `l` is bounded by the Ward energy of the
slowest plane wave in this direction, since `|exp(2πia/L) - 1| ≥ 4|a|/L` for `|a| ≤ L/2`. This is
the last step in the proof of Lemma 5.3(1).
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
open AndersonAC.AgentS78 AndersonAC.S78
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace IV
section Wave
open AndersonAC.S3
variable {d L : ℕ} [NeZero L]

theorem chord_eq (θ : ℝ) : ‖Complex.exp (θ * Complex.I) - 1‖ = 2 * |Real.sin (θ/2)| := by
  have h : Complex.exp (θ * Complex.I) - 1 =
      Complex.exp ((θ/2 : ℝ) * Complex.I) * (2 * Complex.I * (Real.sin (θ/2) : ℂ)) := by
    rw [Complex.ofReal_sin]
    have h1 : Complex.exp (θ * Complex.I) =
        Complex.exp ((θ/2 : ℝ) * Complex.I) * Complex.exp ((θ/2 : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp ((θ/2 : ℝ) * Complex.I) * Complex.exp (-((θ/2 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [h1, Complex.sin]
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring_nf)) h2
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- The frequency of the slowest wave in direction `l`. -/
def lowest (l : Fin d) : AndersonAC.S3.Torus d L := Pi.single l 1

theorem lowest_angle (hL : 4 ≤ L) (l j : Fin d) :
    gridAngle (lowest (L := L) l) j = if j = l then 2 * Real.pi / L else 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  unfold gridAngle lowest
  by_cases h : j = l
  · subst h
    have h1 : 2 * 1 < L := by omega
    simp [ZMod.val_one, h1]
  · simp [h, Nat.pos_of_ne_zero (NeZero.ne L)]

theorem lowest_symbol (hL : 4 ≤ L) (l : Fin d) :
    laplacianSymbol (gridAngle (lowest (L := L) l)) ≤ 4 * Real.pi ^ 2 / (L:ℝ) ^ 2 := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  unfold laplacianSymbol
  rw [Finset.sum_eq_single l]
  · rw [lowest_angle hL, ite_eq_left rfl]
    have h : 2 * Real.pi / (L:ℝ) / 2 = Real.pi / L := by ring
    rw [h]
    have h1 : Real.sin (Real.pi / L) ^ 2 ≤ (Real.pi / L) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi / _)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    calc 4 * Real.sin (Real.pi / L) ^ 2 ≤ 4 * (Real.pi / L) ^ 2 := by linarith
      _ = _ := by rw [div_pow]; ring
  · intro j _ hj
    rw [lowest_angle hL, ite_eq_right hj]; simp
  · simp

theorem lowest_char (hL : 4 ≤ L) (l : Fin d) (x : AndersonAC.S3.Torus d L) :
    character (lowest l) x =
      Complex.exp ((2 * Real.pi * ((x l).valMinAbs : ℝ) / L : ℝ) * Complex.I) := by
  have hL0 : (L:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h1 : character (lowest l) x =
      Complex.exp ((2 * Real.pi * ((x l).val : ℝ) / L : ℝ) * Complex.I) := by
    unfold character
    congr 1
    rw [Finset.sum_eq_single l]
    · rw [lowest_angle hL, ite_eq_left rfl]; push_cast; ring
    · intro j _ hj
      rw [lowest_angle hL, ite_eq_right hj]; simp
    · simp
  rw [h1, ZMod.valMinAbs_def_pos]
  split_ifs with h
  · simp
  · rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    push_cast
    field_simp
    ring

/-- The lowest wave in direction `l` separates two sites by at least `4 |x_l - y_l| / L`. -/
theorem lowest_chord (hL : 4 ≤ L) (l : Fin d) (x y : AndersonAC.S3.Torus d L) :
    4 * |((x l - y l).valMinAbs : ℝ)| / L ≤ ‖character (lowest l) x - character (lowest l) y‖ := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hpi := Real.pi_pos
  have e : character (lowest l) x - character (lowest l) y =
      character (lowest l) y * (character (lowest l) (x - y) - 1) := by
    have : character (lowest l) x = character (lowest l) y * character (lowest l) (x - y) := by
      rw [← charAddX, add_sub_cancel]
    rw [this]; ring
  rw [e, norm_mul, character_norm_eq, one_mul, lowest_char hL, chord_eq]
  set v := (((x - y) l).valMinAbs : ℝ) with hv
  have hv' : ((x l - y l).valMinAbs : ℝ) = v := by rw [hv, Pi.sub_apply]
  rw [hv']
  have hhalf : |v| ≤ L / 2 := by
    have h := ZMod.natAbs_valMinAbs_le ((x - y) l)
    have h2 : ((((x - y) l).valMinAbs.natAbs : ℕ) : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_natAbs, Int.cast_abs] at h2
    exact h2.trans Nat.cast_div_le
  have harg : 2 * Real.pi * v / L / 2 = Real.pi * v / L := by ring
  rw [harg]
  have habs : |Real.sin (Real.pi * v / L)| = Real.sin (Real.pi * |v| / L) := by
    rcases le_total 0 v with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      rw [abs_of_nonneg h] at hhalf
      rw [div_le_iff₀ hL0]; nlinarith
    · rw [abs_of_nonpos h, show Real.pi * v / L = -(Real.pi * -v / L) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg]
      rw [abs_of_nonpos h] at hhalf
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · have : 0 ≤ -v := by linarith
        positivity
      · rw [div_le_iff₀ hL0]; nlinarith
  rw [habs]
  have hj := Real.mul_le_sin (x := Real.pi * |v| / L) (by positivity)
    (by rw [div_le_div_iff₀ hL0 two_pos]; nlinarith)
  have : 2 / Real.pi * (Real.pi * |v| / L) = 2 * |v| / L := by field_simp
  rw [this] at hj
  calc 4 * |v| / L = 2 * (2 * |v| / L) := by ring
    _ ≤ _ := by linarith
end Wave

variable {ι : Type}
/-- The energies of the real and the imaginary part of `f` add up to the sum with
`|f i - f j|²`. -/
theorem wardEnergy_complex (A : Finset ι) (p : ι → ℝ) (n : Matrix ι ι ℂ) (f : ι → ℂ) :
    wardEnergy A p n (fun x => (f x).re) + wardEnergy A p n (fun x => (f x).im) =
      (1/2) * ∑ i ∈ A, ∑ j ∈ A, p i * p j * ‖n i j‖ ^ 2 * ‖f i - f j‖ ^ 2 := by
  unfold wardEnergy
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AndersonAC.S3H.norm_sq_eq_re_im (f i - f j), Complex.sub_re, Complex.sub_im]
  ring

/-- **Far tail for one matrix.** If the weights on `A` are at least `c > 0`, the energy of the slowest wave in
the direction `l` bounds the second moment of `‖n i j‖²` in this direction. -/
theorem far_core {d m : ℕ} (hm : 0 < m) (A : Finset (Torus d m)) (p : Torus d m → ℝ)
    (n : Matrix (Torus d m) (Torus d m) ℂ) (c B : ℝ) (hc : 0 < c) (hp : ∀ i ∈ A, c ≤ p i) (l : Fin d)
    (hB : wardEnergy A p n (fun x => (AndersonAC.S3.character
          (L := OAI.Anderson.sideLength m) (lowest l) x).re) +
        wardEnergy A p n (fun x => (AndersonAC.S3.character
          (L := OAI.Anderson.sideLength m) (lowest l) x).im) ≤ B) :
    8 * c ^ 2 / (OAI.Anderson.sideLength m : ℝ) ^ 2 *
      ∑ i ∈ A, ∑ j ∈ A, ((i l - j l).valMinAbs : ℝ) ^ 2 * ‖n i j‖ ^ 2 ≤ B := by
  rw [wardEnergy_complex] at hB
  refine le_trans ?_ hB
  have hL := sideLength_ge_four hm
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h1 := lowest_chord (L := OAI.Anderson.sideLength m) hL l i j
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [div_pow, mul_pow, sq_abs] at h2
  have h3 : c ^ 2 ≤ p i * p j := by
    rw [sq]; exact mul_le_mul (hp i hi) (hp j hj) hc.le (hc.le.trans (hp i hi))
  have h4 : 0 ≤ ‖n i j‖ ^ 2 := sq_nonneg _
  have h5 := mul_le_mul h3 h2 (by positivity) ((sq_nonneg c).trans h3)
  have h6 := mul_le_mul_of_nonneg_right h5 h4
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h6
    (by norm_num : (0:ℝ) ≤ 1/2)).trans (le_of_eq ?_)) <;> ring
end IV
