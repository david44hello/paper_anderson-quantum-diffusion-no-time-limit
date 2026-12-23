-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.RowPhase
public import AndersonDiffusion.Bridge.TorusLattice

/-!
# A small change of the frequency on the lattice

The resolvent on the lattice decays exponentially. So the phase sum of a row changes little when the
frequency moves by `2π / L`. This is the step from `k'` to `k` in the proof of Proposition 3.4(2).
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open MeasureTheory

variable {d : ℕ}

theorem siteNormOne_nonneg (x : Site d) : 0 ≤ siteNormOne x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem dotSite_sub_abs_le {k k' : Vec d} {δ : ℝ} (hk : ∀ j, |k' j - k j| ≤ δ) (x : Site d) :
    |dotSite k' x - dotSite k x| ≤ δ * siteNormOne x := by
  unfold dotSite siteNormOne
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hk j) (abs_nonneg _)

/-- Two phases differ by at most the difference of the angles. -/
theorem phase_sub_norm_le (s t : ℝ) : ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ ≤ |s - t| := by
  have h : Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, mul_comm Complex.I (t : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- For `d ≥ 1` and `0 < Im z ≤ 1` the first moment of the squared column of the resolvent is at most `16 d /
(Im z)³`. -/
theorem column_moment (hd : 0 < d) (g : ℝ) (ω : Disorder d) {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) :
    (Summable fun x : Site d => siteNormOne x * ‖green (hamiltonian g ω) z x 0‖ ^ 2) ∧
      ∑' x : Site d, siteNormOne x * ‖green (hamiltonian g ω) z x 0‖ ^ 2 ≤ 16 * d / z.im ^ 3 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hs, hb, -⟩ := prop_3_4_2_decay hd g ω z hz 0
  have hmin : min 1 (z.im / (8 * d)) = z.im / (8 * d) := by
    refine min_eq_right ?_
    rw [div_le_one (by positivity)]
    linarith
  rw [hmin] at hs hb
  set c : ℝ := 2 * (z.im / (8 * d)) with hc
  have hc0 : 0 < c := by positivity
  have hle (x : Site d) : siteNormOne x * ‖green (hamiltonian g ω) z x 0‖ ^ 2 ≤
      c⁻¹ * (Real.exp (c * siteNormOne x) * ‖green (hamiltonian g ω) z x 0‖ ^ 2) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← div_eq_inv_mul, le_div_iff₀ hc0]
    linarith [Real.add_one_le_exp (c * siteNormOne x), mul_comm c (siteNormOne x)]
  have hsum : Summable fun x : Site d => siteNormOne x * ‖green (hamiltonian g ω) z x 0‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (siteNormOne_nonneg x) (by positivity)) hle (hs.mul_left _)
  refine ⟨hsum, (hsum.tsum_le_tsum hle (hs.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_of_eq ?_)
  rw [hc]
  field_simp
  norm_num

/-- The change of the phase sum of a row when the frequency changes by at most `δ` in each coordinate. -/
theorem row_phase_change (hd : 0 < d) (g : ℝ) (ω : Disorder d) {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1)
    {k k' : Vec d} {δ : ℝ} (hδ : 0 ≤ δ) (hk : ∀ j, |k' j - k j| ≤ δ) :
    ‖∑' x : Site d, Complex.exp (Complex.I * (dotSite k x : ℂ)) * ((‖green (hamiltonian g ω) z 0 x‖ ^ 2 : ℝ) : ℂ) -
      ∑' x : Site d, Complex.exp (Complex.I * (dotSite k' x : ℂ)) * ((‖green (hamiltonian g ω) z x 0‖ ^ 2 : ℝ) : ℂ)‖ ≤
      δ * (16 * d / z.im ^ 3) := by
  obtain ⟨hs, hb⟩ := column_moment hd g ω hz hz1
  have hcol : Summable fun x : Site d => ‖green (hamiltonian g ω) z x 0‖ ^ 2 :=
    summable_sq (resolventOp (hamiltonian g ω) z (delta 0))
  have hphase (κ : Vec d) : Summable fun x : Site d =>
      Complex.exp (Complex.I * (dotSite κ x : ℂ)) * ((‖green (hamiltonian g ω) z x 0‖ ^ 2 : ℝ) : ℂ) := by
    refine Summable.of_norm_bounded hcol fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (norm_phase_le κ x)
  simp_rw [green_symm g ω z hz.ne' 0]
  rw [← (hphase k).tsum_sub (hphase k')]
  refine (tsum_of_norm_bounded (hs.mul_left δ).hasSum fun x => ?_).trans ?_
  · rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (phase_sub_norm_le _ _).trans ?_
    rw [abs_sub_comm]
    exact dotSite_sub_abs_le hk x
  · rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hb hδ

end AndersonDiffusion.Walk
