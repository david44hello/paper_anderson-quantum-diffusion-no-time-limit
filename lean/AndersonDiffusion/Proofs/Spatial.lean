-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Laws
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Characteristic functions of probability weights on the lattice

If one minus the characteristic function is small in a ball of frequencies, there is little mass
outside a cube, which is a form of the bound (4.5). Conversely, little mass outside a ball makes it
small at small frequencies. Section 6 uses both.
-/

@[expose] public section

namespace AndersonDiffusion.Spatial

open MeasureTheory
open scoped InnerProductSpace

variable {d : ℕ} {p : Site d → ℝ}

theorem norm_le_norm_sitePoint (x : Site d) : ‖x‖ ≤ ‖sitePoint x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => PiLp.norm_apply_le (sitePoint x) j

theorem norm_sitePoint_le (x : Site d) : ‖sitePoint x‖ ≤ d * ‖x‖ := by
  calc
    ‖sitePoint x‖ ≤ ∑ j, ‖x j‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
    _ ≤ ∑ _j : Fin d, ‖x‖ := Finset.sum_le_sum fun j _ => norm_le_pi_norm x j
    _ = d * ‖x‖ := by simp

theorem dotSite_eq_inner (k : Vec d) (x : Site d) :
    dotSite k x = ⟪k, sitePoint x⟫_ℝ := by
  simp only [dotSite, PiLp.inner_apply, Real.inner_apply, sitePoint]

/-- One minus the real part of the characteristic function of a probability law `p` on the sites. -/
noncomputable def deficit (p : Site d → ℝ) (k : Vec d) : ℝ :=
  1 - ∑' x, Real.cos (dotSite k x) * p x

theorem hasSum_deficit (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (k : Vec d) :
    HasSum (fun x => (1 - Real.cos (dotSite k x)) * p x) (deficit p k) := by
  have hcos : Summable fun x => Real.cos (dotSite k x) * p x := by
    refine hs.summable.of_norm_bounded ?_
    intro x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp x)]
    exact mul_le_of_le_one_left (hp x) (Real.abs_cos_le_one _)
  simpa only [deficit, sub_mul, one_mul] using hs.sub hcos.hasSum

theorem deficit_nonneg (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (k : Vec d) :
    0 ≤ deficit p k :=
  hasSum_le (fun x => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hp x))
    hasSum_zero (hasSum_deficit hp hs k)

theorem deficit_le_two (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (k : Vec d) :
    deficit p k ≤ 2 := by
  have h : HasSum (fun x => 2 * p x) 2 := by simpa using hs.mul_left 2
  refine hasSum_le (fun x => mul_le_mul_of_nonneg_right ?_ (hp x)) (hasSum_deficit hp hs k) h
  linarith [Real.neg_one_le_cos (dotSite k x)]

private theorem deficit_le_of_tail (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (k : Vec d)
    (D : Set (Site d)) {S : ℝ} (hS : 0 ≤ S) (hD : ∀ x ∉ D, ‖sitePoint x‖ ≤ S) :
    deficit p k ≤ (‖k‖ * S) ^ 2 + 2 * siteMass p D := by
  have h : HasSum (fun x => (‖k‖ * S) ^ 2 * p x + 2 * D.indicator p x)
      ((‖k‖ * S) ^ 2 + 2 * siteMass p D) := by
    simpa only [mul_one, siteMass] using
      (hs.mul_left ((‖k‖ * S) ^ 2)).add ((hs.summable.indicator D).hasSum.mul_left 2)
  refine hasSum_le (fun x => ?_) (hasSum_deficit hp hs k) h
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx]
    refine le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (hp x))
      (mul_le_mul_of_nonneg_right ?_ (hp x))
    linarith [Real.neg_one_le_cos (dotSite k x)]
  · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
    apply mul_le_mul_of_nonneg_right _ (hp x)
    have hb : |dotSite k x| ≤ ‖k‖ * S := by
      rw [dotSite_eq_inner]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hD x hx) (norm_nonneg _))
    have hsquare := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hS)).2 hb
    rw [sq_abs] at hsquare
    linarith [Real.one_sub_sq_div_two_le_cos (x := dotSite k x), sq_nonneg (dotSite k x)]

theorem deficit_le_sitePoint_tail (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (k : Vec d)
    {R : ℝ} (hR : 0 ≤ R) :
    deficit p k ≤ (‖k‖ * R) ^ 2 + 2 * siteMass p {x | R < ‖sitePoint x‖} :=
  deficit_le_of_tail hp hs k _ hR fun _ hx => le_of_not_gt hx

theorem deficit_le_tail (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1) (k : Vec d)
    {R : ℝ} (hR : 0 ≤ R) :
    deficit p k ≤ (‖k‖ * d * R) ^ 2 + 2 * siteMass p {x | R < ‖x‖} := by
  rw [mul_assoc]
  refine deficit_le_of_tail hp hs k _ (by positivity) fun x hx => ?_
  exact (norm_sitePoint_le x).trans (mul_le_mul_of_nonneg_left (le_of_not_gt hx) (by positivity))

/-- The average of `1 - cos(tu)` over `0 ≤ t ≤ 1` is at least `1/2` if `|u| ≥ 2`. -/
private theorem half_le_integral_one_sub_cos {u : ℝ} (hu : 2 ≤ |u|) :
    1 / 2 ≤ ∫ t in (0 : ℝ)..1, 1 - Real.cos (t * u) := by
  have hu' : 0 < |u| := lt_of_lt_of_le zero_lt_two hu
  have hsin : u⁻¹ * Real.sin u ≤ 1 / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_inv, inv_mul_eq_div, div_le_iff₀ hu']
    linarith [Real.abs_sin_le_one u]
  have hi : IntervalIntegrable (fun t => Real.cos (t * u)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    intervalIntegral.integral_comp_mul_right Real.cos (abs_pos.mp hu'), integral_cos,
    zero_mul, one_mul, Real.sin_zero, sub_zero, sub_zero, smul_eq_mul, smul_eq_mul, one_mul]
  linarith

private noncomputable def coordAverage (R : ℝ) (j : Fin d) (x : Site d) : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 - Real.cos (t * (2 / R * (x j : ℝ)))

/-- The average along one coordinate direction, summed over a finite set of sites with the weights
`p`, is at most `c`. -/
private theorem sum_coordAverage_le (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    {R c : ℝ} (hR : 0 < R) (h : ∀ k : Vec d, ‖k‖ ≤ 2 / R → deficit p k ≤ c)
    (s : Finset (Site d)) (j : Fin d) :
    ∑ x ∈ s, coordAverage R j x * p x ≤ c := by
  let f (x : Site d) (t : ℝ) := (1 - Real.cos (t * (2 / R * (x j : ℝ)))) * p x
  have hf (x : Site d) : Continuous (f x) := by unfold f; fun_prop
  calc
    ∑ x ∈ s, coordAverage R j x * p x = ∫ t in (0 : ℝ)..1, ∑ x ∈ s, f x t := by
      rw [intervalIntegral.integral_finsetSum (f := f) (fun x _ => (hf x).intervalIntegrable _ _)]
      simp only [f, coordAverage, intervalIntegral.integral_mul_const]
    _ ≤ ∫ _t in (0 : ℝ)..1, c := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_finsetSum s fun x _ => hf x).intervalIntegrable _ _)
        intervalIntegrable_const ?_
      intro t ht
      let k := EuclideanSpace.single j (t * (2 / R))
      have hk : ‖k‖ ≤ 2 / R := by
        have ht0 : 0 ≤ t := ht.1
        rw [show k = PiLp.single 2 j (t * (2 / R)) from rfl, PiLp.norm_single,
          Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (by positivity) ht.2
      refine le_trans ?_ (h k hk)
      have hsum := sum_le_hasSum s (fun x _ =>
        mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hp x)) (hasSum_deficit hp hs k)
      simpa [f, k, dotSite_eq_inner, EuclideanSpace.inner_single_left, sitePoint, mul_assoc] using hsum
    _ = c := by simp

/-- For a probability law on the sites and `R > 0`: if one minus the real part of the characteristic function
is at most `c` for `|k| ≤ 2/R`, then the mass outside the cube `|x|_∞ ≤ R` is at most `2dc`. -/
theorem tail_le_of_deficit_le (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    {R : ℝ} (hR : 0 < R) (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k : Vec d, ‖k‖ ≤ 2 / R → deficit p k ≤ c) :
    siteMass p {x | R < ‖x‖} ≤ 2 * d * c := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hnonneg (x : Site d) (j : Fin d) : 0 ≤ coordAverage R j x * p x := by
    apply mul_nonneg _ (hp x)
    exact intervalIntegral.integral_nonneg_of_forall zero_le_one
      (fun _ => sub_nonneg.mpr (Real.cos_le_one _))
  unfold siteMass
  refine tsum_le_of_sum_le' (by positivity) fun s => ?_
  calc
    ∑ x ∈ s, {x : Site d | R < ‖x‖}.indicator p x ≤
        ∑ x ∈ s, 2 * ∑ j, coordAverage R j x * p x := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : R < ‖x‖
      · rw [Set.indicator_of_mem (show x ∈ {x : Site d | R < ‖x‖} from hx)]
        obtain ⟨j, hj⟩ := not_forall.mp (mt (pi_norm_le_iff_of_nonempty x).2 hx.not_ge)
        have hj' : R < |(x j : ℝ)| := lt_of_not_ge hj
        have hu : 2 ≤ |2 / R * (x j : ℝ)| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / R)]
          exact (div_mul_cancel₀ 2 hR.ne').symm.le.trans
            (mul_le_mul_of_nonneg_left hj'.le (by positivity))
        have havg : 1 / 2 ≤ coordAverage R j x := half_le_integral_one_sub_cos hu
        have hsum := Finset.single_le_sum (s := Finset.univ) (fun i _ => hnonneg x i)
          (Finset.mem_univ j)
        linarith [mul_le_mul_of_nonneg_right havg (hp x)]
      · rw [Set.indicator_of_notMem (show x ∉ {x : Site d | R < ‖x‖} from hx)]
        exact mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ => hnonneg x j)
    _ = 2 * ∑ j, ∑ x ∈ s, coordAverage R j x * p x := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 2 * ∑ _j : Fin d, c := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => sum_coordAverage_le hp hs hR h s j) zero_le_two
    _ = 2 * d * c := by simp [mul_assoc]

end AndersonDiffusion.Spatial
