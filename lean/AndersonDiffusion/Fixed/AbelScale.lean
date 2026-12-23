-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements
public import AndersonDiffusion.Proofs.Averaged

/-!
# Abel averages at nearby rates

At a rate between `s` and `4s` the Abel average of the position law is at most four times the one at
the rate `s`. So the limit (1.8) for all small `η` follows from the values `η = u/4^m`, for which
`energy_mean` proves the limit (5.1).
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

private lemma abel_kernel_scale (scale rate time : ℝ)
    (hscale : 0 < scale) (hlower : scale ≤ rate) (hupper : rate ≤ 4 * scale)
    (htime : 0 ≤ time) :
    2 * rate * Real.exp (-(2 * rate * time)) ≤
      4 * (2 * scale * Real.exp (-(2 * scale * time))) := by
  have hrate : 0 ≤ rate := le_trans hscale.le hlower
  have hexponent : -(2 * rate * time) ≤ -(2 * scale * time) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlower) htime]
  have hexponential :
      Real.exp (-(2 * rate * time)) ≤ Real.exp (-(2 * scale * time)) :=
    Real.exp_le_exp.mpr hexponent
  calc
    2 * rate * Real.exp (-(2 * rate * time)) ≤
        2 * rate * Real.exp (-(2 * scale * time)) :=
      mul_le_mul_of_nonneg_left hexponential (by positivity)
    _ ≤ (4 * (2 * scale)) * Real.exp (-(2 * scale * time)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    _ = 4 * (2 * scale * Real.exp (-(2 * scale * time))) := by ring

private lemma abel_integral_scale (law : ℝ → ℝ) (scale rate : ℝ)
    (hscale : 0 < scale) (hlower : scale ≤ rate) (hupper : rate ≤ 4 * scale)
    (hlaw : ∀ time ∈ Set.Ioi (0 : ℝ), 0 ≤ law time)
    (hscale_integrable :
      IntegrableOn (fun time => Real.exp (-(2 * scale * time)) * law time)
        (Set.Ioi (0 : ℝ)))
    (hrate_integrable :
      IntegrableOn (fun time => Real.exp (-(2 * rate * time)) * law time)
        (Set.Ioi (0 : ℝ))) :
    2 * rate * (∫ time in Set.Ioi (0 : ℝ),
        Real.exp (-(2 * rate * time)) * law time) ≤
      4 * (2 * scale * (∫ time in Set.Ioi (0 : ℝ),
        Real.exp (-(2 * scale * time)) * law time)) := by
  calc
    2 * rate * (∫ time in Set.Ioi (0 : ℝ),
        Real.exp (-(2 * rate * time)) * law time) =
        ∫ time in Set.Ioi (0 : ℝ),
          2 * rate * (Real.exp (-(2 * rate * time)) * law time) := by
      rw [integral_const_mul]
    _ ≤ ∫ time in Set.Ioi (0 : ℝ),
        4 * (2 * scale * (Real.exp (-(2 * scale * time)) * law time)) := by
      apply integral_mono_ae
        (hrate_integrable.const_mul (2 * rate))
        ((hscale_integrable.const_mul (2 * scale)).const_mul 4)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with time htime
      have hkernel :=
        abel_kernel_scale scale rate time hscale hlower hupper htime.le
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hkernel (hlaw time htime)
    _ = 4 * (2 * scale * (∫ time in Set.Ioi (0 : ℝ),
        Real.exp (-(2 * scale * time)) * law time)) := by
      rw [integral_const_mul, integral_const_mul]

private lemma abel_analytic_inputs (coupling : ℝ) (testFunction : ℝ → ℂ)
    (htestFunction : IsTestFunction testFunction)
    (hmass_positive : 0 < avgMass d coupling testFunction)
    (rate : ℝ) (hrate_positive : 0 < rate) :
    (∀ position : Site d,
      IntegrableOn
        (fun time => Real.exp (-(2 * rate * time)) *
          avgLaw coupling testFunction time position)
        (Set.Ioi (0 : ℝ))) ∧
      Summable (abelLaw (d := d) coupling testFunction rate) := by
  have hcontinuous : Continuous testFunction := by
    first
    | exact htestFunction.1.continuous
    | exact htestFunction.continuous
    | exact htestFunction.1
    | exact htestFunction.1.1.continuous
  constructor
  · intro position
    exact convergence_abel_integrable coupling hcontinuous rate hrate_positive position
  · simpa only [one_mul] using
      (convergence_abel_char coupling hcontinuous rate hrate_positive
        (fun _ : Site d => (1 : ℝ)) (fun _ => by simp)).summable

/-- For a test function `F` with positive averaged mass and `s > 0`: the Abel average at a rate in `[s, 4s]` is at most
four times the one at the rate `s`. -/
theorem abel_scale (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F) (hmass : 0 < avgMass d g F)
    (s η : ℝ) (hs : 0 < s) (h₁ : s ≤ η) (h₂ : η ≤ 4 * s) (D : Set (Site d)) :
    siteMass (abelLaw (d := d) g F η) D ≤ 4 * siteMass (abelLaw (d := d) g F s) D := by
  classical
  have hrate_positive : 0 < η := lt_of_lt_of_le hs h₁
  obtain ⟨hscale_integrable, hscale_summable⟩ :=
    abel_analytic_inputs g F hF hmass s hs
  obtain ⟨hrate_integrable, hrate_summable⟩ :=
    abel_analytic_inputs g F hF hmass η hrate_positive
  have hpointwise (position : Site d) :
      abelLaw g F η position ≤ 4 * abelLaw g F s position := by
    simpa only [abelLaw] using
      (abel_integral_scale (fun time => avgLaw g F time position) s η hs h₁ h₂
        (fun time _ => Averaged.avgLaw_nonneg hmass time position)
        (hscale_integrable position) (hrate_integrable position))
  unfold siteMass
  calc
    (∑' position, D.indicator (abelLaw g F η) position) ≤
        ∑' position, 4 * D.indicator (abelLaw g F s) position := by
      refine Summable.tsum_le_tsum ?_ (hrate_summable.indicator D)
        ((hscale_summable.indicator D).mul_left 4)
      intro position
      by_cases hposition : position ∈ D
      · simpa only [Set.indicator_of_mem hposition] using hpointwise position
      · simpa only [Set.indicator_of_notMem hposition, mul_zero] using
          (le_refl (0 : ℝ))
    _ = 4 * ∑' position, D.indicator (abelLaw g F s) position := by
      rw [tsum_mul_left]

end AndersonDiffusion.Fixed
