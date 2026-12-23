-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.RowTorus

/-!
# The mean over a good event

A bounded error is small in the mean if it is small on a good event up to the square root of a loss
with a small mean. This is the step from one potential to the mean over the disorder in the proof of
Proposition 3.4(2).
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open MeasureTheory
open OAI.Anderson (Torus TorusConfiguration sideLength torusLaw)

/-- The mean of a function with values in `[0, M]` which is at most `C (√(ε + θ) + ε + θ) + ε` on a good event. -/
theorem good_event {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Good : Set Ω}
    (hG : MeasurableSet Good) {f θ : Ω → ℝ} {C ε M δ : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hf : Measurable f)
    (hf0 : ∀ ω, 0 ≤ f ω) (hfM : ∀ ω, f ω ≤ M) (hM : 0 ≤ M) (hθ : IntegrableOn θ Good μ) (hθ0 : ∀ ω, 0 ≤ θ ω)
    (hθε : ∫ ω in Good, θ ω ∂μ ≤ ε) (hbad : μ.real Goodᶜ ≤ δ)
    (hgood : ∀ᵐ ω ∂μ, ω ∈ Good → f ω ≤ C * (√(ε + θ ω) + ε + θ ω) + ε) :
    ∫ ω, f ω ∂μ ≤ C * (√(2 * ε) + 2 * ε) + ε + M * δ := by
  have hfi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hf0 ω)]; exact hfM ω)
  set s : ℝ := √(2 * ε) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s * s = 2 * ε := Real.mul_self_sqrt (by positivity)
  have hroot (ω : Ω) : √(ε + θ ω) ≤ (ε + θ ω) / (2 * s) + s / 2 := by
    have h0 : 0 ≤ ε + θ ω := add_nonneg hε.le (hθ0 ω)
    have hsq := Real.mul_self_sqrt h0
    have he : (ε + θ ω) / (2 * s) + s / 2 = (√(ε + θ ω) * √(ε + θ ω) + s * s) / (2 * s) := by
      rw [hsq]
      field_simp
    rw [he, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (√(ε + θ ω) - s)]
  have hγ1 : μ.real Good ≤ 1 := measureReal_le_one
  have hγ0 : 0 ≤ μ.real Good := measureReal_nonneg
  have hθI : 0 ≤ ∫ ω in Good, θ ω ∂μ := integral_nonneg hθ0
  have h1 : ∫ ω in Good, f ω ∂μ ≤ C * (s + 2 * ε) + ε := by
    have hlin : IntegrableOn (fun ω => C * (1 / (2 * s) + 1) * θ ω + (C * (ε / (2 * s) + s / 2 + ε) + ε)) Good μ :=
      (hθ.const_mul _).add (integrable_const _)
    have hle : ∫ ω in Good, f ω ∂μ ≤
        ∫ ω in Good, (C * (1 / (2 * s) + 1) * θ ω + (C * (ε / (2 * s) + s / 2 + ε) + ε)) ∂μ := by
      refine integral_mono_ae hfi.integrableOn hlin ?_
      filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hG] with ω hω hmem
      refine (hω hmem).trans ?_
      have h := mul_le_mul_of_nonneg_left (hroot ω) hC
      have he : C * ((ε + θ ω) / (2 * s) + s / 2) + C * (ε + θ ω) + ε =
          C * (1 / (2 * s) + 1) * θ ω + (C * (ε / (2 * s) + s / 2 + ε) + ε) := by ring
      rw [← he]
      linarith
    refine hle.trans ?_
    rw [integral_add (hθ.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul, measureReal_restrict_apply_univ]
    have hk0 : 0 ≤ C * (1 / (2 * s) + 1) := by positivity
    have hk1 : 0 ≤ C * (ε / (2 * s) + s / 2 + ε) + ε := by positivity
    have e1 := mul_le_mul_of_nonneg_left hθε hk0
    have e2 := mul_le_mul_of_nonneg_right hγ1 hk1
    have e3 : ε / (2 * s) = s / 4 := by
      rw [div_eq_iff (by positivity)]
      nlinarith
    have e4 : C * (1 / (2 * s) + 1) * ε = C * (ε / (2 * s) + ε) := by ring
    rw [e4, e3] at e1
    rw [e3] at e2 ⊢
    nlinarith
  have h2 : ∫ ω in Goodᶜ, f ω ∂μ ≤ M * δ := by
    have hle : ∫ ω in Goodᶜ, f ω ∂μ ≤ ∫ _ω in Goodᶜ, M ∂μ :=
      integral_mono hfi.integrableOn (integrable_const _) hfM
    refine hle.trans ?_
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, mul_comm]
    exact mul_le_mul_of_nonneg_left hbad hM
  rw [← integral_add_compl hG hfi]
  linarith

variable {d m : ℕ}

/-- The number of the inactive sites with their spectral weight is not negative. -/
theorem loss_nonneg (g E : ℝ) {t : ℝ} (ht : 0 < t) (V : TorusConfiguration d m) (T : Finset (Torus d m)) :
    0 ≤ ((Tᶜ).card : ℝ) + Fixed.lossSum (shiftedPotential g E V) t T :=
  add_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun i _ => trueGreen_im_nonneg g E (w := (t : ℂ) * Complex.I) (by simpa using ht) V i)

/-- The number of the inactive sites with their spectral weight is integrable on the good event. -/
theorem loss_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {Good : Set Ω}
    (hG : MeasurableSet Good) (g E : ℝ) {t : ℝ} (ht : 0 < t) {V : Ω → TorusConfiguration d m} (hV : Measurable V)
    {A : Ω → Finset (Torus d m)} (hA : ∀ i, MeasurableSet {ω | ω ∈ Good ∧ i ∈ A ω}) :
    IntegrableOn (fun ω => (((A ω)ᶜ).card : ℝ) + Fixed.lossSum (shiftedPotential g E (V ω)) t (A ω)) Good μ := by
  classical
  have him : 0 < ((t : ℂ) * Complex.I).im := by simpa using ht
  let F : Torus d m → Ω → ℝ := fun i ω => 1 + (trueGreen (shiftedPotential g E (V ω)) ((t : ℂ) * Complex.I) i i).im
  have hF (i : Torus d m) : Measurable (F i) :=
    (Complex.measurable_im.comp ((trueGreen_measurable g E _ i i).comp hV)).const_add 1
  have hsum : Integrable (fun ω => ∑ i, {ω | ω ∈ Good ∧ i ∈ A ω}ᶜ.indicator (F i) ω) (μ.restrict Good) := by
    refine integrable_finsetSum _ fun i _ => ?_
    refine Integrable.of_bound ((hF i).indicator (hA i).compl).aestronglyMeasurable
      (1 + ((t : ℂ) * Complex.I).im⁻¹) (Filter.Eventually.of_forall fun ω => ?_)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_of_nonneg (add_nonneg zero_le_one (trueGreen_im_nonneg g E him (V ω) i))]
    exact add_le_add_right (trueGreen_im_le g E him (V ω) i) 1
  refine hsum.congr ?_
  filter_upwards [ae_restrict_mem hG] with ω hω
  have hcard : (((A ω)ᶜ).card : ℝ) + Fixed.lossSum (shiftedPotential g E (V ω)) t (A ω) = ∑ i ∈ (A ω)ᶜ, F i ω := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hcard, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ A ω)]
  have h0 : ∑ i with i ∈ A ω, {ω | ω ∈ Good ∧ i ∈ A ω}ᶜ.indicator (F i) ω = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    refine Set.indicator_of_notMem ?_ _
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    exact ⟨hω, (Finset.mem_filter.1 hi).2⟩
  rw [h0, zero_add]
  refine Finset.sum_congr ?_ fun i hi => ?_
  · ext i
    simp
  · refine Set.indicator_of_mem ?_ _
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and]
    exact fun _ => (Finset.mem_compl.1 hi)

end AndersonDiffusion.Walk
