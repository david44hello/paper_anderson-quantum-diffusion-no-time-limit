-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Bridge.Spectrum
public import AndersonDiffusion.Bridge.TorusLattice
public import AndersonDiffusion.Fixed.Excess
public import AndersonDiffusion.Proofs.Random

/-!
# The imaginary part of the resolvent at the origin of the lattice

`latticeIm g E t` is `Im G(E + it)₀₀`, the Poisson integral of the spectral measure of `e₀`. Its
energy integral is at most `π`. Where the spectrum is purely absolutely continuous, the part above a
high level is small in the mean, which is the uniform integrability in the proof of Lemma 5.2.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Fixed

open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-- `Im G(E + it)₀₀` on the lattice. -/
noncomputable def latticeIm (g E t : ℝ) (ω : Disorder d) : ℝ :=
  (green (hamiltonian g ω) (E + t * Complex.I) 0 0).im

theorem height (E t : ℝ) : ((E : ℂ) + t * Complex.I).im = t := by simp

/-- The Ward identity on the lattice. -/
theorem latticeIm_eq (g E : ℝ) {t : ℝ} (ht : 0 < t) (ω : Disorder d) :
    latticeIm g E t ω = t * ∑' x, ‖green (hamiltonian g ω) (E + t * Complex.I) x 0‖ ^ 2 := by
  have h := AndersonAC.SolS9.resolvent_ward (hamiltonian g ω) (hamiltonian_isSelfAdjoint g ω)
    ((E : ℂ) + t * Complex.I) (by rw [height]; exact ht) (delta 0)
  rw [height] at h
  change (⟪delta 0, resolventOp (hamiltonian g ω) (E + t * Complex.I) (delta 0)⟫_ℂ).im =
    t * ‖resolventOp (hamiltonian g ω) (E + t * Complex.I) (delta 0)‖ ^ 2 at h
  rw [inner_delta_left, norm_sq_eq_tsum] at h
  exact h

theorem latticeIm_nonneg (g E : ℝ) {t : ℝ} (ht : 0 < t) (ω : Disorder d) : 0 ≤ latticeIm g E t ω := by
  rw [latticeIm_eq g E ht]
  exact mul_nonneg ht.le (tsum_nonneg fun _ => by positivity)

theorem latticeIm_le (g E : ℝ) {t : ℝ} (ht : 0 < t) (ω : Disorder d) : latticeIm g E t ω ≤ t⁻¹ := by
  have hz : ((E : ℂ) + t * Complex.I).im ≠ 0 := by rw [height]; exact ht.ne'
  have h := norm_resolventOp_le (hamiltonian_isSelfAdjoint g ω) hz
  rw [height, abs_of_pos ht] at h
  refine (Complex.im_le_norm _).trans ((norm_apply_le _ 0).trans ?_)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_delta, mul_one]
  exact h

/-- The spectral measure of `e₀`. -/
noncomputable def spectralAt (g : ℝ) (ω : Disorder d) : Measure ℝ :=
  (AndersonAC.Blueprint.Packages.spectral d (hamiltonian g ω)
    (hamiltonian_isSelfAdjoint g ω)).some.spectral.vectorMeasure (delta 0)

instance (g : ℝ) (ω : Disorder d) : IsFiniteMeasure (spectralAt g ω) :=
  (AndersonAC.Blueprint.Packages.spectral d (hamiltonian g ω)
    (hamiltonian_isSelfAdjoint g ω)).some.spectral.finite_vectorMeasure (delta 0)

theorem spectralAt_mass (g : ℝ) (ω : Disorder d) : (spectralAt g ω).real univ = 1 := by
  have h := (AndersonAC.Blueprint.Packages.spectral d (hamiltonian g ω)
    (hamiltonian_isSelfAdjoint g ω)).some.spectral.vectorMeasure_univ (delta 0)
  change spectralAt g ω univ = _ at h
  rw [Measure.real, h, norm_delta]
  norm_num

/-- `Im G(E + it)₀₀` is the Poisson integral of the spectral measure. -/
theorem latticeIm_poisson (g E : ℝ) {t : ℝ} (ht : 0 < t) (ω : Disorder d) :
    latticeIm g E t ω = ∫ x, t / ((x - E) ^ 2 + t ^ 2) ∂spectralAt g ω := by
  have h := (AndersonAC.Blueprint.Packages.spectral d (hamiltonian g ω)
    (hamiltonian_isSelfAdjoint g ω)).some.resolvent_eq (delta 0) ((E : ℂ) + t * Complex.I)
    (by rw [height]; exact ht)
  change ⟪delta 0, resolventOp (hamiltonian g ω) (E + t * Complex.I) (delta 0)⟫_ℂ =
    AndersonAC.Blueprint.borelTransform (spectralAt g ω) _ at h
  rw [inner_delta_left] at h
  have h2 := AndersonAC.Boundary.im_resolventTransform_eq_poissonTransform (spectralAt g ω) E t ht
  have h3 := AndersonAC.SolS9.borelTransform_eq_resolventTransform (spectralAt g ω) ((E : ℂ) + t * Complex.I)
  change AndersonAC.Blueprint.borelTransform (spectralAt g ω) _ = _ at h3
  rw [← h3, ← h] at h2
  exact h2

/-- On an interval of purely absolutely continuous spectrum the spectral measure is absolutely continuous. -/
theorem spectralAt_ac (g : ℝ) (ω : Disorder d) {U : Set ℝ} (hU : IsOpen U)
    (h : AndersonAC.Blueprint.ACRegion (OAI.Anderson.hamiltonian g ω) U) :
    (spectralAt g ω).restrict U ≪ volume := by
  rw [← Bridge.hamiltonian_eq] at h
  obtain ⟨-, S, hS, -⟩ := (AndersonAC.Blueprint.acRegion_iff _ hU.measurableSet).1 h
  have hu := AndersonAC.LunaBridge.vectorMeasure_unique S
    (AndersonAC.Blueprint.Packages.spectral d (hamiltonian g ω) (hamiltonian_isSelfAdjoint g ω)).some.spectral
    (delta 0)
  have := hS (delta 0)
  rw [hu] at this
  exact this

theorem latticeIm_continuous (g : ℝ) {t : ℝ} (ht : 0 < t) (ω : Disorder d) :
    Continuous fun E => latticeIm g E t ω := by
  simp_rw [latticeIm_poisson g _ ht]
  refine continuous_of_dominated (bound := fun _ => 1 / t) (fun E => ?_) (fun E => ?_)
    (integrable_const _) ?_
  · exact (AndersonAC.Boundary.measurable_poissonKernel E t).aestronglyMeasurable
  · filter_upwards with x
    have hden : 0 < (x - E) ^ 2 + t ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hden ht]
    nlinarith [sq_nonneg (x - E)]
  · filter_upwards with x
    refine Continuous.div continuous_const (by fun_prop) fun E => ?_
    positivity

theorem latticeIm_measurable_left (g E : ℝ) {t : ℝ} (ht : 0 < t) :
    Measurable fun ω : Disorder d => latticeIm g E t ω :=
  Complex.measurable_im.comp ((random_resolventOp d g (z := (E : ℂ) + t * Complex.I)
    (by rw [height]; exact ht.ne')).1.1 0 0)

theorem latticeIm_measurable (g : ℝ) {t : ℝ} (ht : 0 < t) :
    Measurable (Function.uncurry fun (E : ℝ) (ω : Disorder d) => latticeIm g E t ω) :=
  measurable_uncurry_of_continuous_of_measurable (latticeIm_continuous g ht)
    fun E => latticeIm_measurable_left g E ht

/-- Bounded measurable functions of the energy and the disorder are integrable over an energy interval. -/
theorem integrable_interval {f : ℝ → Disorder d → ℝ} (hf : Measurable (Function.uncurry f)) {C : ℝ}
    (hC : ∀ E ω, |f E ω| ≤ C) (a b : ℝ) :
    Integrable (Function.uncurry f) ((volume.restrict (Icc a b)).prod (disorder d)) :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun p => hC p.1 p.2)

theorem kernel_bound (x a b : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ E in Icc a b, t / ((x - E) ^ 2 + t ^ 2) ≤ Real.pi := by
  have h := AndersonAC.SolS9.integral_cauchyKernel x t ht
  have he : (fun E => t / ((x - E) ^ 2 + t ^ 2)) = AndersonAC.SolS9.cauchyKernel x t := by
    funext E
    unfold AndersonAC.SolS9.cauchyKernel
    rw [← neg_sub E x, neg_sq]
  have hi : Integrable (AndersonAC.SolS9.cauchyKernel x t) :=
    Integrable.of_integral_ne_zero (by rw [h]; exact Real.pi_ne_zero)
  rw [he, ← h]
  refine setIntegral_le_integral hi (Eventually.of_forall fun E => ?_)
  unfold AndersonAC.SolS9.cauchyKernel
  positivity

/-- For every potential the energy integral of `Im G₀₀` is at most `π`. -/
theorem latticeIm_energy (g a b : ℝ) {t : ℝ} (ht : 0 < t) (ω : Disorder d) :
    ∫ E in Icc a b, latticeIm g E t ω ≤ Real.pi := by
  have hm : Measurable (Function.uncurry fun E x : ℝ => t / ((x - E) ^ 2 + t ^ 2)) := by
    unfold Function.uncurry
    fun_prop
  have hi : Integrable (Function.uncurry fun E x : ℝ => t / ((x - E) ^ 2 + t ^ 2))
      ((volume.restrict (Icc a b)).prod (spectralAt g ω)) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (1 / t) (Eventually.of_forall fun p => ?_)
    have hden : 0 < (p.2 - p.1) ^ 2 + t ^ 2 := by positivity
    change ‖t / ((p.2 - p.1) ^ 2 + t ^ 2)‖ ≤ 1 / t
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hden ht]
    nlinarith [sq_nonneg (p.2 - p.1)]
  simp_rw [latticeIm_poisson g _ ht]
  rw [integral_integral_swap hi]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (integrable_const Real.pi)
    (Eventually.of_forall fun x => kernel_bound x a b ht)).trans ?_
  · exact integral_nonneg fun E => by positivity
  · rw [integral_const, spectralAt_mass, one_smul]

/-- The energy integral of the mean of `Im G₀₀` is at most `π`. -/
theorem latticeIm_mean_energy (g a b : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ E in Icc a b, ∫ ω, latticeIm g E t ω ∂disorder d ≤ Real.pi := by
  have hi := integrable_interval (d := d) (latticeIm_measurable g ht) (C := t⁻¹) (fun E ω => by
    rw [abs_of_nonneg (latticeIm_nonneg g E ht ω)]; exact latticeIm_le g E ht ω) a b
  rw [integral_integral_swap hi]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) (integrable_const Real.pi)
    (Eventually.of_forall fun ω => latticeIm_energy g a b ht ω)).trans ?_
  · exact integral_nonneg fun E => latticeIm_nonneg g E ht ω
  · simp

theorem latticeIm_mean_integrable (g a b : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun E => ∫ ω, latticeIm g E t ω ∂disorder d) (Icc a b) :=
  (integrable_interval (d := d) (latticeIm_measurable g ht) (C := t⁻¹) (fun E ω => by
    rw [abs_of_nonneg (latticeIm_nonneg g E ht ω)]; exact latticeIm_le g E ht ω) a b).integral_prod_left

theorem excess_measurable (g M : ℝ) {t : ℝ} (ht : 0 < t) :
    Measurable (Function.uncurry fun (E : ℝ) (ω : Disorder d) => max 0 (latticeIm g E t ω - M)) :=
  measurable_const.max ((latticeIm_measurable g ht).sub_const M)

theorem excess_abs_le (g E : ℝ) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t) (ω : Disorder d) :
    |max 0 (latticeIm g E t ω - M)| ≤ t⁻¹ := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (by positivity) ((sub_le_self _ hM).trans (latticeIm_le g E ht ω))

theorem excess_integrable (g a b : ℝ) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t) :
    IntegrableOn (fun E => ∫ ω, max 0 (latticeIm g E t ω - M) ∂disorder d) (Icc a b) :=
  (integrable_interval (d := d) (excess_measurable g M ht)
    (fun E ω => excess_abs_le g E hM ht ω) a b).integral_prod_left

/-- Uniform integrability of `Im G₀₀` on a compact part of an open set of purely absolutely continuous spectrum. -/
theorem excess_energy (g : ℝ) (U : Set ℝ) (hU : IsOpen U) (a b : ℝ) (hab : Icc a b ⊆ U)
    (hac : ∀ᵐ ω ∂disorder d, AndersonAC.Blueprint.ACRegion (OAI.Anderson.hamiltonian g ω) U)
    (t : ℕ → ℝ) (ht : ∀ m, 0 < t m) (hlim : Tendsto t atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M > 0, ∀ᶠ m in atTop,
      ∫ E in Icc a b, ∫ ω, max 0 (latticeIm g E (t m) ω - M) ∂disorder d ≤ δ := by
  obtain ⟨M, hM, h⟩ := excess_mean (disorder d) (spectralAt g) (fun ω => (spectralAt_mass g ω).le) U hU a b hab
    (hac.mono fun ω hω => spectralAt_ac g ω hU hω) t ht hlim (fun M m => by
      simp_rw [← latticeIm_poisson g _ (ht m)]
      exact ((excess_measurable (d := d) g M (ht m)).stronglyMeasurable.integral_prod_left
        (μ := volume.restrict (Icc a b))).measurable.aemeasurable) δ hδ
  refine ⟨M, hM, h.mono fun m hm => ?_⟩
  rw [integral_integral_swap (integrable_interval (excess_measurable g M (ht m))
    (fun E ω => excess_abs_le g E hM.le (ht m) ω) a b)]
  simp_rw [latticeIm_poisson g _ (ht m)]
  exact hm

end AndersonDiffusion.Fixed
