-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Steps
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The heat profile and its Laplace transform

`profile` is the function `Y_∞(τ) = ∫ |F|² ρ₀ exp(-D₀|ξ|²τ) dE` in the proof of Theorem 1.1. It is
continuous, and its normalized Laplace transform is the integral of
`|F|² ρ₀ / (1 + D₀|ξ|²/α)`, as in Step 1 of that proof.
-/

@[expose] public section

namespace AndersonDiffusion.HeatProfile

open MeasureTheory Filter Topology

/-- The mixture `∫ |F|² ρ₀ exp(-D₀|ξ|²τ) dE` over the energies of the band. -/
noncomputable def profile (d : ℕ) (e₂ : ℝ) (F : ℝ → ℂ) (ξ : Vec d) (τ : ℝ) : ℝ :=
  ∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E * Real.exp (-(drude d E * ‖ξ‖ ^ 2 * τ))

variable {d : ℕ} {e₂ : ℝ} {F : ℝ → ℂ}

private theorem measurableSet_band : MeasurableSet (band d e₂) := by
  unfold band
  split <;> exact measurableSet_Ioo

private theorem integrableOn_band {f : ℝ → ℝ} (hf : ContinuousOn f (closure (band d e₂))) :
    IntegrableOn f (band d e₂) := by
  have hb : Bornology.IsBounded (band d e₂) := by
    unfold band
    split <;> exact Metric.isBounded_Ioo _ _
  exact (hf.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

private theorem continuousOn_rho0 (hshell : ShellRegularity d e₂) :
    ContinuousOn (rho0 d) (closure (band d e₂)) := by
  obtain ⟨U, _, hU, _, hr, hρ, _⟩ := hshell
  have hi := Complex.continuous_im.comp_continuousOn (hr.mono hU)
  refine (hi.div_const Real.pi).congr fun E hE => ?_
  change rho0 d E = (rFree d E).im / Real.pi
  rw [(hρ E (hU hE)).1, mul_div_cancel_left₀ _ Real.pi_ne_zero]

private theorem continuousOn_rate (hshell : ShellRegularity d e₂) (ξ : Vec d) :
    ContinuousOn (fun E => drude d E * ‖ξ‖ ^ 2) (closure (band d e₂)) := by
  obtain ⟨U, _, hU, _, _, _, hD, _⟩ := hshell
  exact (hD.mono hU).mul continuousOn_const

private theorem rate_nonneg (hshell : ShellRegularity d e₂) (ξ : Vec d)
    {E : ℝ} (hE : E ∈ closure (band d e₂)) : 0 ≤ drude d E * ‖ξ‖ ^ 2 := by
  obtain ⟨U, _, hU, _, _, _, _, hD, _⟩ := hshell
  exact mul_nonneg (hD E (hU hE)).le (sq_nonneg _)

private theorem weight_nonneg (hshell : ShellRegularity d e₂) (F : ℝ → ℂ)
    {E : ℝ} (hE : E ∈ band d e₂) : 0 ≤ ‖F E‖ ^ 2 * rho0 d E := by
  obtain ⟨U, _, hU, _, _, hρ, _⟩ := hshell
  exact mul_nonneg (sq_nonneg _) (hρ E (hU (subset_closure hE))).2.le

private theorem continuousOn_weight (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F) :
    ContinuousOn (fun E => ‖F E‖ ^ 2 * rho0 d E) (closure (band d e₂)) :=
  (hF.smooth.continuous.norm.pow 2).continuousOn.mul (continuousOn_rho0 hshell)

theorem integrableOn_mass (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F) :
    IntegrableOn (fun E => ‖F E‖ ^ 2 * rho0 d E) (band d e₂) :=
  integrableOn_band (continuousOn_weight hshell hF)

theorem integrableOn_profile_integrand (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (ξ : Vec d) (τ : ℝ) :
    IntegrableOn (fun E => ‖F E‖ ^ 2 * rho0 d E * Real.exp (-(drude d E * ‖ξ‖ ^ 2 * τ)))
      (band d e₂) :=
  integrableOn_band <| (continuousOn_weight hshell hF).mul
    ((continuousOn_rate hshell ξ).mul continuousOn_const).neg.rexp

theorem profile_zero (d : ℕ) (e₂ : ℝ) (F : ℝ → ℂ) (ξ : Vec d) :
    profile d e₂ F ξ 0 = ∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E := by
  simp [profile]

theorem profile_nonneg (hshell : ShellRegularity d e₂) (F : ℝ → ℂ) (ξ : Vec d) (τ : ℝ) :
    0 ≤ profile d e₂ F ξ τ :=
  setIntegral_nonneg measurableSet_band fun _ hE =>
    mul_nonneg (weight_nonneg hshell F hE) (Real.exp_pos _).le

private theorem kernel_antitone (hshell : ShellRegularity d e₂) (F : ℝ → ℂ) (ξ : Vec d)
    {E : ℝ} (hE : E ∈ band d e₂) :
    Antitone (fun τ : ℝ => ‖F E‖ ^ 2 * rho0 d E * Real.exp (-(drude d E * ‖ξ‖ ^ 2 * τ))) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h
      (rate_nonneg hshell ξ (subset_closure hE))))) (weight_nonneg hshell F hE)

theorem antitone_profile (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F) (ξ : Vec d) :
    Antitone (profile d e₂ F ξ) :=
  fun s t h => setIntegral_mono_on (integrableOn_profile_integrand hshell hF ξ t)
    (integrableOn_profile_integrand hshell hF ξ s) measurableSet_band
    fun _ hE => kernel_antitone hshell F ξ hE h

theorem profile_le_profile_zero (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (ξ : Vec d) {τ : ℝ} (hτ : 0 ≤ τ) : profile d e₂ F ξ τ ≤ profile d e₂ F ξ 0 :=
  antitone_profile hshell hF ξ hτ

/-- The profile is continuous in the time. -/
theorem continuous_profile (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F) (ξ : Vec d) :
    Continuous (profile d e₂ F ξ) := by
  rw [continuous_iff_continuousAt]
  intro t
  unfold profile
  refine continuousAt_of_dominated
    (.of_forall fun τ => (integrableOn_profile_integrand hshell hF ξ τ).aestronglyMeasurable)
    ?_ (integrableOn_profile_integrand hshell hF ξ (t - 1)) ?_
  · filter_upwards [le_mem_nhds (sub_lt_self t zero_lt_one)] with τ hτ
    filter_upwards [ae_restrict_mem measurableSet_band] with E hE
    rw [Real.norm_of_nonneg (mul_nonneg (weight_nonneg hshell F hE) (Real.exp_pos _).le)]
    exact kernel_antitone hshell F ξ hE hτ
  · exact .of_forall fun E => by fun_prop

/-! ## Integration in time -/

/-- With the regularity of the energy shells, for a filter `F` and `α > 0`: the integrand of the Laplace
transform is integrable jointly in time and energy. -/
private theorem integrable_kernel (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (ξ : Vec d) {α : ℝ} (hα : 0 < α) :
    Integrable (Function.uncurry fun (τ E : ℝ) => Real.exp (-(α * τ)) *
      (‖F E‖ ^ 2 * rho0 d E * Real.exp (-(drude d E * ‖ξ‖ ^ 2 * τ))))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (band d e₂))) := by
  have ht : IntegrableOn (fun τ : ℝ => Real.exp (-(α * τ))) (Set.Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0
  refine (Integrable.mul_prod ht (integrableOn_mass hshell hF)).mono' ?_ ?_
  · rw [Measure.prod_restrict]
    have hmap : Set.MapsTo Prod.snd (Set.Ioi (0 : ℝ) ×ˢ band d e₂) (closure (band d e₂)) :=
      fun _ hx => subset_closure hx.2
    have hw := (continuousOn_weight hshell hF).comp' continuous_snd.continuousOn hmap
    have hr := (continuousOn_rate hshell ξ).comp' continuous_snd.continuousOn hmap
    exact (((continuousOn_const.mul continuous_fst.continuousOn).neg.rexp).mul
      (hw.mul (hr.mul continuous_fst.continuousOn).neg.rexp)).aestronglyMeasurable
        (measurableSet_Ioi.prod measurableSet_band)
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_band)] with p hp
    have hw := weight_nonneg hshell F hp.2
    have ht' : 0 ≤ p.1 := le_of_lt hp.1
    have hle := kernel_antitone hshell F ξ hp.2 ht'
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at hle
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hw (Real.exp_pos _).le))]
    exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

theorem integrableOn_laplace_profile (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (ξ : Vec d) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun τ => Real.exp (-(α * τ)) * profile d e₂ F ξ τ) (Set.Ioi 0) := by
  simpa only [IntegrableOn, profile, Function.uncurry_apply_pair, integral_const_mul] using
    (integrable_kernel hshell hF ξ hα).integral_prod_left

private theorem laplace_exp (w r α : ℝ) (hr : 0 ≤ r) (hα : 0 < α) :
    α * (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(α * τ)) * (w * Real.exp (-(r * τ)))) =
      w / (1 + r / α) := by
  have hsum : 0 < α + r := add_pos_of_pos_of_nonneg hα hr
  have heq (τ : ℝ) : Real.exp (-(α * τ)) * (w * Real.exp (-(r * τ))) =
      w * Real.exp (-(α + r) * τ) := by
    rw [mul_left_comm, ← Real.exp_add, neg_mul, add_mul, neg_add]
  simp_rw [heq]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hsum), mul_zero,
    Real.exp_zero, neg_div_neg_eq]
  field_simp

/-- With the regularity of the energy shells, for a filter `F` and `α > 0`: `α` times the Laplace transform of
the profile at `α` is the integral of `|F|² ρ₀ / (1 + D₀|ξ|²/α)`. -/
theorem laplace_profile (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (ξ : Vec d) {α : ℝ} (hα : 0 < α) :
    α * (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(α * τ)) * profile d e₂ F ξ τ) =
      ∫ E in band d e₂, ‖F E‖ ^ 2 * (rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α)) := by
  have hswap := integral_integral_swap (integrable_kernel hshell hF ξ hα)
  simp only [integral_const_mul] at hswap
  unfold profile
  rw [hswap, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_band fun E hE => ?_
  rw [laplace_exp _ _ _ (rate_nonneg hshell ξ (subset_closure hE)) hα, mul_div_assoc]

/-! ## Large Laplace parameter -/

theorem integrableOn_laplace_integrand (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (ξ : Vec d) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun E => ‖F E‖ ^ 2 * (rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α)))
      (band d e₂) := by
  simp_rw [← mul_div_assoc]
  refine integrableOn_band ((continuousOn_weight hshell hF).div
    (continuousOn_const.add ((continuousOn_rate hshell ξ).div_const α)) ?_)
  intro E hE
  exact (add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (rate_nonneg hshell ξ hE) hα.le)).ne'

/-- As `α → ∞`, the integral of `|F|² ρ₀ / (1 + D₀|ξ|²/α)` tends to the integral of `|F|² ρ₀`. -/
theorem tendsto_laplace_integral (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (ξ : Vec d) :
    Tendsto (fun α : ℝ => ∫ E in band d e₂,
      ‖F E‖ ^ 2 * (rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α))) atTop
      (𝓝 (∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun E => ‖F E‖ ^ 2 * rho0 d E) ?_ ?_ (integrableOn_mass hshell hF) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    exact (integrableOn_laplace_integrand hshell hF ξ hα).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    filter_upwards [ae_restrict_mem measurableSet_band] with E hE
    have hw := weight_nonneg hshell F hE
    have hden : 1 ≤ 1 + drude d E * ‖ξ‖ ^ 2 / α :=
      le_add_of_nonneg_right (div_nonneg (rate_nonneg hshell ξ (subset_closure hE)) hα.le)
    rw [← mul_div_assoc, Real.norm_of_nonneg (div_nonneg hw (zero_le_one.trans hden))]
    exact div_le_self hw hden
  · filter_upwards with E
    have hden : Tendsto (fun α : ℝ => 1 + drude d E * ‖ξ‖ ^ 2 / α) atTop (𝓝 1) := by
      simpa only [id_eq, add_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id.const_div_atTop (drude d E * ‖ξ‖ ^ 2))
    simpa only [Pi.div_apply, div_one] using
      ((tendsto_const_nhds (x := rho0 d E)).div hden one_ne_zero).const_mul (‖F E‖ ^ 2)

end AndersonDiffusion.HeatProfile
