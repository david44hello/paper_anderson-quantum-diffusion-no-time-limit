-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.PhaseGap
public import AndersonDiffusion.Proofs.HeatProfile

/-!
# The Laplace average of the mean phase gap

The Laplace limits (4.4) at the frequencies `0` and `ξ` give the limit of the Laplace average of
`𝔼[Z_{u,0} - Re Z_{u,k}]`. This is the right side of (4.3) in Step 2 of the proof of Theorem 1.1.
-/

@[expose] public section

namespace AndersonDiffusion.LaplaceGap

open MeasureTheory Filter Topology

variable {d : ℕ} {e₂ : ℝ} {F : ℝ → ℂ}

/-- Time dilation in a normalized Laplace transform on the positive half-line. -/
theorem laplace_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (α : ℝ) {T : ℝ} (hT : 0 < T) :
    (α / T) • (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(α / T * u)) • f u) =
      α • (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(α * τ)) • f (τ * T)) := by
  have h := integral_comp_mul_right_Ioi (fun u => Real.exp (-(α / T * u)) • f u) 0 hT
  have he (τ : ℝ) : α / T * (τ * T) = α * τ := by
    rw [mul_comm τ T, ← mul_assoc, div_mul_cancel₀ _ hT.ne']
  simp only [he, zero_mul] at h
  rw [h, smul_smul, div_eq_mul_inv]

/-- Time dilation in a normalized Laplace transform of a complex function. -/
theorem laplace_scale_complex (f : ℝ → ℂ) (α : ℝ) {T : ℝ} (hT : 0 < T) :
    ((α / T : ℝ) : ℂ) * (∫ u in Set.Ioi (0 : ℝ), (Real.exp (-(α / T * u)) : ℂ) * f u) =
      (α : ℂ) * (∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-(α * τ)) : ℂ) * f (τ * T)) := by
  simpa only [Complex.real_smul] using laplace_scale f α hT

private noncomputable def meanRe (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (t : ℝ) : ℝ :=
  ∫ ω, (charZ g F t k ω).re ∂disorder d

private theorem integrable_char (hF : IsTestFunction F) (g t : ℝ) (k : Vec d) :
    Integrable (charZ g F t k) (disorder d) := by
  obtain ⟨C, hC⟩ := Fields.wave_bounded d g hF
  refine Integrable.of_bound (Fields.char_meas g t hF k).aestronglyMeasurable (C ^ 2)
    (.of_forall fun ω => ?_)
  exact (Fields.char_norm g t F k ω).trans (pow_le_pow_left₀ (norm_nonneg _) (hC t ω) 2)

/-- For a test function `F` and `α > 0`, `exp(-ατ) Z_{τT,k}` is integrable jointly in time and disorder. -/
private theorem integrable_kernel (hF : IsTestFunction F) (g T : ℝ) (k : Vec d)
    {α : ℝ} (hα : 0 < α) :
    Integrable (Function.uncurry fun (τ : ℝ) ω =>
      (Real.exp (-(α * τ)) : ℂ) * charZ g F (τ * T) k ω)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (disorder d)) := by
  have ht : IntegrableOn (fun τ : ℝ => Real.exp (-(α * τ))) (Set.Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0
  obtain ⟨C, hC⟩ := Fields.wave_bounded d g hF
  refine (Integrable.mul_prod ht (integrable_const (μ := disorder d) (C ^ 2))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    apply measurable_uncurry_of_continuous_of_measurable
    · intro ω
      exact Continuous.mul (by fun_prop)
        ((Fields.char_cont g F k ω).comp (continuous_id.mul continuous_const))
    · intro τ
      exact measurable_const.mul (Fields.char_meas g (τ * T) hF k)
  · refine .of_forall fun p => ?_
    dsimp only [Function.uncurry]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((Fields.char_norm _ _ _ _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hC _ _) 2)) (Real.exp_pos _).le

private theorem integrable_mean (hF : IsTestFunction F) (g T : ℝ) (k : Vec d)
    {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun τ => Real.exp (-(α * τ)) * meanRe g F k (τ * T)) (Set.Ioi 0) := by
  simpa only [IntegrableOn, Function.uncurry_apply_pair, RCLike.re_eq_complex_re,
    Complex.re_ofReal_mul, integral_const_mul, meanRe] using
    (integrable_kernel hF g T k hα).re.integral_prod_left

/-- The error of the Laplace transform of `𝔼 Re Z` is at most the mean error of the Laplace
transform of `Z`. -/
private theorem mean_error_le (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (g T : ℝ) (k ξ : Vec d) {α : ℝ} (hα : 0 < α) :
    ‖(∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(α * τ)) * meanRe g F k (τ * T)) -
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(α * τ)) * HeatProfile.profile d e₂ F ξ τ)‖ ≤
    ∫ ω, ‖∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-(α * τ)) : ℂ) *
      (charZ g F (τ * T) k ω - (HeatProfile.profile d e₂ F ξ τ : ℂ))‖ ∂disorder d := by
  let H (τ : ℝ) (ω : Disorder d) := (Real.exp (-(α * τ)) : ℂ) *
    (charZ g F (τ * T) k ω - (HeatProfile.profile d e₂ F ξ τ : ℂ))
  have hp := HeatProfile.integrableOn_laplace_profile hshell hF ξ hα
  have hH : Integrable (Function.uncurry H)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (disorder d)) := by
    simp only [H, mul_sub, ← Complex.ofReal_mul]
    exact (integrable_kernel hF.toIsTestFunction g T k hα).sub
      ((Integrable.ofReal (𝕜 := ℂ) hp).comp_fst (disorder d))
  have hreal (τ : ℝ) : (∫ ω, H τ ω ∂disorder d).re =
      Real.exp (-(α * τ)) * (meanRe g F k (τ * T) - HeatProfile.profile d e₂ F ξ τ) := by
    have hc := integrable_char hF.toIsTestFunction g (τ * T) k
    have hre := integral_re hc
    simp only [RCLike.re_eq_complex_re] at hre
    simp only [H, integral_const_mul, Complex.re_ofReal_mul]
    simp [integral_sub hc (integrable_const _), meanRe, hre]
  have h := integral_re hH.integral_prod_left
  simp only [Function.uncurry_apply_pair, RCLike.re_eq_complex_re, hreal, mul_sub] at h
  rw [← integral_sub (integrable_mean hF.toIsTestFunction g T k hα) hp, h,
    integral_integral_swap hH, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)

private theorem gap_eq_sub (hF : IsTestFunction F) (g : ℝ) (k : Vec d) (u : ℝ) :
    Fields.gap g F k u = meanRe g F (0 : Vec d) u - meanRe g F k u :=
  integral_sub (integrable_char hF g u (0 : Vec d)).re (integrable_char hF g u k).re

/-- The Laplace average of the mean phase gap at the rate `α/T n` tends to the integral of
`|F|² ρ₀ (1 - 1/(1 + D₀|ξ|²/α))`, if the Laplace limits (4.4) hold for all frequencies. -/
theorem tendsto_laplace_gap (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (g T : ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (hlap : ∀ (ξ : Vec d) (α : ℝ), 0 < α →
      Tendsto (fun n => ∫ ω, ‖∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-(α * τ)) : ℂ) *
        (charZ (g n) F (τ * T n) ((g n / √(T n)) • ξ) ω -
          (HeatProfile.profile d e₂ F ξ τ : ℂ))‖ ∂disorder d) atTop (𝓝 0))
    (ξ : Vec d) (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n => α / T n * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(α / T n * u)) *
      Fields.gap (g n) F ((g n / √(T n)) • ξ) u) atTop
      (𝓝 ((∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E) -
        (∫ E in band d e₂, ‖F E‖ ^ 2 * (rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α))))) := by
  have hm (x : Vec d) :
      Tendsto (fun n => α * ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(α * τ)) *
        meanRe (g n) F ((g n / √(T n)) • x) (τ * T n)) atTop
        (𝓝 (∫ E in band d e₂, ‖F E‖ ^ 2 * (rho0 d E / (1 + drude d E * ‖x‖ ^ 2 / α)))) := by
    rw [← HeatProfile.laplace_profile hshell hF x hα]
    apply Tendsto.const_mul
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (hlap x α hα))
    exact mean_error_le hshell hF (g n) (T n) ((g n / √(T n)) • x) x hα
  have hzero := hm 0
  simp only [smul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div,
    add_zero, div_one] at hzero
  refine (hzero.sub (hm ξ)).congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
  let k := (g n / √(T n)) • ξ
  have hs := laplace_scale (Fields.gap (g n) F k) α hn
  simp only [smul_eq_mul] at hs
  rw [hs]
  simp_rw [gap_eq_sub hF.toIsTestFunction, mul_sub]
  rw [integral_sub (integrable_mean hF.toIsTestFunction (g n) (T n) (0 : Vec d) hα)
    (integrable_mean hF.toIsTestFunction (g n) (T n) k hα), mul_sub]

end AndersonDiffusion.LaplaceGap
