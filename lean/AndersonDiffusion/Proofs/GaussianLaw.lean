-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Steps
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The limit law of Theorem 1.1

`limitLaw`, the mixture of Gaussian heat kernels with the density (1.5), is a probability measure.
Its characteristic function is the energy average of `exp(-D₀(E)|ξ|²)` with the weight `|F|² ρ₀`.
-/

@[expose] public section

namespace AndersonDiffusion.GaussianLaw

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {e₂ : ℝ} {F : ℝ → ℂ}

private theorem band_measurable (d : ℕ) (e₂ : ℝ) : MeasurableSet (band d e₂) := by
  unfold band
  split <;> exact measurableSet_Ioo

private theorem rho_pos (hshell : ShellRegularity d e₂) {E : ℝ} (hE : E ∈ band d e₂) :
    0 < rho0 d E := by
  obtain ⟨_, _, hsub, _, _, hρ, _⟩ := hshell
  exact (hρ E (hsub (subset_closure hE))).2

private theorem drude_pos (hshell : ShellRegularity d e₂) {E : ℝ} (hE : E ∈ band d e₂) :
    0 < drude d E := by
  obtain ⟨_, _, hsub, _, _, _, _, hD, _⟩ := hshell
  exact hD E (hsub (subset_closure hE))

private theorem weight_integrable (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F) :
    IntegrableOn (fun E => ‖F E‖ ^ 2 * rho0 d E) (band d e₂) := by
  obtain ⟨U, _, hsub, _, hr, hρ, _⟩ := hshell
  have hcont : ContinuousOn (rho0 d) U := by
    refine ((Complex.continuous_im.comp_continuousOn hr).div_const Real.pi).congr ?_
    intro E hE
    simp only [Function.comp_apply, (hρ E hE).1, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have hc : IsCompact (closure (band d e₂)) := by
    unfold band
    split <;> exact (Metric.isBounded_Ioo _ _).isCompact_closure
  exact (ContinuousOn.integrableOn_compact hc
    ((hF.smooth.continuous.norm.pow 2).continuousOn.mul (hcont.mono hsub))).mono_set subset_closure

/-- With the regularity of the energy shells a nonzero filter has positive mass against the free density of
states. -/
theorem mass_pos (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) :
    0 < ∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E := by
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (weight_integrable hshell hF)).2 ?_
  · filter_upwards [ae_restrict_mem (band_measurable d e₂)] with E hE
    exact mul_nonneg (sq_nonneg _) (rho_pos hshell hE).le
  · rw [Measure.restrict_apply' (band_measurable d e₂)]
    refine lt_of_lt_of_le (hF.smooth.continuous.isOpen_support.measure_pos volume
      (Function.support_nonempty_iff.mpr hF0)) (measure_mono ?_)
    intro E hE
    have hband := hF.support (subset_tsupport F hE)
    exact ⟨mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hE)) (rho_pos hshell hband).ne',
      hband⟩

private noncomputable def heat (D : ℝ) (y : Vec d) : ℝ :=
  Real.exp (-‖y‖ ^ 2 / (4 * D)) / (4 * Real.pi * D) ^ ((d : ℝ) / 2)

private noncomputable def phase (ξ y : Vec d) : ℂ :=
  Complex.exp ((⟪y, ξ⟫ : ℝ) * Complex.I)

private theorem heat_pos {D : ℝ} (hD : 0 < D) (y : Vec d) : 0 < heat D y := by
  unfold heat
  positivity

/-- The characteristic function of the heat kernel is `exp(-D|ξ|²)`. -/
private theorem heat_transform {D : ℝ} (hD : 0 < D) (ξ : Vec d) :
    (∫ y : Vec d, (heat D y : ℂ) * phase ξ y) = ↑(Real.exp (-(D * ‖ξ‖ ^ 2))) := by
  let b : ℝ := (4 * D)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have hb' : 0 < (b : ℂ).re := hb
  have hπ : Real.pi / b = 4 * Real.pi * D := by
    rw [div_eq_mul_inv, show b⁻¹ = 4 * D by simp [b]]
    ring
  have hnorm : (4 * Real.pi * D) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
  have heq (y : Vec d) :
      (heat D y : ℂ) * phase ξ y =
        Complex.exp (-(b : ℂ) * ‖y‖ ^ 2 + Complex.I * ⟪ξ, y⟫) /
          ↑((4 * Real.pi * D) ^ ((d : ℝ) / 2)) := by
    have h : -‖y‖ ^ 2 / (4 * D) = -b * ‖y‖ ^ 2 := by
      rw [div_eq_mul_inv, mul_comm, neg_mul, mul_neg]
    rw [heat, phase, h, Complex.ofReal_div, div_mul_eq_mul_div, Complex.exp_add,
      Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
      real_inner_comm y ξ, mul_comm _ Complex.I]
  simp_rw [heq]
  rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb',
    Fintype.card_fin, ← Complex.ofReal_div, hπ, Complex.I_sq]
  have hex : (-1 : ℂ) * ‖ξ‖ ^ 2 / (4 * (b : ℂ)) = ↑(-(D * ‖ξ‖ ^ 2)) := by
    unfold b
    push_cast
    field_simp
  rw [hex, ← Complex.ofReal_exp, div_eq_iff (Complex.ofReal_ne_zero.mpr hnorm), mul_comm]
  congr 1
  rw [Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

private theorem integral_heat {D : ℝ} (hD : 0 < D) :
    ∫ y : Vec d, heat D y = 1 := by
  apply Complex.ofReal_injective
  simpa [phase, integral_complex_ofReal] using heat_transform hD (0 : Vec d)

private noncomputable def joint (d : ℕ) (F : ℝ → ℂ) (E : ℝ) (y : Vec d) : ℝ :=
  ‖F E‖ ^ 2 * rho0 d E * heat (drude d E) y

private theorem joint_nonneg (hshell : ShellRegularity d e₂) {E : ℝ} (hE : E ∈ band d e₂)
    (y : Vec d) : 0 ≤ joint d F E y :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (rho_pos hshell hE).le) (heat_pos (drude_pos hshell hE) y).le

/-- The integrand of the mixture is integrable jointly in energy and position, since the heat kernel
has unit mass. -/
private theorem joint_integrable (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F) :
    Integrable (Function.uncurry (joint d F)) ((volume.restrict (band d e₂)).prod volume) := by
  have hw : Integrable (fun E => ‖F E‖ ^ 2 * rho0 d E) (volume.restrict (band d e₂)) :=
    weight_integrable hshell hF
  have hD : AEMeasurable (drude d) (volume.restrict (band d e₂)) := by
    obtain ⟨_, _, hsub, _, _, _, hD, _⟩ := hshell
    exact (hD.mono (subset_closure.trans hsub)).aemeasurable (band_measurable d e₂)
  have hm : AEMeasurable (Function.uncurry (joint d F))
      ((volume.restrict (band d e₂)).prod volume) := by
    refine hw.aemeasurable.comp_fst.mul (AEMeasurable.div ?_ ?_)
    · exact (((measurable_snd.norm.pow_const 2).neg.aemeasurable).div
        (aemeasurable_const.mul hD.comp_fst)).exp
    · exact (aemeasurable_const.mul hD.comp_fst).pow_const _
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, hw.congr ?_⟩
  · filter_upwards [ae_restrict_mem (band_measurable d e₂)] with E hE
    exact (integrable_of_integral_eq_one (integral_heat (d := d) (drude_pos hshell hE))).const_mul
      (‖F E‖ ^ 2 * rho0 d E)
  · filter_upwards [ae_restrict_mem (band_measurable d e₂)] with E hE
    change ‖F E‖ ^ 2 * rho0 d E = ∫ y : Vec d, ‖joint d F E y‖
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (joint_nonneg (F := F) hshell hE _)]
    simp only [joint, integral_const_mul, integral_heat (drude_pos hshell hE), mul_one]

private theorem mixture_transform (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (ξ : Vec d) :
    (∫ y : Vec d, (↑(∫ E in band d e₂, joint d F E y) : ℂ) * phase ξ y) =
      ↑(∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E * Real.exp (-(drude d E * ‖ξ‖ ^ 2 * 1))) := by
  have hi : Integrable (Function.uncurry fun E y => (joint d F E y : ℂ) * phase ξ y)
      ((volume.restrict (band d e₂)).prod volume) := by
    have hc : Continuous (fun z : ℝ × Vec d => phase ξ z.2) := by
      unfold phase
      fun_prop
    refine (joint_integrable hshell hF).ofReal.mul_bdd (c := 1) hc.aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le
  simp_rw [← integral_complex_ofReal, ← integral_mul_const]
  rw [← integral_integral_swap hi]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (band_measurable d e₂)] with E hE
  simp only [joint, Complex.ofReal_mul, mul_assoc, integral_const_mul, mul_one,
    heat_transform (drude_pos hshell hE)]

/-- The characteristic function is the normalized energy average of the heat multipliers. -/
theorem charFun_limitLaw (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (hF0 : F ≠ 0) (ξ : Vec d) :
    charFun (limitLaw d e₂ F) ξ =
      (↑(∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E * Real.exp (-(drude d E * ‖ξ‖ ^ 2 * 1))) : ℂ) /
        ↑(∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E) := by
  let m := ∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E
  have hmeas : AEMeasurable (limitDensity d e₂ F) volume :=
    ((joint_integrable hshell hF).integral_prod_right.const_mul m⁻¹).aemeasurable
  have hnn (y : Vec d) : 0 ≤ limitDensity d e₂ F y := by
    refine mul_nonneg (inv_nonneg.mpr (mass_pos hshell hF hF0).le) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem (band_measurable d e₂)] with E hE
    exact joint_nonneg (F := F) hshell hE y
  have heq (y : Vec d) :
      (ENNReal.ofReal (limitDensity d e₂ F y)).toReal • phase ξ y =
        (m : ℂ)⁻¹ * ((↑(∫ E in band d e₂, joint d F E y) : ℂ) * phase ξ y) := by
    rw [ENNReal.toReal_ofReal (hnn y), Complex.real_smul, limitDensity,
      Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]
    rfl
  change (∫ y, phase ξ y ∂limitLaw d e₂ F) = _
  rw [limitLaw, integral_withDensity_eq_integral_toReal_smul₀ hmeas.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [heq]
  rw [integral_const_mul, mixture_transform hshell hF, div_eq_mul_inv, mul_comm]

/-- With the regularity of the energy shells the limit law of a nonzero filter is a probability measure. -/
theorem isProbabilityMeasure_limitLaw (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (hF0 : F ≠ 0) : IsProbabilityMeasure (limitLaw d e₂ F) := by
  have h := charFun_limitLaw hshell hF hF0 0
  have hm : (↑(∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mass_pos hshell hF hF0).ne'
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  apply Complex.ofReal_injective
  simpa [Measure.real, hm] using h

end AndersonDiffusion.GaussianLaw
