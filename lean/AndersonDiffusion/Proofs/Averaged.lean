-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Laws
public import AndersonDiffusion.Proofs.Random
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Normalization and cosine transforms of the averaged position laws

`avgLaw` and `cesaroLaw` have the total mass one. One minus their cosine transform is the normalized
mean of `Re Z_{t,0} - Re Z_{t,k}` over the disorder, and for `cesaroLaw` also over the time. The
proof of Theorem 1.2(2) uses these formulas.
-/

@[expose] public section

namespace AndersonDiffusion.Averaged

open MeasureTheory

variable {d : ℕ} {g : ℝ} {F : ℝ → ℂ}

/-- For nonnegative weights `p a x`, measurable in `a` and with integrable total mass, and a factor `|w x| ≤
1`, the sum over the sites and the integral over `a` can be exchanged. -/
private theorem weighted_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (p : α → Site d → ℝ) {m : α → ℝ}
    (hp : ∀ x, Measurable fun a => p a x) (hn : ∀ a x, 0 ≤ p a x)
    (hs : ∀ a, HasSum (p a) (m a)) (hi : Integrable m μ)
    (w : Site d → ℝ) (hw : ∀ x, |w x| ≤ 1) (c : ℝ) :
    Integrable (fun a => ∑' x, w x * p a x) μ ∧
    HasSum (fun x => w x * (c * ∫ a, p a x ∂μ)) (c * ∫ a, ∑' x, w x * p a x ∂μ) := by
  have hb (a : α) (x : Site d) : ‖w x * p a x‖ ≤ p a x := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn a x)]
    exact mul_le_of_le_one_left (hn a x) (hw x)
  have hmeas (x : Site d) : Measurable fun a => w x * p a x :=
    measurable_const.mul (hp x)
  refine ⟨hi.mono' (Measurable.tsum hmeas).aestronglyMeasurable
    (.of_forall fun a => tsum_of_norm_bounded (hs a) (hb a)), ?_⟩
  have htotal : Integrable (fun a => ∑' x, p a x) μ := by
    simp_rw [fun a => (hs a).tsum_eq]
    exact hi
  have h := hasSum_integral_of_dominated_convergence (μ := μ)
    (F := fun x a => w x * p a x) (f := fun a => ∑' x, w x * p a x)
    (fun x a => p a x) (fun x => (hmeas x).aestronglyMeasurable)
    (fun x => .of_forall fun a => hb a x) (.of_forall fun a => (hs a).summable) htotal
    (.of_forall fun a => ((hs a).summable.of_norm_bounded (hb a)).hasSum)
  simpa only [integral_const_mul, mul_left_comm c] using h.mul_left c

private theorem wave_sq_measurable (hF : IsTestFunction F) (g t : ℝ) (x : Site d) :
    Measurable fun ω : Disorder d => ‖wave g F t ω x‖ ^ 2 := by
  have h := random_mul (random_evol d g t) (random_filterOp d g hF.smooth.continuous)
  exact (h.1.1 x 0).norm.pow_const 2

private theorem mass_integrable (hF : IsTestFunction F) (g : ℝ) :
    Integrable (fun ω => ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2) (disorder d) := by
  have hr := (random_filterOp d g hF.smooth.continuous).1
  obtain ⟨C, hC⟩ := hr.2
  refine Fields.sq_integrable (fun x => hr.1 x 0) (C := C) (fun ω => ?_)
  exact ((filterOp F (hamiltonian g ω)).le_opNorm _).trans
    (by simpa only [Fields.delta_norm, mul_one] using hC ω)

private theorem wave_hasSum (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (ω : Disorder d) :
    HasSum (fun x => ‖wave g F t ω x‖ ^ 2) (‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2) := by
  have h := (summable_sq (wave g F t ω)).hasSum
  rw [← norm_sq_eq_tsum, wave, norm_evol_apply (hamiltonian_isSelfAdjoint g ω)] at h
  exact h

theorem avgLaw_nonneg (hm : 0 < avgMass d g F) (t : ℝ) (x : Site d) :
    0 ≤ avgLaw g F t x :=
  mul_nonneg (inv_nonneg.mpr hm.le) (integral_nonneg fun _ => sq_nonneg _)

private theorem weighted_avgLaw (hF : IsTestFunction F) (g t : ℝ)
    (w : Site d → ℝ) (hw : ∀ x, |w x| ≤ 1) :
    Integrable (fun ω => ∑' x, w x * ‖wave g F t ω x‖ ^ 2) (disorder d) ∧
    HasSum (fun x => w x * avgLaw g F t x)
      ((avgMass d g F)⁻¹ * ∫ ω, ∑' x, w x * ‖wave g F t ω x‖ ^ 2 ∂disorder d) :=
  weighted_integral (fun ω x => ‖wave g F t ω x‖ ^ 2) (wave_sq_measurable hF g t)
    (fun _ _ => sq_nonneg _) (wave_hasSum g F t) (mass_integrable hF g) w hw _

theorem avgLaw_hasSum (hF : IsTestFunction F) (hm : 0 < avgMass d g F) (t : ℝ) :
    HasSum (avgLaw (d := d) g F t) 1 := by
  have h := (weighted_avgLaw (d := d) hF g t (fun _ => 1) (fun _ => by simp)).2
  simp only [one_mul, fun ω => (wave_hasSum g F t ω).tsum_eq] at h
  change HasSum (avgLaw (d := d) g F t) ((avgMass d g F)⁻¹ * avgMass d g F) at h
  rwa [inv_mul_cancel₀ hm.ne'] at h

private theorem charZ_re (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (k : Vec d) (ω : Disorder d) :
    (charZ g F t k ω).re = ∑' x, Real.cos (dotSite k x) * ‖wave g F t ω x‖ ^ 2 := by
  unfold charZ
  rw [Complex.re_tsum]
  · refine tsum_congr fun x => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  · refine (summable_sq (wave g F t ω)).of_norm_bounded fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (norm_phase_le k x)

/-- The mean of `Re Z_{t,0} - Re Z_{t,k}` is `m` times one minus the cosine transform of the
averaged position law. -/
theorem integral_charZ_re_sub (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    (t : ℝ) (k : Vec d) :
    (∫ ω, ((charZ g F t 0 ω).re - (charZ g F t k ω).re) ∂disorder d) =
      avgMass d g F * (1 - ∑' x, Real.cos (dotSite k x) * avgLaw g F t x) := by
  obtain ⟨hi, hs⟩ := weighted_avgLaw hF g t (fun x => Real.cos (dotSite k x))
    (fun _ => Real.abs_cos_le_one _)
  have hz (x : Site d) : dotSite 0 x = 0 := by simp [dotSite]
  simp_rw [charZ_re, hz, Real.cos_zero, one_mul, fun ω => (wave_hasSum g F t ω).tsum_eq]
  rw [integral_sub (mass_integrable hF g) hi, hs.tsum_eq, mul_sub, mul_one,
    mul_inv_cancel_left₀ hm.ne']
  rfl

private theorem continuous_avgLaw (hF : IsTestFunction F) (g : ℝ) (x : Site d) :
    Continuous fun t => avgLaw g F t x := by
  unfold avgLaw
  refine continuous_const.mul (continuous_of_dominated
    (fun t => (wave_sq_measurable hF g t x).aestronglyMeasurable)
    (fun t => .of_forall fun ω => ?_) (mass_integrable hF g) (.of_forall fun ω => ?_))
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := norm_apply_le (wave g F t ω) x
    rw [wave, norm_evol_apply (hamiltonian_isSelfAdjoint g ω)] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  · have hc : Continuous fun t => wave g F t ω :=
      (continuous_evol (A := hamiltonian g ω)).clm_apply continuous_const
    exact (((lp.lipschitzWith_one_eval (E := fun _ : Site d => ℂ) 2 x).continuous.comp
      hc).norm).pow 2

variable {T : ℝ}

theorem cesaroLaw_nonneg (hm : 0 < avgMass d g F) (hT : 0 < T) (x : Site d) :
    0 ≤ cesaroLaw g F T x :=
  mul_nonneg (inv_nonneg.mpr hT.le)
    (intervalIntegral.integral_nonneg_of_forall hT.le (fun t => avgLaw_nonneg hm t x))

private theorem weighted_cesaroLaw (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    (hT : 0 < T) (w : Site d → ℝ) (hw : ∀ x, |w x| ≤ 1) :
    IntervalIntegrable (fun t => ∑' x, w x * avgLaw g F t x) volume 0 T ∧
    HasSum (fun x => w x * cesaroLaw g F T x)
      (T⁻¹ * ∫ t in (0 : ℝ)..T, ∑' x, w x * avgLaw g F t x) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
  simp_rw [cesaroLaw, intervalIntegral.integral_of_le hT.le]
  exact weighted_integral (μ := volume.restrict (Set.Ioc 0 T)) (avgLaw g F)
    (fun x => (continuous_avgLaw hF g x).measurable) (avgLaw_nonneg hm)
    (m := fun _ => 1) (avgLaw_hasSum hF hm) (integrable_const 1) w hw T⁻¹

theorem cesaroLaw_hasSum (hF : IsTestFunction F) (hm : 0 < avgMass d g F) (hT : 0 < T) :
    HasSum (cesaroLaw (d := d) g F T) 1 := by
  have h := (weighted_cesaroLaw hF hm hT (fun _ => 1) (fun _ => by simp)).2
  simpa only [one_mul, fun t => (avgLaw_hasSum hF hm t).tsum_eq, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one, inv_mul_cancel₀ hT.ne'] using h

theorem intervalIntegrable_avgLaw_deficit (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    (hT : 0 < T) (k : Vec d) :
    IntervalIntegrable (fun t => 1 - ∑' x, Real.cos (dotSite k x) * avgLaw g F t x) volume 0 T :=
  intervalIntegrable_const.sub (weighted_cesaroLaw hF hm hT (fun x => Real.cos (dotSite k x))
    (fun _ => Real.abs_cos_le_one _)).1

/-- The integral over `[0,T]` of one minus the cosine transform of `avgLaw` is `T` times the same
expression for the Cesàro average. -/
theorem integral_avgLaw_deficit (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    (hT : 0 < T) (k : Vec d) :
    (∫ t in (0 : ℝ)..T, (1 - ∑' x, Real.cos (dotSite k x) * avgLaw g F t x)) =
      T * (1 - ∑' x, Real.cos (dotSite k x) * cesaroLaw g F T x) := by
  obtain ⟨hi, hs⟩ := weighted_cesaroLaw hF hm hT (fun x => Real.cos (dotSite k x))
    (fun _ => Real.abs_cos_le_one _)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, hs.tsum_eq, mul_sub, mul_inv_cancel_left₀ hT.ne']

end AndersonDiffusion.Averaged
