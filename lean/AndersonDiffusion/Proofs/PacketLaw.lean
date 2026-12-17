-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Random
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# The quenched wavepacket law

Unitarity identifies the total weight with the initial filtered mass. The law is
measurable through its countably many weights, and its characteristic function
is the normalized lattice sum at the rescaled frequency.
-/

@[expose] public section

namespace AndersonDiffusion.PacketLaw

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

theorem isProbabilityMeasure_quenchedLaw (g T : ℝ) (F : ℝ → ℂ) (ω : Disorder d)
    (hpos : 0 < ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2) :
    IsProbabilityMeasure (quenchedLaw g F T ω) := by
  constructor
  simp only [quenchedLaw, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => div_nonneg (sq_nonneg _) hpos.le)
    ((summable_sq (wave g F T ω)).div_const _), tsum_div_const, ← norm_sq_eq_tsum,
    wave, norm_evol_apply (hamiltonian_isSelfAdjoint g ω), div_self hpos.ne', ENNReal.ofReal_one]

theorem measurable_mass (g : ℝ) {F : ℝ → ℂ} (hF : IsTestFunction F) :
    Measurable (fun ω : Disorder d => ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2) := by
  simp_rw [norm_sq_eq_tsum]
  exact Measurable.tsum fun x =>
    ((random_filterOp d g hF.smooth.continuous).1.1 x 0).norm.pow_const 2

theorem measurable_wave_apply (g T : ℝ) {F : ℝ → ℂ} (hF : IsTestFunction F) (x : Site d) :
    Measurable (fun ω : Disorder d => wave g F T ω x) :=
  (random_mul (random_evol d g T) (random_filterOp d g hF.smooth.continuous)).1.1 x 0

theorem measurable_quenchedLaw (g T : ℝ) {F : ℝ → ℂ} (hF : IsTestFunction F) :
    Measurable (quenchedLaw (d := d) g F T) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [quenchedLaw, Measure.sum_apply _ hs, Measure.smul_apply, smul_eq_mul]
  refine Measurable.tsum fun x => ?_
  exact (((measurable_wave_apply g T hF x).norm.pow_const 2).div
    (measurable_mass g hF)).ennreal_ofReal.mul measurable_const

private theorem inner_sitePoint (r : ℝ) (x : Site d) (ξ : Vec d) :
    ⟪r • sitePoint x, ξ⟫_ℝ = dotSite (r • ξ) x := by
  rw [real_inner_smul_left, ← inner_smul_right]
  simp [PiLp.inner_apply, dotSite, sitePoint, RCLike.inner_apply]

theorem charFun_quenchedLaw (g T : ℝ) (F : ℝ → ℂ) (ξ : Vec d) (ω : Disorder d) :
    charFun (quenchedLaw g F T ω) ξ = charZ g F T ((g / √T) • ξ) ω /
      ((‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 : ℝ) : ℂ) := by
  rw [charFun_apply, quenchedLaw, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top),
    charZ, ← tsum_div_const]
  refine tsum_congr fun x => ?_
  rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (sq_nonneg _)), inner_sitePoint,
    Complex.real_smul, Complex.ofReal_div, mul_comm _ Complex.I, mul_comm, mul_div_assoc]

theorem quenchedLaw_spec (d : ℕ) (g T : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (hpos : ∀ ω : Disorder d, 0 < ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2) :
    (∀ ω : Disorder d, IsProbabilityMeasure (quenchedLaw g F T ω)) ∧
      Measurable (quenchedLaw (d := d) g F T) ∧
      ∀ (ξ : Vec d) (ω : Disorder d), charFun (quenchedLaw g F T ω) ξ =
        charZ g F T ((g / √T) • ξ) ω / ((‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 : ℝ) : ℂ) :=
  ⟨fun ω => isProbabilityMeasure_quenchedLaw g T F ω (hpos ω),
    measurable_quenchedLaw g T hF, charFun_quenchedLaw g T F⟩

/-! ## Stability of normalization in mean -/

private theorem norm_div_sub_div_le {m a : ℝ} (hm : 0 < m) (ha : dist m a < m / 2)
    (w z : ℂ) :
    ‖w / a - z / m‖ ≤ (‖w - z‖ + ‖z / m‖ * dist m a) / (m / 2) := by
  have hma : m / 2 ≤ a := by
    rw [Real.dist_eq] at ha
    linarith [(abs_lt.mp ha).2]
  have ha' := (half_pos hm).trans_le hma
  have he : (w / a - z / m) * a = (w - z) + z / m * ((m - a : ℝ) : ℂ) := by
    rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha'.ne'), Complex.ofReal_sub,
      mul_sub, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hm.ne'), sub_add_sub_cancel]
  apply (le_div_iff₀ (half_pos hm)).2
  calc
    _ ≤ ‖w / a - z / m‖ * a := mul_le_mul_of_nonneg_left hma (norm_nonneg _)
    _ = ‖(w / a - z / m) * a‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha'.le]
    _ ≤ ‖w - z‖ + ‖z / m * ((m - a : ℝ) : ℂ)‖ := he ▸ norm_add_le _ _
    _ = _ := by rw [norm_mul, Complex.norm_real, dist_eq_norm]

/-- Uniform convergence to a positive mass preserves convergence in mean after division.
Only the eventual lower bound matters, so the early denominators may even vanish. -/
theorem tendsto_integral_norm_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ} {m : ℝ} {f : ℕ → Ω → ℂ} {z : ℂ}
    (hm : 0 < m) (hM : ∀ n, Measurable (M n))
    (hu : TendstoUniformly M (fun _ => m) atTop) (hf : ∀ n, Integrable (f n) μ)
    (hl : Tendsto (fun n => ∫ ω, ‖f n ω - z‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ‖f n ω / (M n ω : ℂ) - z / (m : ℂ)‖ ∂μ) atTop (𝓝 0) := by
  have hnear : ∀ᶠ n in atTop, ∀ ω, dist m (M n ω) < m / 2 :=
    Metric.tendstoUniformly_iff.mp hu _ (half_pos hm)
  have hmeas (n : ℕ) : Measurable (fun ω => dist m (M n ω)) :=
    measurable_const.dist (hM n)
  have hbound : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ‖dist m (M n ω)‖ ≤ m / 2 := by
    filter_upwards [hnear] with n hn
    exact .of_forall fun ω => by rw [Real.norm_of_nonneg dist_nonneg]; exact (hn ω).le
  have hmass : Tendsto (fun n => ∫ ω, dist m (M n ω) ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_norm_le_const (μ := μ)
      (F := fun n ω => dist m (M n ω)) (f := fun _ => (0 : ℝ))
      (.of_forall fun n => (hmeas n).aestronglyMeasurable) ⟨m / 2, hbound⟩
      (.of_forall fun ω => by
        simpa using (tendsto_const_nhds (x := m)).dist (hu.tendsto_at ω))
    simpa using h
  have hlim := (hl.add (hmass.const_mul ‖z / m‖)).div_const (m / 2)
  rw [mul_zero, add_zero, zero_div] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [hnear, hbound] with n hn hb
  have hi : Integrable (fun ω => ‖f n ω - z‖) μ := ((hf n).sub (integrable_const z)).norm
  have hj := (Integrable.of_bound (hmeas n).aestronglyMeasurable _ hb).const_mul ‖z / m‖
  have hg := (hi.add hj).div_const (m / 2)
  have he (ω : Ω) := norm_div_sub_div_le hm (hn ω) (f n ω) z
  have hq : Integrable (fun ω => f n ω / (M n ω : ℂ) - z / (m : ℂ)) μ := by
    refine hg.mono' ?_ (.of_forall he)
    exact (((hf n).aemeasurable.div
      (Complex.continuous_ofReal.measurable.comp (hM n)).aemeasurable).sub
        aemeasurable_const).aestronglyMeasurable
  rw [← integral_const_mul, ← integral_add hi hj, ← integral_div]
  exact integral_mono hq.norm hg he

end AndersonDiffusion.PacketLaw
