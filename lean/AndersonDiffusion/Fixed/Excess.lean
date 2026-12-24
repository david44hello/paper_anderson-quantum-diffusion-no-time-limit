-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Fixed.PoissonExcess
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Uniform integrability of random Poisson integrals

For random measures that are almost surely absolutely continuous on an open set, the part of the
Poisson integrals above a high level is small in the mean, for all late members of a sequence of
heights that tends to zero. This is the uniform integrability of `Im G` in the proof of Lemma 5.2.
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open MeasureTheory Set Filter Topology
open scoped ENNReal

private lemma poissonKernel_denom_pos {height : ℝ} (hht : 0 < height) (pt en : ℝ) :
    0 < (pt - en) ^ 2 + height ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hht)

private lemma poissonKernel_nonneg {height : ℝ} (hht : 0 < height) (pt en : ℝ) :
    0 ≤ height / ((pt - en) ^ 2 + height ^ 2) :=
  (div_pos hht (poissonKernel_denom_pos hht pt en)).le

private lemma poissonKernel_le_inv {height : ℝ} (hht : 0 < height) (pt en : ℝ) :
    height / ((pt - en) ^ 2 + height ^ 2) ≤ height⁻¹ := by
  rw [div_le_iff₀ (poissonKernel_denom_pos hht pt en)]
  have hsq : height ^ 2 ≤ (pt - en) ^ 2 + height ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
  calc height = height⁻¹ * (height * height) := (inv_mul_cancel_left₀ hht.ne' height).symm
    _ = height⁻¹ * height ^ 2 := by rw [sq]
    _ ≤ height⁻¹ * ((pt - en) ^ 2 + height ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hht.le)

private lemma continuous_poissonKernel_uncurry {height : ℝ} (hht : 0 < height) :
    Continuous (fun pair : ℝ × ℝ => height / ((pair.2 - pair.1) ^ 2 + height ^ 2)) :=
  continuous_const.div
    (((continuous_snd.sub continuous_fst).pow 2).add continuous_const)
    (fun pair => (poissonKernel_denom_pos hht pair.2 pair.1).ne')

private lemma continuous_poissonKernel_pt {height : ℝ} (hht : 0 < height) (en : ℝ) :
    Continuous (fun pt : ℝ => height / ((pt - en) ^ 2 + height ^ 2)) :=
  continuous_const.div
    (((continuous_id.sub continuous_const).pow 2).add continuous_const)
    (fun pt => (poissonKernel_denom_pos hht pt en).ne')

private lemma continuous_poissonKernel_en {height : ℝ} (hht : 0 < height) (pt : ℝ) :
    Continuous (fun en : ℝ => height / ((pt - en) ^ 2 + height ^ 2)) :=
  continuous_const.div
    (((continuous_const.sub continuous_id).pow 2).add continuous_const)
    (fun en => (poissonKernel_denom_pos hht pt en).ne')

private lemma isFiniteMeasure_volume_Icc (lo hi : ℝ) :
    IsFiniteMeasure (volume.restrict (Icc lo hi)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩

private lemma setIntegral_poissonKernel_le_pi {height : ℝ} (hht : 0 < height) (lo hi pt : ℝ) :
    ∫ en in Icc lo hi, height / ((pt - en) ^ 2 + height ^ 2) ≤ Real.pi := by
  by_cases hle : lo ≤ hi
  · rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
    have hderiv : ∀ en ∈ uIcc lo hi,
        HasDerivAt (fun val => Real.arctan ((val - pt) / height))
          (height / ((pt - en) ^ 2 + height ^ 2)) en := by
      intro en _
      have hlin : HasDerivAt (fun val => (val - pt) / height) (1 / height) en :=
        ((hasDerivAt_id en).sub_const pt).div_const height
      have hcomp := HasDerivAt.comp en (Real.hasDerivAt_arctan ((en - pt) / height)) hlin
      have hderiv_eq :
          1 / (1 + ((en - pt) / height) ^ 2) * (1 / height) =
          height / ((pt - en) ^ 2 + height ^ 2) := by
        have h1 : 1 / (1 + ((en - pt) / height) ^ 2) = (1 + ((en - pt) / height) ^ 2)⁻¹ := by
          rw [one_div]
        have hsq_eq : 1 + ((en - pt) / height) ^ 2 = ((pt - en) ^ 2 + height ^ 2) / height ^ 2 := by
          rw [div_pow, one_add_div (pow_ne_zero 2 hht.ne')]
          ring
        rw [h1, hsq_eq, inv_div, div_mul_div_comm, mul_one,
          div_eq_div_iff (mul_ne_zero (poissonKernel_denom_pos hht pt en).ne' hht.ne')
            (poissonKernel_denom_pos hht pt en).ne']
        ring
      rw [hderiv_eq] at hcomp
      exact hcomp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_poissonKernel_en hht pt).intervalIntegrable lo hi)]
    linarith [Real.arctan_lt_pi_div_two ((hi - pt) / height),
      Real.neg_pi_div_two_lt_arctan ((lo - pt) / height)]
  · rw [Icc_eq_empty hle, setIntegral_empty]
    exact Real.pi_pos.le

private lemma continuous_poissonIntegral (nu : Measure ℝ) [IsFiniteMeasure nu]
    {height : ℝ} (hht : 0 < height) :
    Continuous (fun en : ℝ => ∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu) := by
  refine continuous_of_dominated (bound := fun _ => height⁻¹) ?_ ?_ (integrable_const height⁻¹) ?_
  · intro en
    exact (continuous_poissonKernel_pt hht en).aestronglyMeasurable
  · intro en
    refine Filter.Eventually.of_forall fun pt => ?_
    rw [Real.norm_of_nonneg (poissonKernel_nonneg hht pt en)]
    exact poissonKernel_le_inv hht pt en
  · refine Filter.Eventually.of_forall fun pt => ?_
    exact continuous_poissonKernel_en hht pt

private lemma poissonIntegral_le (nu : Measure ℝ) [IsFiniteMeasure nu]
    {height : ℝ} (hht : 0 < height) (en : ℝ) :
    ∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu ≤ nu.real univ * height⁻¹ := by
  have hint : Integrable (fun pt => height / ((pt - en) ^ 2 + height ^ 2)) nu := by
    refine (integrable_const height⁻¹).mono' (continuous_poissonKernel_pt hht en).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun pt => ?_
    rw [Real.norm_of_nonneg (poissonKernel_nonneg hht pt en)]
    exact poissonKernel_le_inv hht pt en
  calc ∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu
      ≤ ∫ _pt, height⁻¹ ∂nu :=
        integral_mono hint (integrable_const height⁻¹) (fun pt => poissonKernel_le_inv hht pt en)
    _ = nu.real univ * height⁻¹ := by rw [integral_const, smul_eq_mul]

private lemma integrable_poissonIntegral_Icc (nu : Measure ℝ) [IsFiniteMeasure nu]
    {height : ℝ} (hht : 0 < height) (lo hi : ℝ) :
    Integrable (fun en => ∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu)
      (volume.restrict (Icc lo hi)) := by
  haveI : IsFiniteMeasure (volume.restrict (Icc lo hi)) := isFiniteMeasure_volume_Icc lo hi
  refine (integrable_const (nu.real univ * height⁻¹)).mono'
    (continuous_poissonIntegral nu hht).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun en => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun pt => poissonKernel_nonneg hht pt en)]
  exact poissonIntegral_le nu hht en

private lemma integrable_excess_integrand (nu : Measure ℝ) [IsFiniteMeasure nu]
    {height : ℝ} (hht : 0 < height) (lo hi cutoff : ℝ) :
    Integrable (fun en => max 0 ((∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu) - cutoff))
      (volume.restrict (Icc lo hi)) := by
  haveI : IsFiniteMeasure (volume.restrict (Icc lo hi)) := isFiniteMeasure_volume_Icc lo hi
  have hcont : Continuous
      (fun en => max 0 ((∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu) - cutoff)) :=
    continuous_const.max ((continuous_poissonIntegral nu hht).sub continuous_const)
  refine (integrable_const (nu.real univ * height⁻¹ + |cutoff|)).mono' hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun en => ?_
  rw [Real.norm_of_nonneg (le_max_left 0 _)]
  have hbound := poissonIntegral_le nu hht en
  have hnonneg : 0 ≤ nu.real univ * height⁻¹ :=
    mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr hht.le)
  refine max_le ?_ ?_
  · linarith [abs_nonneg cutoff]
  · linarith [neg_le_abs cutoff]

private lemma excess_anti (nu : Measure ℝ) [IsFiniteMeasure nu]
    {height : ℝ} (hht : 0 < height) (lo hi : ℝ) {cut1 cut2 : ℝ} (hle : cut1 ≤ cut2) :
    ∫ en in Icc lo hi, max 0 ((∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu) - cut2) ≤
    ∫ en in Icc lo hi, max 0 ((∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu) - cut1) := by
  refine integral_mono (integrable_excess_integrand nu hht lo hi cut2)
    (integrable_excess_integrand nu hht lo hi cut1) fun en => ?_
  refine max_le (le_max_left 0 _) ?_
  exact le_trans (by linarith) (le_max_right 0 _)

private lemma excess_le_pi (nu : Measure ℝ) [IsFiniteMeasure nu] (hnu : nu.real univ ≤ 1)
    {height cutoff : ℝ} (hht : 0 < height) (hcut : 0 ≤ cutoff) (lo hi : ℝ) :
    ∫ en in Icc lo hi, max 0 ((∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu) - cutoff) ≤
      Real.pi := by
  haveI : IsFiniteMeasure (volume.restrict (Icc lo hi)) := isFiniteMeasure_volume_Icc lo hi
  have hle_zero :
      ∫ en in Icc lo hi, max 0 ((∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu) - cutoff) ≤
      ∫ en in Icc lo hi, ∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu := by
    refine integral_mono (integrable_excess_integrand nu hht lo hi cutoff)
      (integrable_poissonIntegral_Icc nu hht lo hi) fun en => ?_
    refine max_le (integral_nonneg fun pt => poissonKernel_nonneg hht pt en) ?_
    linarith
  have hprod_int : Integrable
      (Function.uncurry fun en pt => height / ((pt - en) ^ 2 + height ^ 2))
      ((volume.restrict (Icc lo hi)).prod nu) := by
    have huncurry_eq :
        (Function.uncurry fun en pt : ℝ => height / ((pt - en) ^ 2 + height ^ 2)) =
        fun pair : ℝ × ℝ => height / ((pair.2 - pair.1) ^ 2 + height ^ 2) := by
      funext pair
      rcases pair with ⟨en, pt⟩
      rfl
    rw [huncurry_eq]
    refine (integrable_const height⁻¹).mono'
      (continuous_poissonKernel_uncurry hht).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun pair => ?_
    rw [Real.norm_of_nonneg (poissonKernel_nonneg hht pair.2 pair.1)]
    exact poissonKernel_le_inv hht pair.2 pair.1
  have hswap := integral_integral_swap hprod_int
  have hinter_int : Integrable
      (fun pt => ∫ en in Icc lo hi, height / ((pt - en) ^ 2 + height ^ 2)) nu := by
    have hcont_pt : Continuous
        (fun pt : ℝ => ∫ en in Icc lo hi, height / ((pt - en) ^ 2 + height ^ 2)) := by
      refine continuous_of_dominated (bound := fun _ => height⁻¹) ?_ ?_ (integrable_const height⁻¹) ?_
      · intro pt
        exact (continuous_poissonKernel_en hht pt).aestronglyMeasurable
      · intro pt
        refine Filter.Eventually.of_forall fun en => ?_
        rw [Real.norm_of_nonneg (poissonKernel_nonneg hht pt en)]
        exact poissonKernel_le_inv hht pt en
      · refine Filter.Eventually.of_forall fun en => ?_
        exact continuous_poissonKernel_pt hht en
    refine (integrable_const Real.pi).mono' hcont_pt.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun pt => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun en => poissonKernel_nonneg hht pt en)]
    exact setIntegral_poissonKernel_le_pi hht lo hi pt
  calc ∫ en in Icc lo hi, max 0 ((∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu) - cutoff)
      ≤ ∫ en in Icc lo hi, ∫ pt, height / ((pt - en) ^ 2 + height ^ 2) ∂nu := hle_zero
    _ = ∫ pt, (∫ en in Icc lo hi, height / ((pt - en) ^ 2 + height ^ 2)) ∂nu := hswap
    _ ≤ ∫ _pt, Real.pi ∂nu :=
        integral_mono hinter_int (integrable_const Real.pi)
          (fun pt => setIntegral_poissonKernel_le_pi hht lo hi pt)
    _ = nu.real univ * Real.pi := by rw [integral_const, smul_eq_mul]
    _ ≤ 1 * Real.pi := mul_le_mul_of_nonneg_right hnu Real.pi_pos.le
    _ = Real.pi := one_mul Real.pi

/-- Random measures of mass at most one that are almost surely absolutely continuous on an open set `U`, and
an interval `[a,b] ⊆ U`: the mean of the part of the Poisson integrals above a high level is small on `[a,b]`,
along every sequence of positive heights that tends to zero, if this part is measurable in the disorder. -/
theorem excess_mean {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (μ : Ω → Measure ℝ) [∀ ω, IsFiniteMeasure (μ ω)] (hmass : ∀ ω, (μ ω).real univ ≤ 1)
    (U : Set ℝ) (hU : IsOpen U) (a b : ℝ) (hab : Icc a b ⊆ U)
    (hac : ∀ᵐ ω ∂Pr, (μ ω).restrict U ≪ volume) (η : ℕ → ℝ) (hη : ∀ m, 0 < η m)
    (hlim : Tendsto η atTop (𝓝 0))
    (hmeas : ∀ (M : ℝ) (m : ℕ), AEMeasurable (fun ω => ∫ E in Icc a b,
      max 0 ((∫ x, η m / ((x - E) ^ 2 + η m ^ 2) ∂μ ω) - M)) Pr)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ M > 0, ∀ᶠ m in atTop, ∫ ω, (∫ E in Icc a b,
      max 0 ((∫ x, η m / ((x - E) ^ 2 + η m ^ 2) ∂μ ω) - M)) ∂Pr ≤ δ := by
  let excess (cutoff : ℝ) (step : ℕ) (om : Ω) : ℝ :=
    ∫ en in Icc a b, max 0 ((∫ pt, η step / ((pt - en) ^ 2 + η step ^ 2) ∂μ om) - cutoff)
  let mkExcess (lvl step : ℕ) : Ω → ℝ :=
    (hmeas (lvl : ℝ) step).mk (excess (lvl : ℝ) step)
  have hmk_meas : ∀ (lvl step : ℕ), Measurable (mkExcess lvl step) :=
    fun lvl step => (hmeas (lvl : ℝ) step).measurable_mk
  have hmk_ae : ∀ (lvl step : ℕ), ∀ᵐ om ∂Pr, excess (lvl : ℝ) step om = mkExcess lvl step om :=
    fun lvl step => (hmeas (lvl : ℝ) step).ae_eq_mk
  have hmk_ae_all : ∀ᵐ om ∂Pr, ∀ (lvl step : ℕ), excess (lvl : ℝ) step om = mkExcess lvl step om := by
    rw [ae_all_iff]
    intro lvl
    rw [ae_all_iff]
    exact hmk_ae lvl
  let goodSet (nn : ℕ) : Set Ω :=
    ⋂ (lvl : ℕ), ⋂ (_ : nn ≤ lvl), ⋂ (step : ℕ), ⋂ (_ : lvl ≤ step),
      {om | mkExcess lvl step om ≤ δ / 2}
  have hgood_meas : ∀ nn, MeasurableSet (goodSet nn) := by
    intro nn
    refine MeasurableSet.iInter fun lvl => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun step => MeasurableSet.iInter fun _ => ?_
    exact hmk_meas lvl step measurableSet_Iic
  have hgood_mono : Monotone goodSet := by
    intro n1 n2 hle om hom
    simp only [goodSet, mem_iInter, mem_setOf_eq] at hom ⊢
    intro lvl hlvl step hstep
    exact hom lvl (hle.trans hlvl) step hstep
  have hae_good : ∀ᵐ om ∂Pr, ∃ nn : ℕ, om ∈ goodSet nn := by
    filter_upwards [hac, hmk_ae_all] with om hac_om hmk_om
    obtain ⟨cut, _hcut_pos, eta0, heta0_pos, hpe⟩ :=
      poisson_excess (μ om) U hU a b hab hac_om (δ / 2) (half_pos hδ)
    have hev : ∀ᶠ step in atTop, η step < eta0 := hlim.eventually (Iio_mem_nhds heta0_pos)
    obtain ⟨idx0, hidx0⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨lvl0, hlvl0⟩ := exists_nat_ge cut
    refine ⟨max idx0 lvl0, ?_⟩
    simp only [goodSet, mem_iInter, mem_setOf_eq]
    intro lvl hlvl step hstep
    rw [← hmk_om lvl step]
    have hcut_le : cut ≤ (lvl : ℝ) :=
      hlvl0.trans (Nat.cast_le.mpr ((le_max_right idx0 lvl0).trans hlvl))
    have hstep_ge : idx0 ≤ step := ((le_max_left idx0 lvl0).trans hlvl).trans hstep
    calc excess (lvl : ℝ) step om
        ≤ excess cut step om := excess_anti (μ om) (hη step) a b hcut_le
      _ ≤ δ / 2 := hpe (η step) (hη step) (hidx0 step hstep_ge)
  let ind (nn : ℕ) (om : Ω) : ℝ := (goodSet nn)ᶜ.indicator (fun _ => Real.pi) om
  have hind_int : ∀ nn, Integrable (ind nn) Pr :=
    fun nn => (integrable_const Real.pi).indicator (hgood_meas nn).compl
  have hind_tendsto : Tendsto (fun nn => ∫ om, ind nn om ∂Pr) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _om, (0 : ℝ) ∂Pr := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.pi)
      (fun nn => (hind_int nn).aestronglyMeasurable) (integrable_const Real.pi) ?_ ?_
    · intro nn
      refine Filter.Eventually.of_forall fun om => ?_
      by_cases hom : om ∈ (goodSet nn)ᶜ
      · rw [show ind nn om = Real.pi by simp [ind, Set.indicator, hom]]
        rw [Real.norm_of_nonneg Real.pi_pos.le]
      · rw [show ind nn om = 0 by simp [ind, Set.indicator, hom]]
        simp [Real.pi_pos.le]
    · filter_upwards [hae_good] with om ⟨n0, hn0⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop n0] with nn hnn
      have hmem : om ∈ goodSet nn := hgood_mono hnn hn0
      simp [ind, Set.indicator, hmem]
  have hev_small : ∀ᶠ nn in atTop, ∫ om, ind nn om ∂Pr ≤ δ / 2 :=
    hind_tendsto.eventually (Iic_mem_nhds (half_pos hδ))
  obtain ⟨nn, hnn_ge, hnn_int⟩ := ((Filter.eventually_ge_atTop 1).and hev_small).exists
  refine ⟨(nn : ℝ), Nat.cast_pos.mpr (Nat.succ_le_iff.mp hnn_ge), ?_⟩
  refine Filter.eventually_atTop.mpr ⟨nn, fun step hstep => ?_⟩
  have hex_int : Integrable (excess (nn : ℝ) step) Pr := by
    refine (integrable_const Real.pi).mono' (hmeas (nn : ℝ) step).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun om => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => le_max_left 0 _)]
    exact excess_le_pi (μ om) (hmass om) (hη step) (Nat.cast_nonneg nn) a b
  have hrhs_int : Integrable (fun om => δ / 2 + ind nn om) Pr :=
    (integrable_const (δ / 2)).add (hind_int nn)
  have hle_ae : ∀ᵐ om ∂Pr, excess (nn : ℝ) step om ≤ δ / 2 + ind nn om := by
    filter_upwards [hmk_ae nn step] with om hmk_om
    by_cases hom : om ∈ goodSet nn
    · have hval : mkExcess nn step om ≤ δ / 2 := by
        simp only [goodSet, mem_iInter, mem_setOf_eq] at hom
        exact hom nn le_rfl step hstep
      have hind0 : ind nn om = 0 := by simp [ind, Set.indicator, hom]
      linarith
    · have hindpi : ind nn om = Real.pi := by simp [ind, Set.indicator, hom]
      have hbound : excess (nn : ℝ) step om ≤ Real.pi :=
        excess_le_pi (μ om) (hmass om) (hη step) (Nat.cast_nonneg nn) a b
      linarith
  calc ∫ om, excess (nn : ℝ) step om ∂Pr
      ≤ ∫ om, (δ / 2 + ind nn om) ∂Pr := integral_mono_ae hex_int hrhs_int hle_ae
    _ = (∫ _om, δ / 2 ∂Pr) + ∫ om, ind nn om ∂Pr :=
        integral_add (integrable_const (δ / 2)) (hind_int nn)
    _ = δ / 2 + ∫ om, ind nn om ∂Pr := by simp [integral_const]
    _ ≤ δ / 2 + δ / 2 := by linarith
    _ = δ := add_halves δ

end AndersonDiffusion.Fixed
