-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Uniform integrability of the Poisson integrals of an absolutely continuous measure

This is the step in the proof of Lemma 5.2 that uses the purely absolutely continuous spectrum in
the band.
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open MeasureTheory Set
open scoped ENNReal

private lemma exists_margin_subset_open (openSet : Set ℝ) (hopen : IsOpen openSet)
    (left right : ℝ) (hle : left ≤ right) (hsub : Icc left right ⊆ openSet) :
    ∃ rad > 0, Icc (left - rad) (right + rad) ⊆ openSet := by
  have hball : ∀ pt : Icc left right, ∃ eps > 0, Metric.ball pt.1 eps ⊆ openSet := fun pt =>
    Metric.isOpen_iff.mp hopen pt.1 (hsub pt.2)
  choose eps heps hball_sub using hball
  have hcover : Icc left right ⊆ ⋃ pt : Icc left right, Metric.ball pt.1 (eps pt / 2) := by
    intro val hval
    exact mem_iUnion.mpr ⟨⟨val, hval⟩, Metric.mem_ball_self (half_pos (heps ⟨val, hval⟩))⟩
  obtain ⟨finset, hfin⟩ := isCompact_Icc.elim_finite_subcover
    (fun pt : Icc left right => Metric.ball pt.1 (eps pt / 2))
    (fun _ => Metric.isOpen_ball) hcover
  have hne : finset.Nonempty := by
    have hleft : left ∈ ⋃ pt ∈ finset, Metric.ball pt.1 (eps pt / 2) :=
      hfin (left_mem_Icc.mpr hle)
    rcases mem_iUnion₂.mp hleft with ⟨pt, hpt, _⟩
    exact ⟨pt, hpt⟩
  let rad : ℝ := (finset.inf' hne (fun pt => eps pt / 2)) / 2
  have hrad_pos : 0 < rad := by
    apply half_pos
    rw [Finset.lt_inf'_iff]
    intro pt _
    exact half_pos (heps pt)
  refine ⟨rad, hrad_pos, fun val hval => ?_⟩
  let proj : ℝ := max left (min right val)
  have hproj_mem : proj ∈ Icc left right :=
    ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
  have hdist_vp : dist val proj ≤ rad := by
    rw [Real.dist_eq, abs_le]
    rcases hval with ⟨hlo, hhi⟩
    by_cases hvleft : val ≤ left
    · have hproj_eq : proj = left := by
        dsimp [proj]
        rw [min_eq_right (hvleft.trans hle), max_eq_left hvleft]
      rw [hproj_eq]
      constructor <;> linarith
    · push_neg at hvleft
      by_cases hvright : val ≤ right
      · have hproj_eq : proj = val := by
          dsimp [proj]
          rw [min_eq_right hvright, max_eq_right hvleft.le]
        rw [hproj_eq]
        constructor <;> linarith
      · push_neg at hvright
        have hproj_eq : proj = right := by
          dsimp [proj]
          rw [min_eq_left hvright.le, max_eq_right hle]
        rw [hproj_eq]
        constructor <;> linarith
  rcases mem_iUnion₂.mp (hfin hproj_mem) with ⟨pt, hpt_mem, hproj_ball⟩
  have hrad_lt : rad < eps pt / 2 := by
    have hinf_le : finset.inf' hne (fun elem => eps elem / 2) ≤ eps pt / 2 :=
      Finset.inf'_le (fun elem => eps elem / 2) hpt_mem
    have heps_half : 0 < eps pt / 2 := half_pos (heps pt)
    dsimp [rad]
    linarith
  have hval_ball : val ∈ Metric.ball pt.1 (eps pt) := by
    rw [Metric.mem_ball] at hproj_ball ⊢
    calc dist val pt.1
        ≤ dist val proj + dist proj pt.1 := dist_triangle val proj pt.1
      _ < rad + eps pt / 2 := add_lt_add_of_le_of_lt hdist_vp hproj_ball
      _ < eps pt / 2 + eps pt / 2 := by linarith
      _ = eps pt := add_halves (eps pt)
  exact hball_sub pt hval_ball

private lemma integrable_poissonKernel (eta center : ℝ) (heta : 0 < eta) :
    Integrable (fun val : ℝ => eta / ((val - center) ^ 2 + eta ^ 2)) := by
  let bound : ℝ := max ((1 + 2 * center ^ 2) / eta ^ 2) 2
  have hbound_pos : 0 < bound := lt_of_lt_of_le two_pos (le_max_right _ _)
  have hcont : Continuous (fun val : ℝ => eta / ((val - center) ^ 2 + eta ^ 2)) :=
    continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      (fun val => by positivity)
  refine (integrable_inv_one_add_sq.const_mul (eta * bound)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun val => ?_)
  have hpos : 0 ≤ eta / ((val - center) ^ 2 + eta ^ 2) := by positivity
  rw [Real.norm_of_nonneg hpos]
  have hsq : 1 + val ^ 2 ≤ bound * ((val - center) ^ 2 + eta ^ 2) := by
    have hquad : val ^ 2 ≤ 2 * (val - center) ^ 2 + 2 * center ^ 2 := by
      nlinarith [sq_nonneg (val - 2 * center)]
    have hb1 : (1 + 2 * center ^ 2) / eta ^ 2 ≤ bound := le_max_left _ _
    have hb2 : 2 ≤ bound := le_max_right _ _
    have heta_sq : 0 < eta ^ 2 := sq_pos_of_pos heta
    have hmul1 : 1 + 2 * center ^ 2 ≤ bound * eta ^ 2 := by
      rwa [div_le_iff₀ heta_sq] at hb1
    have hmul2 : 2 * (val - center) ^ 2 ≤ bound * (val - center) ^ 2 :=
      mul_le_mul_of_nonneg_right hb2 (sq_nonneg _)
    linarith
  have hden1 : 0 < 1 + val ^ 2 := by positivity
  have hden2 : 0 < (val - center) ^ 2 + eta ^ 2 := by positivity
  have hdiv : eta / ((val - center) ^ 2 + eta ^ 2) ≤ eta * bound / (1 + val ^ 2) := by
    rw [div_le_div_iff₀ hden2 hden1]
    nlinarith
  simpa [div_eq_mul_inv] using hdiv

private lemma integral_poissonKernel (eta center : ℝ) (heta : 0 < eta) :
    ∫ val : ℝ, eta / ((val - center) ^ 2 + eta ^ 2) = Real.pi := by
  have hrew : (fun val : ℝ => eta / ((val - center) ^ 2 + eta ^ 2)) =
      fun val : ℝ => eta⁻¹ * (1 + ((val - center) / eta) ^ 2)⁻¹ := by
    funext val
    have hden : (val - center) ^ 2 + eta ^ 2 ≠ 0 := by positivity
    have hden1 : 1 + ((val - center) / eta) ^ 2 ≠ 0 := by positivity
    have heta_ne : eta ≠ 0 := heta.ne'
    field_simp
    ring
  rw [hrew, integral_const_mul]
  have hshift : ∫ val : ℝ, (1 + ((val - center) / eta) ^ 2)⁻¹ =
      ∫ val : ℝ, (1 + (val / eta) ^ 2)⁻¹ :=
    integral_sub_right_eq_self (fun arg : ℝ => (1 + (arg / eta) ^ 2)⁻¹) center
  rw [hshift]
  have hscale : ∫ val : ℝ, (1 + (val / eta) ^ 2)⁻¹ =
      |eta| • ∫ val : ℝ, (1 + val ^ 2)⁻¹ :=
    Measure.integral_comp_div (fun arg : ℝ => (1 + arg ^ 2)⁻¹) eta
  rw [hscale, smul_eq_mul, abs_of_pos heta, integral_univ_inv_one_add_sq]
  exact inv_mul_cancel_left₀ heta.ne' Real.pi

private lemma lintegral_poissonKernel (eta center : ℝ) (heta : 0 < eta) :
    ∫⁻ val : ℝ, ENNReal.ofReal (eta / ((val - center) ^ 2 + eta ^ 2)) =
      ENNReal.ofReal Real.pi := by
  have hint := integrable_poissonKernel eta center heta
  have hnn : 0 ≤ᵐ[volume] (fun val : ℝ => eta / ((val - center) ^ 2 + eta ^ 2)) :=
    Filter.Eventually.of_forall (fun val => by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_poissonKernel eta center heta]

private lemma lintegral_poissonKernel_symm (eta pos : ℝ) (heta : 0 < eta) :
    ∫⁻ ener : ℝ, ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) =
      ENNReal.ofReal Real.pi := by
  have hsymm : (fun ener : ℝ => ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2))) =
      fun ener : ℝ => ENNReal.ofReal (eta / ((ener - pos) ^ 2 + eta ^ 2)) := by
    funext ener
    have hsq : (pos - ener) ^ 2 = (ener - pos) ^ 2 := by ring
    rw [hsq]
  rw [hsymm]
  exact lintegral_poissonKernel eta pos heta

private lemma exists_tail_small (dens : ℝ → ℝ≥0∞) (hdens_meas : Measurable dens)
    (hdens_lt : ∫⁻ pos, dens pos < ⊤) (eps : ℝ≥0∞) (heps : 0 < eps) :
    ∃ level : ℕ, ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) ≤ eps := by
  have hlim : ∀ᵐ pos ∂volume,
      Filter.Tendsto (fun num : ℕ => dens pos - (num : ℝ≥0∞)) Filter.atTop (nhds 0) := by
    filter_upwards [ae_lt_top hdens_meas hdens_lt.ne] with pos hpos_lt
    obtain ⟨num0, hnum0⟩ := exists_nat_ge (dens pos).toReal
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop num0] with num hnum
    symm
    apply tsub_eq_zero_of_le
    calc dens pos
        = ENNReal.ofReal (dens pos).toReal := (ENNReal.ofReal_toReal hpos_lt.ne).symm
      _ ≤ ENNReal.ofReal (num0 : ℝ) := ENNReal.ofReal_le_ofReal hnum0
      _ = (num0 : ℝ≥0∞) := ENNReal.ofReal_natCast num0
      _ ≤ (num : ℝ≥0∞) := Nat.cast_le.mpr hnum
  have htend : Filter.Tendsto (fun num : ℕ => ∫⁻ pos, (dens pos - (num : ℝ≥0∞)))
      Filter.atTop (nhds (∫⁻ _ : ℝ, (0 : ℝ≥0∞))) :=
    tendsto_lintegral_of_dominated_convergence dens
      (fun _ => hdens_meas.sub measurable_const)
      (fun _ => Filter.Eventually.of_forall (fun _ => tsub_le_self))
      hdens_lt.ne
      hlim
  rw [lintegral_zero] at htend
  obtain ⟨level, hlevel⟩ := (htend.eventually (Iio_mem_nhds heps)).exists
  exact ⟨level, le_of_lt hlevel⟩

private lemma lintegral_poisson_le (meas : Measure ℝ) [IsFiniteMeasure meas]
    (openSet : Set ℝ) (hopen : IsOpen openSet) (left right rad : ℝ)
    (hrad : 0 < rad) (hmargin : Icc (left - rad) (right + rad) ⊆ openSet)
    (hac : meas.restrict openSet ≪ volume) (level : ℕ) (eta : ℝ) (heta : 0 < eta)
    (heta_bound : eta * (meas univ).toReal / rad ^ 2 ≤ 1)
    (ener : ℝ) (hener : ener ∈ Icc left right) :
    ENNReal.ofReal (max 0 ((∫ pos, eta / ((pos - ener) ^ 2 + eta ^ 2) ∂meas) -
      (Real.pi * (level : ℝ) + 1))) ≤
      ∫⁻ pos, ((meas.restrict openSet).rnDeriv volume pos - (level : ℝ≥0∞)) *
        ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let dens : ℝ → ℝ≥0∞ := (meas.restrict openSet).rnDeriv volume
  have hdens_meas : Measurable dens := Measure.measurable_rnDeriv (meas.restrict openSet) volume
  have hwith : volume.withDensity dens = meas.restrict openSet :=
    Measure.withDensity_rnDeriv_eq (meas.restrict openSet) volume hac
  have hkern_cont : Continuous (fun pos : ℝ => eta / ((pos - ener) ^ 2 + eta ^ 2)) :=
    continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      (fun pos => by positivity)
  have hkern_int : Integrable (fun pos : ℝ => eta / ((pos - ener) ^ 2 + eta ^ 2)) meas := by
    refine (integrable_const eta⁻¹).mono' hkern_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun pos => ?_)
    have hnn : 0 ≤ eta / ((pos - ener) ^ 2 + eta ^ 2) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hden : eta ^ 2 ≤ (pos - ener) ^ 2 + eta ^ 2 := by linarith [sq_nonneg (pos - ener)]
    calc eta / ((pos - ener) ^ 2 + eta ^ 2)
        ≤ eta / eta ^ 2 := div_le_div_of_nonneg_left heta.le (sq_pos_of_pos heta) hden
      _ = eta⁻¹ := by
          field_simp [heta.ne']
  have hofReal_int : ENNReal.ofReal (∫ pos, eta / ((pos - ener) ^ 2 + eta ^ 2) ∂meas) =
      ∫⁻ pos, ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) ∂meas :=
    ofReal_integral_eq_lintegral_ofReal hkern_int
      (Filter.Eventually.of_forall fun pos => by positivity)
  have hsplit : ∫⁻ pos, ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) ∂meas =
      (∫⁻ pos, ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) ∂(meas.restrict openSet)) +
      (∫⁻ pos, ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) ∂(meas.restrict openSetᶜ)) := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := meas) hopen.measurableSet]
    exact lintegral_add_measure _ _ _
  have hcompl :
      ∫⁻ pos, ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) ∂(meas.restrict openSetᶜ) ≤ 1 := by
    have hae : ∀ᵐ pos ∂(meas.restrict openSetᶜ),
        ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) ≤ ENNReal.ofReal (eta / rad ^ 2) := by
      filter_upwards [ae_restrict_mem hopen.measurableSet.compl] with pos hpos
      apply ENNReal.ofReal_le_ofReal
      have hdist : rad ≤ |pos - ener| := by
        by_contra hlt
        push_neg at hlt
        rw [abs_lt] at hlt
        exact hpos (hmargin ⟨by linarith [hener.1], by linarith [hener.2]⟩)
      have hsq : rad ^ 2 ≤ (pos - ener) ^ 2 := by
        have hpow : rad ^ 2 ≤ |pos - ener| ^ 2 := pow_le_pow_left₀ hrad.le hdist 2
        simpa [sq_abs] using hpow
      have hden : rad ^ 2 ≤ (pos - ener) ^ 2 + eta ^ 2 := by linarith [sq_nonneg eta]
      exact div_le_div_of_nonneg_left heta.le (sq_pos_of_pos hrad) hden
    calc ∫⁻ pos, ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) ∂(meas.restrict openSetᶜ)
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (eta / rad ^ 2) ∂(meas.restrict openSetᶜ) :=
          lintegral_mono_ae hae
      _ = ENNReal.ofReal (eta / rad ^ 2) * (meas.restrict openSetᶜ) univ := lintegral_const _
      _ ≤ ENNReal.ofReal (eta / rad ^ 2) * meas univ := by
          gcongr
          exact Measure.restrict_le_self
      _ = ENNReal.ofReal (eta / rad ^ 2) * ENNReal.ofReal (meas univ).toReal := by
          rw [ENNReal.ofReal_toReal (measure_ne_top meas univ)]
      _ = ENNReal.ofReal (eta / rad ^ 2 * (meas univ).toReal) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal 1 := by
          apply ENNReal.ofReal_le_ofReal
          have hrew : eta / rad ^ 2 * (meas univ).toReal = eta * (meas univ).toReal / rad ^ 2 := by
            ring
          rwa [hrew]
      _ = 1 := ENNReal.ofReal_one
  have hopen_le :
      ∫⁻ pos, ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) ∂(meas.restrict openSet) ≤
        ENNReal.ofReal (Real.pi * (level : ℝ)) +
          ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) *
            ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) := by
    have hkern_meas :
        Measurable (fun pos : ℝ => ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2))) :=
      (ENNReal.continuous_ofReal.comp hkern_cont).measurable
    have hmul_meas :
        Measurable (fun pos : ℝ =>
          (level : ℝ≥0∞) * ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2))) :=
      measurable_const.mul hkern_meas
    rw [← hwith, lintegral_withDensity_eq_lintegral_mul volume hdens_meas]
    swap
    · exact hkern_meas
    calc ∫⁻ pos, dens pos * ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2))
        ≤ ∫⁻ pos, ((level : ℝ≥0∞) * ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) +
            (dens pos - (level : ℝ≥0∞)) *
              ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2))) := by
          refine lintegral_mono fun pos => ?_
          rw [← add_mul]
          gcongr
          exact tsub_le_iff_left.mp le_rfl
      _ = (∫⁻ pos, (level : ℝ≥0∞) * ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2))) +
            ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) *
              ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) := by
          rw [lintegral_add_left hmul_meas]
      _ = ENNReal.ofReal (Real.pi * (level : ℝ)) +
            ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) *
              ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) := by
          congr 1
          rw [lintegral_const_mul _ hkern_meas,
            lintegral_poissonKernel eta ener heta,
            ← ENNReal.ofReal_natCast level,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg level : (0 : ℝ) ≤ (level : ℝ)),
            mul_comm (level : ℝ) Real.pi]
  have htotal : ENNReal.ofReal (∫ pos, eta / ((pos - ener) ^ 2 + eta ^ 2) ∂meas) ≤
      ENNReal.ofReal (Real.pi * (level : ℝ) + 1) +
        ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) *
          ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) := by
    have hM_eq : ENNReal.ofReal (Real.pi * (level : ℝ) + 1) =
        ENNReal.ofReal (Real.pi * (level : ℝ)) + 1 := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
    rw [hofReal_int, hsplit, hM_eq]
    calc (∫⁻ pos, ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) ∂(meas.restrict openSet)) +
            (∫⁻ pos, ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) ∂(meas.restrict openSetᶜ))
        ≤ (ENNReal.ofReal (Real.pi * (level : ℝ)) +
            ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) *
              ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2))) + 1 :=
          add_le_add hopen_le hcompl
      _ = ENNReal.ofReal (Real.pi * (level : ℝ)) + 1 +
            ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) *
              ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) :=
          add_right_comm _ _ _
  have hmax_eq : ENNReal.ofReal (max 0 ((∫ pos, eta / ((pos - ener) ^ 2 + eta ^ 2) ∂meas) -
      (Real.pi * (level : ℝ) + 1))) =
      ENNReal.ofReal (∫ pos, eta / ((pos - ener) ^ 2 + eta ^ 2) ∂meas) -
        ENNReal.ofReal (Real.pi * (level : ℝ) + 1) := by
    have hM_nn : 0 ≤ Real.pi * (level : ℝ) + 1 := by positivity
    by_cases hdiff : 0 ≤ (∫ pos, eta / ((pos - ener) ^ 2 + eta ^ 2) ∂meas) -
        (Real.pi * (level : ℝ) + 1)
    · rw [max_eq_right hdiff, ENNReal.ofReal_sub _ hM_nn]
    · push_neg at hdiff
      rw [max_eq_left hdiff.le, ENNReal.ofReal_zero]
      symm
      exact tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal (by linarith))
  rw [hmax_eq]
  exact tsub_le_iff_left.mpr htotal

/-- If a finite measure `μ` is absolutely continuous on an open neighbourhood `U` of `[a,b]`, then the
part of its Poisson integrals above a high level is small on `[a,b]`, uniformly in small `η`. -/
theorem poisson_excess (μ : Measure ℝ) [IsFiniteMeasure μ] (U : Set ℝ) (hU : IsOpen U) (a b : ℝ)
    (hab : Icc a b ⊆ U) (hac : μ.restrict U ≪ volume) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M > 0, ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ →
      ∫ E in Icc a b, max 0 ((∫ x, η / ((x - E) ^ 2 + η ^ 2) ∂μ) - M) ≤ δ := by
  by_cases hab_le : a ≤ b
  swap
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ => ?_⟩
    rw [Icc_eq_empty hab_le, setIntegral_empty]
    exact hδ.le
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  obtain ⟨rad, hrad_pos, hmargin⟩ := exists_margin_subset_open U hU a b hab_le hab
  let dens : ℝ → ℝ≥0∞ := (μ.restrict U).rnDeriv volume
  have hdens_meas : Measurable dens := Measure.measurable_rnDeriv (μ.restrict U) volume
  have hwith : volume.withDensity dens = μ.restrict U :=
    Measure.withDensity_rnDeriv_eq (μ.restrict U) volume hac
  have hdens_lt : ∫⁻ pos, dens pos < ⊤ := by
    have hEq : ∫⁻ pos, dens pos = (μ.restrict U) univ := by
      rw [← hwith, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [hEq]
    exact measure_lt_top _ _
  have heps_pos : 0 < ENNReal.ofReal (δ / (2 * Real.pi)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨level, htail⟩ := exists_tail_small dens hdens_meas hdens_lt _ heps_pos
  have htot_nn : 0 ≤ (μ univ).toReal := ENNReal.toReal_nonneg
  have hden_pos : 0 < (μ univ).toReal + 1 := by linarith
  have hM_pos : 0 < Real.pi * (level : ℝ) + 1 := by positivity
  have heta0_pos : 0 < rad ^ 2 / ((μ univ).toReal + 1) :=
    div_pos (sq_pos_of_pos hrad_pos) hden_pos
  refine ⟨Real.pi * (level : ℝ) + 1, hM_pos, rad ^ 2 / ((μ univ).toReal + 1), heta0_pos, ?_⟩
  intro eta heta heta_lt
  have heta_bound : eta * (μ univ).toReal / rad ^ 2 ≤ 1 := by
    have hmul : eta * ((μ univ).toReal + 1) < rad ^ 2 :=
      (lt_div_iff₀ hden_pos).mp heta_lt
    have hmul2 : eta * (μ univ).toReal ≤ rad ^ 2 := by nlinarith
    exact (div_le_one (sq_pos_of_pos hrad_pos)).mpr hmul2
  let excessFn : ℝ → ℝ :=
    fun ener => max 0 ((∫ pos, eta / ((pos - ener) ^ 2 + eta ^ 2) ∂μ) -
      (Real.pi * (level : ℝ) + 1))
  change ∫ ener in Icc a b, excessFn ener ≤ δ
  by_cases hexcess_int : Integrable excessFn (volume.restrict (Icc a b))
  swap
  · rw [integral_undef hexcess_int]
    exact hδ.le
  have hprod_meas : Measurable (Function.uncurry fun ener pos : ℝ =>
      (dens pos - (level : ℝ≥0∞)) * ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2))) := by
    have h1 : Measurable (fun pair : ℝ × ℝ => dens pair.2 - (level : ℝ≥0∞)) :=
      (hdens_meas.comp measurable_snd).sub measurable_const
    have h2 : Continuous (fun pair : ℝ × ℝ => eta / ((pair.2 - pair.1) ^ 2 + eta ^ 2)) :=
      continuous_const.div
        (((continuous_snd.sub continuous_fst).pow 2).add continuous_const)
        (fun pair => by positivity)
    exact h1.mul (ENNReal.continuous_ofReal.comp h2).measurable
  have hlint_le : ∫⁻ ener in Icc a b, ENNReal.ofReal (excessFn ener) ≤ ENNReal.ofReal δ := by
    calc ∫⁻ ener in Icc a b, ENNReal.ofReal (excessFn ener)
        ≤ ∫⁻ ener in Icc a b, ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) *
            ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with ener hener
          exact lintegral_poisson_le μ U hU a b rad hrad_pos hmargin hac level eta heta
            heta_bound ener hener
      _ ≤ ∫⁻ ener, ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) *
            ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) := by
          let innerFn : ℝ → ℝ≥0∞ := fun ener =>
            ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) *
              ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2))
          have hvol_eq : (∫⁻ ener, innerFn ener ∂volume) =
              (∫⁻ ener, innerFn ener ∂(volume.restrict (Icc a b))) +
              (∫⁻ ener, innerFn ener ∂(volume.restrict (Icc a b)ᶜ)) := by
            have hIcc : MeasurableSet (Icc a b) := measurableSet_Icc
            calc ∫⁻ ener, innerFn ener ∂volume
                = ∫⁻ ener, innerFn ener ∂(volume.restrict (Icc a b) +
                    volume.restrict (Icc a b)ᶜ) := by
                  rw [Measure.restrict_add_restrict_compl hIcc]
              _ = (∫⁻ ener, innerFn ener ∂(volume.restrict (Icc a b))) +
                  (∫⁻ ener, innerFn ener ∂(volume.restrict (Icc a b)ᶜ)) :=
                  lintegral_add_measure _ _ _
          change (∫⁻ ener, innerFn ener ∂(volume.restrict (Icc a b))) ≤
            ∫⁻ ener, innerFn ener ∂volume
          rw [hvol_eq]
          exact le_self_add
      _ = ∫⁻ pos, ∫⁻ ener, (dens pos - (level : ℝ≥0∞)) *
            ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) :=
          lintegral_lintegral_swap hprod_meas.aemeasurable
      _ = ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) *
            ∫⁻ ener, ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2)) := by
          congr 1
          funext pos
          have hcont_ener : Continuous (fun ener : ℝ => eta / ((pos - ener) ^ 2 + eta ^ 2)) :=
            continuous_const.div
              (((continuous_const.sub continuous_id).pow 2).add continuous_const)
              (fun ener => by positivity)
          have hmeas_ener : Measurable (fun ener : ℝ =>
              ENNReal.ofReal (eta / ((pos - ener) ^ 2 + eta ^ 2))) :=
            (ENNReal.continuous_ofReal.comp hcont_ener).measurable
          exact lintegral_const_mul _ hmeas_ener
      _ = ∫⁻ pos, (dens pos - (level : ℝ≥0∞)) * ENNReal.ofReal Real.pi := by
          congr 1
          funext pos
          rw [lintegral_poissonKernel_symm eta pos heta]
      _ = (∫⁻ pos, (dens pos - (level : ℝ≥0∞))) * ENNReal.ofReal Real.pi :=
          lintegral_mul_const _ (hdens_meas.sub measurable_const)
      _ ≤ ENNReal.ofReal (δ / (2 * Real.pi)) * ENNReal.ofReal Real.pi := by
          gcongr
      _ = ENNReal.ofReal (δ / (2 * Real.pi) * Real.pi) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (δ / 2) := by
          congr 1
          field_simp [Real.pi_pos.ne']
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)
  have hofReal_eq : ENNReal.ofReal (∫ ener in Icc a b, excessFn ener) =
      ∫⁻ ener in Icc a b, ENNReal.ofReal (excessFn ener) :=
    ofReal_integral_eq_lintegral_ofReal hexcess_int
      (Filter.Eventually.of_forall fun _ => le_max_left _ _)
  exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp (hofReal_eq.le.trans hlint_le)

end AndersonDiffusion.Fixed
