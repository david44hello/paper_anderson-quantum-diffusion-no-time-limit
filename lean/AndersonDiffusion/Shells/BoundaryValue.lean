-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Tactic.Linarith

/-!
# Boundary values of the Stieltjes transform of a measure with a Lipschitz density

If a finite measure has a locally Lipschitz density `ρ` on an open set, then `∫ (x - z)⁻¹ dμ(x)` has
continuous boundary values there, and their imaginary part is `π ρ`. For the law of the free energy
this gives the boundary resolvent `r_free` of Section 1.1 and `Im r_free = π ρ₀`.
-/

@[expose] public section

namespace AndersonDiffusion.Shells

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

private lemma upper_half_plane_nhds_neBot (energy : ℝ) :
    NeBot (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) := by
  rw [← mem_closure_iff_nhdsWithin_neBot]
  apply Metric.mem_closure_iff.mpr
  intro epsilon hepsilon
  refine ⟨(energy : ℂ) + ((epsilon / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · change 0 < ((energy : ℂ) + ((epsilon / 2 : ℝ) : ℂ) * Complex.I).im
    simpa [Complex.add_im, Complex.mul_im] using half_pos hepsilon
  · have hdistance :
        dist ((energy : ℂ) + ((epsilon / 2 : ℝ) : ℂ) * Complex.I)
          (energy : ℂ) < epsilon := by
      calc
        dist ((energy : ℂ) + ((epsilon / 2 : ℝ) : ℂ) * Complex.I)
            (energy : ℂ) = epsilon / 2 := by
          simp [dist_eq_norm, abs_of_pos (half_pos hepsilon),
            abs_of_pos hepsilon, le_of_lt hepsilon]
        _ < epsilon := half_lt_self hepsilon
    first
    | exact hdistance
    | simpa only [dist_comm] using hdistance

/-- If a function has a limit at every real point of a set from the whole upper half-plane, then the
limits are a continuous function on the set. -/
private lemma continuousOn_of_upper_half_plane_limits
    (transform : ℂ → ℂ) (boundary : ℝ → ℂ) (domain : Set ℝ)
    (hlimit : ∀ energy ∈ domain,
      Tendsto transform
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
        (𝓝 (boundary energy))) :
    ContinuousOn boundary domain := by
  intro energy henergy
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro epsilon hepsilon
  obtain ⟨radius, hradius, hbound⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hlimit energy henergy)
      (epsilon / 2) (half_pos hepsilon)
  refine ⟨radius / 2, half_pos hradius, ?_⟩
  intro nearby hnearby hnearbyDistance
  letI : NeBot (𝓝[{point : ℂ | 0 < point.im}] (nearby : ℂ)) :=
    upper_half_plane_nhds_neBot nearby
  have hrealDistance :
      dist (nearby : ℂ) (energy : ℂ) < radius / 2 := by
    simpa [dist_eq_norm, ← Complex.ofReal_sub] using hnearbyDistance
  have hnear :
      ∀ᶠ point in 𝓝[{point : ℂ | 0 < point.im}] (nearby : ℂ),
        dist point (nearby : ℂ) < radius / 2 :=
    nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (nearby : ℂ) (half_pos hradius))
  have heventual :
      ∀ᶠ point in 𝓝[{point : ℂ | 0 < point.im}] (nearby : ℂ),
        dist (transform point) (boundary energy) ≤ epsilon / 2 := by
    filter_upwards [self_mem_nhdsWithin, hnear] with point hpoint hpointNear
    apply le_of_lt
    apply @hbound point hpoint
    calc
      dist point (energy : ℂ) ≤
          dist point (nearby : ℂ) + dist (nearby : ℂ) (energy : ℂ) :=
        dist_triangle _ _ _
      _ < radius / 2 + radius / 2 :=
        add_lt_add hpointNear hrealDistance
      _ = radius := add_halves radius
  have hboundaryBound :
      dist (boundary nearby) (boundary energy) ≤ epsilon / 2 :=
    le_of_tendsto
      ((hlimit nearby hnearby).dist tendsto_const_nhds) heventual
  exact lt_of_le_of_lt hboundaryBound (half_lt_self hepsilon)

/-- Every point of an open set has a closed interval around it on which a locally Lipschitz density
is Lipschitz. -/
private lemma locallyLipschitzOn_has_window
    (domain : Set ℝ) (hopen : IsOpen domain)
    (density : ℝ → ℝ) (hlocal : LocallyLipschitzOn domain density)
    (energy : ℝ) (henergy : energy ∈ domain) :
    ∃ radius : ℝ, 0 < radius ∧ ∃ constant : ℝ≥0,
      Icc (energy - 2 * radius) (energy + 2 * radius) ⊆ domain ∧
        LipschitzOnWith constant density
          (Icc (energy - 2 * radius) (energy + 2 * radius)) := by
  obtain ⟨constant, neighborhood, hneighborhood, hlipschitz⟩ := hlocal henergy
  have hneighborhood' : neighborhood ∈ 𝓝 energy := by
    simpa only [hopen.nhdsWithin_eq henergy] using hneighborhood
  obtain ⟨outerRadius, houterRadius, houterSubset⟩ :=
    Metric.mem_nhds_iff.mp
      (inter_mem hneighborhood' (hopen.mem_nhds henergy))
  have hclosedSubset :
      Icc (energy - 2 * (outerRadius / 4))
          (energy + 2 * (outerRadius / 4)) ⊆ neighborhood ∩ domain := by
    intro position hposition
    apply houterSubset
    change dist position energy < outerRadius
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hposition.1, hposition.2]
  refine ⟨outerRadius / 4, by linarith, constant, ?_, ?_⟩
  · intro position hposition
    exact (hclosedSubset hposition).2
  · exact hlipschitz.mono
      (fun position hposition => (hclosedSubset hposition).1)

/-- `|ρ(x) - ρ(Re z)| |x - z|⁻¹` is at most the Lipschitz constant of `ρ`. This also holds for real
`z`, with the convention `0⁻¹ = 0`. -/
private lemma lipschitz_cauchy_remainder_bound
    (density : ℝ → ℝ) (region : Set ℝ) (constant : ℝ≥0)
    (hlipschitz : LipschitzOnWith constant density region)
    (position : ℝ) (point : ℂ)
    (hposition : position ∈ region) (hreal : point.re ∈ region) :
    ‖((density position - density point.re : ℝ) : ℂ) *
        ((position : ℂ) - point)⁻¹‖ ≤ (constant : ℝ) := by
  by_cases hzero : (position : ℂ) - point = 0
  · rw [hzero, inv_zero, mul_zero, norm_zero]
    exact NNReal.coe_nonneg constant
  have hnorm : 0 < ‖(position : ℂ) - point‖ :=
    norm_pos_iff.mpr hzero
  have hdistance :
      dist (density position) (density point.re) ≤
        (constant : ℝ) * dist position point.re := by
    apply hlipschitz.dist_le_mul <;> assumption
  have hdensity :
      |density position - density point.re| ≤
        (constant : ℝ) * |position - point.re| := by
    simpa only [Real.dist_eq] using hdistance
  have hrealBound :
      |position - point.re| ≤ ‖(position : ℂ) - point‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using
      Complex.abs_re_le_norm ((position : ℂ) - point)
  calc
    ‖((density position - density point.re : ℝ) : ℂ) *
        ((position : ℂ) - point)⁻¹‖ =
        |density position - density point.re| /
          ‖(position : ℂ) - point‖ := by
      simp only [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, div_eq_mul_inv]
    _ ≤ ((constant : ℝ) * |position - point.re|) /
          ‖(position : ℂ) - point‖ :=
      div_le_div_of_nonneg_right hdensity (norm_nonneg _)
    _ ≤ ((constant : ℝ) * ‖(position : ℂ) - point‖) /
          ‖(position : ℂ) - point‖ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrealBound (NNReal.coe_nonneg constant))
        (norm_nonneg _)
    _ = (constant : ℝ) := by
      rw [mul_div_assoc, div_self (ne_of_gt hnorm), mul_one]

private lemma cauchy_kernel_aestronglyMeasurable
    (measure : Measure ℝ) (point : ℂ) :
    AEStronglyMeasurable
      (fun position : ℝ => ((position : ℂ) - point)⁻¹) measure := by
  exact
    ((Complex.continuous_ofReal.measurable.sub measurable_const).inv).aestronglyMeasurable

/-- The integral of `(ρ(x) - ρ(Re z)) (x - z)⁻¹` over an interval converges as `z` tends to its
centre. -/
private lemma lipschitz_cauchy_remainder_tendsto
    (density : ℝ → ℝ) (energy radius : ℝ) (constant : ℝ≥0)
    (hradius : 0 < radius)
    (hlipschitz : LipschitzOnWith constant density
      (Icc (energy - 2 * radius) (energy + 2 * radius))) :
    Tendsto
      (fun point : ℂ =>
        ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
          ((density position - density point.re : ℝ) : ℂ) *
            ((position : ℂ) - point)⁻¹)
      (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
      (𝓝 (∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
        ((density position - density energy : ℝ) : ℂ) *
          ((position : ℂ) - (energy : ℂ))⁻¹)) := by
  letI : IsFiniteMeasure
      (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) :=
    ⟨by simp⟩
  have henergyMem :
      energy ∈ Icc (energy - 2 * radius) (energy + 2 * radius) :=
    ⟨by linarith, by linarith⟩
  have hwindowNhds :
      Icc (energy - 2 * radius) (energy + 2 * radius) ∈ 𝓝 energy :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hdensityContinuous : ContinuousAt density energy :=
    (hlipschitz.continuousOn energy henergyMem).continuousAt hwindowNhds
  have hdensityMeas :
      AEStronglyMeasurable (fun position => (density position : ℂ))
        (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) :=
    (Complex.continuous_ofReal.comp_continuousOn
      hlipschitz.continuousOn).aestronglyMeasurable measurableSet_Icc
  have hpointLimit :
      Tendsto (fun point : ℂ => point)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
        (𝓝 (energy : ℂ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hrealLimit :
      Tendsto (fun point : ℂ => point.re)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
        (𝓝 energy) :=
    Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => (constant : ℝ))
  · apply Filter.Eventually.of_forall
    intro point
    have hnumMeas :
        AEStronglyMeasurable
          (fun position => (density position : ℂ) - (density point.re : ℂ))
          (volume.restrict
            (Icc (energy - 2 * radius) (energy + 2 * radius))) :=
      hdensityMeas.sub aestronglyMeasurable_const
    have hproduct :=
      hnumMeas.mul
        (cauchy_kernel_aestronglyMeasurable
          (volume.restrict
            (Icc (energy - 2 * radius) (energy + 2 * radius))) point)
    apply hproduct.congr
    filter_upwards [] with position
    simp only [Pi.mul_apply, Complex.ofReal_sub]
  · filter_upwards [hrealLimit hwindowNhds] with point hpoint
    filter_upwards [ae_restrict_mem measurableSet_Icc] with position hposition
    exact lipschitz_cauchy_remainder_bound density
      (Icc (energy - 2 * radius) (energy + 2 * radius))
      constant hlipschitz position point hposition hpoint
  · exact integrable_const _
  · have hne :
        ∀ᵐ position : ℝ ∂(volume.restrict
          (Icc (energy - 2 * radius) (energy + 2 * radius))),
          position ≠ energy := by
      apply ae_restrict_of_ae
      rw [ae_iff]
      simp
    filter_upwards [hne] with position hposition
    have hnonzero : (position : ℂ) - (energy : ℂ) ≠ 0 := by
      intro hequal
      exact hposition (Complex.ofReal_injective (sub_eq_zero.mp hequal))
    have hdensityLimit :
        Tendsto
          (fun point : ℂ =>
            ((density position - density point.re : ℝ) : ℂ))
          (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
          (𝓝 ((density position - density energy : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.sub (hdensityContinuous.tendsto.comp hrealLimit))
    exact hdensityLimit.mul
      ((tendsto_const_nhds.sub hpointLimit).inv₀ hnonzero)

/-- Outside an interval around `E` the kernel `(x - z)⁻¹` is bounded for `z` close to `E`. -/
private lemma cauchy_kernel_bound_off_window
    (energy radius position : ℝ) (point : ℂ)
    (hradius : 0 < radius)
    (hposition :
      position ∈ (Icc (energy - 2 * radius) (energy + 2 * radius))ᶜ)
    (hpoint : dist point (energy : ℂ) < radius) :
    ‖((position : ℂ) - point)⁻¹‖ ≤ radius⁻¹ := by
  have hfar : 2 * radius ≤ |position - energy| := by
    by_cases hleft : position < energy - 2 * radius
    · rw [abs_of_nonpos (by linarith : position - energy ≤ 0)]
      linarith
    · have hright : energy + 2 * radius < position := by
        by_contra hright
        exact hposition ⟨le_of_not_gt hleft, le_of_not_gt hright⟩
      rw [abs_of_nonneg (by linarith : 0 ≤ position - energy)]
      linarith
  have hfarNorm :
      2 * radius ≤ ‖(position : ℂ) - (energy : ℂ)‖ := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      using hfar
  have hpointNorm : ‖point - (energy : ℂ)‖ < radius := by
    simpa only [dist_eq_norm] using hpoint
  have htriangle :
      ‖(position : ℂ) - (energy : ℂ)‖ ≤
        ‖(position : ℂ) - point‖ + ‖point - (energy : ℂ)‖ := by
    calc
      ‖(position : ℂ) - (energy : ℂ)‖ =
          ‖((position : ℂ) - point) + (point - (energy : ℂ))‖ := by
        rw [sub_add_sub_cancel]
      _ ≤ ‖(position : ℂ) - point‖ + ‖point - (energy : ℂ)‖ :=
        norm_add_le _ _
  have hlower : radius ≤ ‖(position : ℂ) - point‖ := by
    linarith
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hradius hlower

/-- The integral of `(x - z)⁻¹` over the complement of an interval around `E` is continuous in `z`
at `E`. -/
private lemma stieltjes_complement_tendsto
    (measure : Measure ℝ) [IsFiniteMeasure measure]
    (energy radius : ℝ) (hradius : 0 < radius) :
    Tendsto
      (fun point : ℂ =>
        ∫ position in (Icc (energy - 2 * radius) (energy + 2 * radius))ᶜ,
          ((position : ℂ) - point)⁻¹ ∂measure)
      (𝓝 (energy : ℂ))
      (𝓝 (∫ position in
        (Icc (energy - 2 * radius) (energy + 2 * radius))ᶜ,
          ((position : ℂ) - (energy : ℂ))⁻¹ ∂measure)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ => radius⁻¹)
  · exact Filter.Eventually.of_forall
      (fun point => cauchy_kernel_aestronglyMeasurable _ point)
  · have hnear :
        ∀ᶠ point in 𝓝 (energy : ℂ), dist point (energy : ℂ) < radius :=
      Metric.ball_mem_nhds (energy : ℂ) hradius
    filter_upwards [hnear] with point hpoint
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with position hposition
    exact cauchy_kernel_bound_off_window energy radius position point
      hradius hposition hpoint
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with position hposition
    have hpositionNe : position ≠ energy := by
      intro hequal
      subst position
      exact hposition ⟨by linarith, by linarith⟩
    have hnonzero : (position : ℂ) - (energy : ℂ) ≠ 0 := by
      intro hequal
      exact hpositionNe (Complex.ofReal_injective (sub_eq_zero.mp hequal))
    exact (tendsto_const_nhds.sub tendsto_id).inv₀ hnonzero

/-- Integrating a real-valued function coerced to `ℂ` commutes with the coercion. -/
private lemma integral_complex_ofReal (measure : Measure ℝ) (func : ℝ → ℝ) :
    ∫ position, (func position : ℂ) ∂measure =
      ((∫ position, func position ∂measure : ℝ) : ℂ) := by
  have hsmul :
      (fun position : ℝ => (func position : ℂ)) =
        fun position : ℝ => func position • (1 : ℂ) := by
    funext position
    rw [Complex.real_smul, mul_one]
  rw [hsmul, integral_smul_const, Complex.real_smul, mul_one]

/-- The Cauchy kernel is integrable against any finite measure for `point.im > 0`. -/
private lemma cauchy_kernel_integrable
    (measure : Measure ℝ) [IsFiniteMeasure measure]
    (point : ℂ) (hpoint : 0 < point.im) :
    Integrable (fun position : ℝ => ((position : ℂ) - point)⁻¹) measure := by
  refine (integrable_const point.im⁻¹).mono'
    (cauchy_kernel_aestronglyMeasurable measure point) ?_
  apply Filter.Eventually.of_forall
  intro position
  have himLe : point.im ≤ ‖(position : ℂ) - point‖ := by
    have habs : |((position : ℂ) - point).im| ≤ ‖(position : ℂ) - point‖ :=
      Complex.abs_im_le_norm ((position : ℂ) - point)
    simpa only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg,
      abs_of_pos hpoint] using habs
  rw [norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hpoint himLe

/-- Split the Cauchy kernel into real and imaginary parts in the upper half-plane. -/
private lemma cauchy_kernel_eq_real_add_imag
    (position : ℝ) (point : ℂ) (hpoint : 0 < point.im) :
    ((position : ℂ) - point)⁻¹ =
      (((position - point.re) /
        ((position - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ) +
      ((point.im /
        ((position - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ) * Complex.I := by
  have himagSqPos : 0 < point.im ^ 2 := by
    rw [sq]
    exact mul_pos hpoint hpoint
  have hdenomPos : 0 < (position - point.re) ^ 2 + point.im ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) himagSqPos
  have hdenomNe : (position - point.re) ^ 2 + point.im ^ 2 ≠ 0 :=
    ne_of_gt hdenomPos
  have hnonzero : (position : ℂ) - point ≠ 0 := by
    intro hequal
    have him : ((position : ℂ) - point).im = 0 := by
      rw [hequal]
      simp
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, neg_eq_zero] at him
    linarith
  apply mul_left_cancel₀ hnonzero
  rw [mul_inv_cancel₀ hnonzero]
  apply Complex.ext
  · simp only [Complex.one_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_sub, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
    symm
    rw [neg_mul, sub_neg_eq_add,
      ← mul_div_assoc (position - point.re),
      ← mul_div_assoc point.im,
      ← add_div, ← sq (position - point.re), ← sq point.im, div_self hdenomNe]
  · simp only [Complex.one_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      zero_sub, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
    symm
    rw [neg_mul, ← mul_div_assoc (position - point.re),
      ← mul_div_assoc point.im, mul_comm point.im (position - point.re)]
    linarith

/-- A primitive of the real part of the Cauchy kernel. -/
private lemma cauchy_kernel_real_hasDerivAt
    (realPart imagPart position : ℝ) (himag : 0 < imagPart) :
    HasDerivAt
      (fun inputPos : ℝ =>
        (1 / 2 : ℝ) * Real.log ((inputPos - realPart) ^ 2 + imagPart ^ 2))
      ((position - realPart) / ((position - realPart) ^ 2 + imagPart ^ 2))
      position := by
  have himagSqPos : 0 < imagPart ^ 2 := by
    rw [sq]
    exact mul_pos himag himag
  have hdenomPos : 0 < (position - realPart) ^ 2 + imagPart ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) himagSqPos
  have hdenomNe : (position - realPart) ^ 2 + imagPart ^ 2 ≠ 0 :=
    ne_of_gt hdenomPos
  have hsub : HasDerivAt (fun inputPos : ℝ => inputPos - realPart) 1 position :=
    (hasDerivAt_id position).sub_const realPart
  have hsq :
      HasDerivAt (fun inputPos : ℝ => (inputPos - realPart) ^ 2)
        (2 * (position - realPart)) position := by
    have hmul := hsub.mul hsub
    have hfun :
        ((fun inputPos : ℝ => inputPos - realPart) *
          (fun inputPos : ℝ => inputPos - realPart)) =
          (fun inputPos : ℝ => (inputPos - realPart) ^ 2) := by
      funext inputPos
      simp only [Pi.mul_apply, sq]
    rw [hfun] at hmul
    have hderivEq :
        1 * (position - realPart) + (position - realPart) * 1 =
          2 * (position - realPart) := by
      linarith
    rwa [hderivEq] at hmul
  have hdenom :
      HasDerivAt (fun inputPos : ℝ => (inputPos - realPart) ^ 2 + imagPart ^ 2)
        (2 * (position - realPart)) position :=
    hsq.add_const (imagPart ^ 2)
  have hlog :=
    ((Real.hasDerivAt_log hdenomNe).comp position hdenom).const_mul (1 / 2 : ℝ)
  have hval :
      (1 / 2 : ℝ) *
          (((position - realPart) ^ 2 + imagPart ^ 2)⁻¹ *
            (2 * (position - realPart))) =
        (position - realPart) / ((position - realPart) ^ 2 + imagPart ^ 2) := by
    have hhalf : (1 / 2 : ℝ) * 2 = 1 := by linarith
    rw [mul_comm (((position - realPart) ^ 2 + imagPart ^ 2)⁻¹)
          (2 * (position - realPart)),
      mul_assoc (2 : ℝ) (position - realPart),
      ← mul_assoc (1 / 2 : ℝ) (2 : ℝ), hhalf, one_mul, ← div_eq_mul_inv]
  rwa [hval] at hlog

/-- A primitive of the imaginary part of the Cauchy kernel. -/
private lemma cauchy_kernel_imag_hasDerivAt
    (realPart imagPart position : ℝ) (himag : 0 < imagPart) :
    HasDerivAt
      (fun inputPos : ℝ => Real.arctan ((inputPos - realPart) / imagPart))
      (imagPart / ((position - realPart) ^ 2 + imagPart ^ 2))
      position := by
  have himagNe : imagPart ≠ 0 := ne_of_gt himag
  have himagSqPos : 0 < imagPart ^ 2 := by
    rw [sq]
    exact mul_pos himag himag
  have himagSqNe : imagPart ^ 2 ≠ 0 := ne_of_gt himagSqPos
  have hsub : HasDerivAt (fun inputPos : ℝ => inputPos - realPart) 1 position :=
    (hasDerivAt_id position).sub_const realPart
  have hdiv :
      HasDerivAt (fun inputPos : ℝ => (inputPos - realPart) / imagPart)
        (1 / imagPart) position :=
    hsub.div_const imagPart
  have harctan :=
    (Real.hasDerivAt_arctan ((position - realPart) / imagPart)).comp position hdiv
  have hval :
      1 / (1 + ((position - realPart) / imagPart) ^ 2) * (1 / imagPart) =
        imagPart / ((position - realPart) ^ 2 + imagPart ^ 2) := by
    have hsum :
        1 + ((position - realPart) / imagPart) ^ 2 =
          ((position - realPart) ^ 2 + imagPart ^ 2) / imagPart ^ 2 := by
      rw [div_pow, ← div_self himagSqNe, ← add_div, add_comm]
    have hcancel :
        (imagPart ^ 2 / ((position - realPart) ^ 2 + imagPart ^ 2)) * imagPart⁻¹ =
          imagPart / ((position - realPart) ^ 2 + imagPart ^ 2) := by
      generalize ((position - realPart) ^ 2 + imagPart ^ 2) = denom
      rw [div_eq_mul_inv, div_eq_mul_inv, sq imagPart,
        mul_assoc (imagPart * imagPart) denom⁻¹ imagPart⁻¹,
        mul_comm denom⁻¹ imagPart⁻¹,
        ← mul_assoc (imagPart * imagPart) imagPart⁻¹ denom⁻¹,
        mul_assoc imagPart imagPart imagPart⁻¹,
        mul_inv_cancel₀ himagNe, mul_one]
    rw [one_div, hsum, inv_div, one_div]
    exact hcancel
  rwa [hval] at harctan

/-- Explicit formula for the Cauchy kernel integral over a symmetric closed window. -/
private lemma cauchy_kernel_window_eq
    (energy radius : ℝ) (point : ℂ)
    (hradius : 0 < radius) (hpoint : 0 < point.im) :
    ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
        ((position : ℂ) - point)⁻¹ =
      (((1 / 2 : ℝ) *
          Real.log ((energy + 2 * radius - point.re) ^ 2 + point.im ^ 2) -
        (1 / 2 : ℝ) *
          Real.log ((energy - 2 * radius - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ) +
      ((Real.arctan ((energy + 2 * radius - point.re) / point.im) -
        Real.arctan ((energy - 2 * radius - point.re) / point.im) : ℝ) : ℂ) *
        Complex.I := by
  have hdenomCont :
      Continuous (fun position : ℝ => (position - point.re) ^ 2 + point.im ^ 2) :=
    ((continuous_id.sub continuous_const).pow 2).add continuous_const
  have hdenomNe :
      ∀ position : ℝ, (position - point.re) ^ 2 + point.im ^ 2 ≠ 0 := by
    intro position
    have himagSqPos : 0 < point.im ^ 2 := by
      rw [sq]
      exact mul_pos hpoint hpoint
    exact ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) himagSqPos)
  have hrealCont :
      Continuous
        (fun position : ℝ =>
          (position - point.re) / ((position - point.re) ^ 2 + point.im ^ 2)) :=
    (continuous_id.sub continuous_const).div hdenomCont hdenomNe
  have himagCont :
      Continuous
        (fun position : ℝ =>
          point.im / ((position - point.re) ^ 2 + point.im ^ 2)) :=
    continuous_const.div hdenomCont hdenomNe
  have hrealInt :
      Integrable
        (fun position : ℝ =>
          (((position - point.re) /
            ((position - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ))
        (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) :=
    (Complex.continuous_ofReal.comp hrealCont).continuousOn.integrableOn_Icc
  have himagInt :
      Integrable
        (fun position : ℝ =>
          ((point.im /
            ((position - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ) * Complex.I)
        (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) :=
    ((Complex.continuous_ofReal.comp himagCont).mul
      continuous_const).continuousOn.integrableOn_Icc
  have hrealEval :
      ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
          (position - point.re) / ((position - point.re) ^ 2 + point.im ^ 2) =
        (1 / 2 : ℝ) *
          Real.log ((energy + 2 * radius - point.re) ^ 2 + point.im ^ 2) -
        (1 / 2 : ℝ) *
          Real.log ((energy - 2 * radius - point.re) ^ 2 + point.im ^ 2) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le
        (by linarith : energy - 2 * radius ≤ energy + 2 * radius)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun position _ => cauchy_kernel_real_hasDerivAt point.re point.im position hpoint)
      (hrealCont.intervalIntegrable _ _)
  have himagEval :
      ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
          point.im / ((position - point.re) ^ 2 + point.im ^ 2) =
        Real.arctan ((energy + 2 * radius - point.re) / point.im) -
        Real.arctan ((energy - 2 * radius - point.re) / point.im) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le
        (by linarith : energy - 2 * radius ≤ energy + 2 * radius)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun position _ => cauchy_kernel_imag_hasDerivAt point.re point.im position hpoint)
      (himagCont.intervalIntegrable _ _)
  calc
    ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
        ((position : ℂ) - point)⁻¹
      = ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
          ((((position - point.re) /
            ((position - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ) +
          ((point.im /
            ((position - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ) * Complex.I) := by
        congr 1
        funext position
        exact cauchy_kernel_eq_real_add_imag position point hpoint
    _ = (∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
          (((position - point.re) /
            ((position - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ)) +
        (∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
          ((point.im /
            ((position - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ) * Complex.I) :=
        integral_add hrealInt himagInt
    _ = ((∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
          (position - point.re) /
            ((position - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ) +
        ((∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
          point.im /
            ((position - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ) * Complex.I := by
        rw [integral_mul_const, integral_complex_ofReal, integral_complex_ofReal]
    _ = (((1 / 2 : ℝ) *
          Real.log ((energy + 2 * radius - point.re) ^ 2 + point.im ^ 2) -
        (1 / 2 : ℝ) *
          Real.log ((energy - 2 * radius - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ) +
        ((Real.arctan ((energy + 2 * radius - point.re) / point.im) -
          Real.arctan ((energy - 2 * radius - point.re) / point.im) : ℝ) : ℂ) *
          Complex.I := by
        rw [hrealEval, himagEval]

/-- If a real function has a positive limit at a real point, its quotient by `Im z` tends to `+∞`
from the upper half-plane. -/
private lemma tendsto_div_im_atTop
    (numerator : ℂ → ℝ) (energy limitVal : ℝ) (hlimitPos : 0 < limitVal)
    (hnum : Tendsto numerator
      (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 limitVal)) :
    Tendsto (fun point : ℂ => numerator point / point.im)
      (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro bound
  let upper : ℝ := max bound 1
  have hupperPos : 0 < upper := lt_of_lt_of_le zero_lt_one (le_max_right bound 1)
  have hboundLe : bound ≤ upper := le_max_left bound 1
  have hhalfPos : 0 < limitVal / 2 := half_pos hlimitPos
  have hthreshPos : 0 < (limitVal / 2) / upper := div_pos hhalfPos hupperPos
  have hnumLarge :
      ∀ᶠ point in 𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ),
        limitVal / 2 < numerator point :=
    hnum (Ioi_mem_nhds (half_lt_self hlimitPos))
  have himagLimit :
      Tendsto (fun point : ℂ => point.im)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 (0 : ℝ)) := by
    have hcont :
        Tendsto (fun point : ℂ => point.im)
          (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
          (𝓝 ((energy : ℂ).im)) :=
      Complex.continuous_im.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [Complex.ofReal_im] at hcont
  have himagSmall :
      ∀ᶠ point in 𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ),
        point.im < (limitVal / 2) / upper :=
    himagLimit (Iio_mem_nhds hthreshPos)
  filter_upwards [self_mem_nhdsWithin, hnumLarge, himagSmall] with
    point hpointIm hpointNum hpointSmall
  have hpointImPos : 0 < point.im := hpointIm
  have hprodLt : point.im * upper < limitVal / 2 :=
    (lt_div_iff₀ hupperPos).mp hpointSmall
  have hmulLe : upper * point.im ≤ numerator point := by
    rw [mul_comm]
    exact le_of_lt (lt_trans hprodLt hpointNum)
  exact le_trans hboundLe ((le_div_iff₀ hpointImPos).mpr hmulLe)

/-- The integral of `(x - z)⁻¹` over an interval with the centre `E` tends to `iπ` as `z → E` in the
upper half-plane. -/
private lemma cauchy_kernel_window_tendsto
    (energy radius : ℝ) (hradius : 0 < radius) :
    Tendsto
      (fun point : ℂ =>
        ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
          ((position : ℂ) - point)⁻¹)
      (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
      (𝓝 ((Real.pi : ℂ) * Complex.I)) := by
  have hrealLimit :
      Tendsto (fun point : ℂ => point.re)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 energy) :=
    Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have himagLimit :
      Tendsto (fun point : ℂ => point.im)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 (0 : ℝ)) := by
    have hcont :
        Tendsto (fun point : ℂ => point.im)
          (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
          (𝓝 ((energy : ℂ).im)) :=
      Complex.continuous_im.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [Complex.ofReal_im] at hcont
  have htwoRadiusPos : 0 < 2 * radius := by linarith
  have hfourRadiusSqNe : (2 * radius) ^ 2 ≠ 0 := by
    rw [sq]
    exact ne_of_gt (mul_pos htwoRadiusPos htwoRadiusPos)
  have hrightNum :
      Tendsto (fun point : ℂ => energy + 2 * radius - point.re)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 (2 * radius)) := by
    have hsub :
        Tendsto (fun point : ℂ => energy + 2 * radius - point.re)
          (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
          (𝓝 (energy + 2 * radius - energy)) :=
      tendsto_const_nhds.sub hrealLimit
    have heq : energy + 2 * radius - energy = 2 * radius := by linarith
    rwa [heq] at hsub
  have hleftNegNum :
      Tendsto (fun point : ℂ => point.re - (energy - 2 * radius))
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 (2 * radius)) := by
    have hsub :
        Tendsto (fun point : ℂ => point.re - (energy - 2 * radius))
          (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
          (𝓝 (energy - (energy - 2 * radius))) :=
      hrealLimit.sub tendsto_const_nhds
    have heq : energy - (energy - 2 * radius) = 2 * radius := by linarith
    rwa [heq] at hsub
  have hrightArg :
      Tendsto
        (fun point : ℂ => (energy + 2 * radius - point.re) ^ 2 + point.im ^ 2)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
        (𝓝 ((2 * radius) ^ 2)) := by
    have hsum := (hrightNum.pow 2).add (himagLimit.pow 2)
    have heq : (2 * radius) ^ 2 + (0 : ℝ) ^ 2 = (2 * radius) ^ 2 := by
      simp [sq]
    rwa [heq] at hsum
  have hleftArg :
      Tendsto
        (fun point : ℂ => (energy - 2 * radius - point.re) ^ 2 + point.im ^ 2)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
        (𝓝 ((2 * radius) ^ 2)) := by
    have hdiff :
        Tendsto (fun point : ℂ => energy - 2 * radius - point.re)
          (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 (-(2 * radius))) := by
      have hsub :
          Tendsto (fun point : ℂ => energy - 2 * radius - point.re)
            (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
            (𝓝 (energy - 2 * radius - energy)) :=
        tendsto_const_nhds.sub hrealLimit
      have heq : energy - 2 * radius - energy = -(2 * radius) := by linarith
      rwa [heq] at hsub
    have hsum := (hdiff.pow 2).add (himagLimit.pow 2)
    have heq : (-(2 * radius)) ^ 2 + (0 : ℝ) ^ 2 = (2 * radius) ^ 2 := by
      simp [sq]
    rwa [heq] at hsum
  have hlogCont : ContinuousAt Real.log ((2 * radius) ^ 2) :=
    (Real.hasDerivAt_log hfourRadiusSqNe).continuousAt
  have hrightLog :
      Tendsto
        (fun point : ℂ =>
          (1 / 2 : ℝ) *
            Real.log ((energy + 2 * radius - point.re) ^ 2 + point.im ^ 2))
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
        (𝓝 ((1 / 2 : ℝ) * Real.log ((2 * radius) ^ 2))) :=
    tendsto_const_nhds.mul (hlogCont.tendsto.comp hrightArg)
  have hleftLog :
      Tendsto
        (fun point : ℂ =>
          (1 / 2 : ℝ) *
            Real.log ((energy - 2 * radius - point.re) ^ 2 + point.im ^ 2))
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
        (𝓝 ((1 / 2 : ℝ) * Real.log ((2 * radius) ^ 2))) :=
    tendsto_const_nhds.mul (hlogCont.tendsto.comp hleftArg)
  have hrealPartLimit :
      Tendsto
        (fun point : ℂ =>
          (1 / 2 : ℝ) *
            Real.log ((energy + 2 * radius - point.re) ^ 2 + point.im ^ 2) -
          (1 / 2 : ℝ) *
            Real.log ((energy - 2 * radius - point.re) ^ 2 + point.im ^ 2))
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self] using hrightLog.sub hleftLog
  have hrightArctan :
      Tendsto
        (fun point : ℂ => Real.arctan ((energy + 2 * radius - point.re) / point.im))
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_div_im_atTop _ energy (2 * radius) htwoRadiusPos hrightNum)
  have hleftNegArctan :
      Tendsto
        (fun point : ℂ => Real.arctan ((point.re - (energy - 2 * radius)) / point.im))
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_div_im_atTop _ energy (2 * radius) htwoRadiusPos hleftNegNum)
  have himagPartLimit :
      Tendsto
        (fun point : ℂ =>
          Real.arctan ((energy + 2 * radius - point.re) / point.im) -
          Real.arctan ((energy - 2 * radius - point.re) / point.im))
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 Real.pi) := by
    have hsum :
        Tendsto
          (fun point : ℂ =>
            Real.arctan ((energy + 2 * radius - point.re) / point.im) +
            Real.arctan ((point.re - (energy - 2 * radius)) / point.im))
          (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
          (𝓝 (Real.pi / 2 + Real.pi / 2)) :=
      hrightArctan.add hleftNegArctan
    rw [add_halves Real.pi] at hsum
    refine hsum.congr (fun point => ?_)
    have hargNeg :
        (energy - 2 * radius - point.re) / point.im =
          -((point.re - (energy - 2 * radius)) / point.im) := by
      rw [← neg_div]
      congr 1
      linarith
    rw [hargNeg, Real.arctan_neg, sub_neg_eq_add]
  have hrealComplex :
      Tendsto
        (fun point : ℂ =>
          (((1 / 2 : ℝ) *
            Real.log ((energy + 2 * radius - point.re) ^ 2 + point.im ^ 2) -
          (1 / 2 : ℝ) *
            Real.log ((energy - 2 * radius - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ))
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 (0 : ℂ)) := by
    have hcomp :
        Tendsto
          (fun point : ℂ =>
            (((1 / 2 : ℝ) *
              Real.log ((energy + 2 * radius - point.re) ^ 2 + point.im ^ 2) -
            (1 / 2 : ℝ) *
              Real.log ((energy - 2 * radius - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ))
          (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hrealPartLimit
    rwa [Complex.ofReal_zero] at hcomp
  have himagComplex :
      Tendsto
        (fun point : ℂ =>
          ((Real.arctan ((energy + 2 * radius - point.re) / point.im) -
            Real.arctan ((energy - 2 * radius - point.re) / point.im) : ℝ) : ℂ) *
            Complex.I)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
        (𝓝 ((Real.pi : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp himagPartLimit).mul
      tendsto_const_nhds
  have hsumComplex :
      Tendsto
        (fun point : ℂ =>
          (((1 / 2 : ℝ) *
            Real.log ((energy + 2 * radius - point.re) ^ 2 + point.im ^ 2) -
          (1 / 2 : ℝ) *
            Real.log ((energy - 2 * radius - point.re) ^ 2 + point.im ^ 2) : ℝ) : ℂ) +
          ((Real.arctan ((energy + 2 * radius - point.re) / point.im) -
            Real.arctan ((energy - 2 * radius - point.re) / point.im) : ℝ) : ℂ) *
            Complex.I)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
        (𝓝 ((Real.pi : ℂ) * Complex.I)) := by
    simpa only [zero_add] using hrealComplex.add himagComplex
  apply hsumComplex.congr'
  filter_upwards [self_mem_nhdsWithin] with point hpoint
  exact (cauchy_kernel_window_eq energy radius point hradius hpoint).symm

/-- The boundary value at `E` exists and has the imaginary part `π ρ(E)`, if `ρ` is Lipschitz on an
interval around `E`. -/
private lemma stieltjes_boundary_on_lipschitz_window
    (measure : Measure ℝ) [IsFiniteMeasure measure]
    (domain : Set ℝ) (density : ℝ → ℝ)
    (energy radius : ℝ) (constant : ℝ≥0)
    (hradius : 0 < radius)
    (hsubset : Icc (energy - 2 * radius) (energy + 2 * radius) ⊆ domain)
    (hlipschitz : LipschitzOnWith constant density
      (Icc (energy - 2 * radius) (energy + 2 * radius)))
    (hnonneg : ∀ position ∈
      Icc (energy - 2 * radius) (energy + 2 * radius), 0 ≤ density position)
    (hmeasure : measure.restrict domain =
      (volume.restrict domain).withDensity
        fun position => ENNReal.ofReal (density position)) :
    ∃ value : ℂ, value.im = Real.pi * density energy ∧
      Tendsto (fun point : ℂ => ∫ position, ((position : ℂ) - point)⁻¹ ∂measure)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 value) := by
  have hkernelBound :
      ∀ position ∈ Icc (energy - 2 * radius) (energy + 2 * radius),
        ∀ point : ℂ,
          point.re ∈ Icc (energy - 2 * radius) (energy + 2 * radius) →
            ‖((density position - density point.re : ℝ) : ℂ) *
                ((position : ℂ) - point)⁻¹‖ ≤ (constant : ℝ) := by
    intro position hposition point hpoint
    exact lipschitz_cauchy_remainder_bound density
      (Icc (energy - 2 * radius) (energy + 2 * radius))
      constant hlipschitz position point hposition hpoint
  have hmeasureWindow :
      measure.restrict (Icc (energy - 2 * radius) (energy + 2 * radius)) =
        (volume.restrict
          (Icc (energy - 2 * radius) (energy + 2 * radius))).withDensity
            (fun position => ENNReal.ofReal (density position)) := by
    calc
      measure.restrict (Icc (energy - 2 * radius) (energy + 2 * radius)) =
          (measure.restrict domain).restrict
            (Icc (energy - 2 * radius) (energy + 2 * radius)) :=
        (Measure.restrict_restrict_of_subset hsubset).symm
      _ = ((volume.restrict domain).withDensity
            (fun position => ENNReal.ofReal (density position))).restrict
              (Icc (energy - 2 * radius) (energy + 2 * radius)) := by
        rw [hmeasure]
      _ = (volume.restrict
            (Icc (energy - 2 * radius) (energy + 2 * radius))).withDensity
              (fun position => ENNReal.ofReal (density position)) := by
        rw [restrict_withDensity measurableSet_Icc,
          Measure.restrict_restrict_of_subset hsubset]
  have hremainderLimit :=
    lipschitz_cauchy_remainder_tendsto density energy radius constant
      hradius hlipschitz
  have hcomplementLimit :=
    stieltjes_complement_tendsto measure energy radius hradius
  letI : IsFiniteMeasure
      (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) :=
    ⟨by simp⟩
  have henergyMem :
      energy ∈ Icc (energy - 2 * radius) (energy + 2 * radius) :=
    ⟨by linarith, by linarith⟩
  have hwindowNhds :
      Icc (energy - 2 * radius) (energy + 2 * radius) ∈ 𝓝 energy :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hdensityContinuous : ContinuousAt density energy :=
    (hlipschitz.continuousOn energy henergyMem).continuousAt hwindowNhds
  have hrealLimit :
      Tendsto (fun point : ℂ => point.re)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 energy) :=
    Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdensityComplexLimit :
      Tendsto (fun point : ℂ => (density point.re : ℂ))
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
        (𝓝 (density energy : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hdensityContinuous.tendsto.comp hrealLimit)
  have hkernelLimit := cauchy_kernel_window_tendsto energy radius hradius
  have hcomplementLimitWithin :
      Tendsto
        (fun point : ℂ =>
          ∫ position in (Icc (energy - 2 * radius) (energy + 2 * radius))ᶜ,
            ((position : ℂ) - point)⁻¹ ∂measure)
        (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ))
        (𝓝 (∫ position in
          (Icc (energy - 2 * radius) (energy + 2 * radius))ᶜ,
            ((position : ℂ) - (energy : ℂ))⁻¹ ∂measure)) :=
    hcomplementLimit.mono_left nhdsWithin_le_nhds
  let remainderVal : ℂ :=
    ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
      ((density position - density energy : ℝ) : ℂ) *
        ((position : ℂ) - (energy : ℂ))⁻¹
  let complementVal : ℂ :=
    ∫ position in (Icc (energy - 2 * radius) (energy + 2 * radius))ᶜ,
      ((position : ℂ) - (energy : ℂ))⁻¹ ∂measure
  let value : ℂ :=
    (remainderVal + (density energy : ℂ) * ((Real.pi : ℂ) * Complex.I)) +
      complementVal
  refine ⟨value, ?_, ?_⟩
  · have hremReal :
        remainderVal =
          ((∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
            (density position - density energy) *
              (position - energy)⁻¹ : ℝ) : ℂ) := by
      have hfun :
          (fun position : ℝ =>
            ((density position - density energy : ℝ) : ℂ) *
              ((position : ℂ) - (energy : ℂ))⁻¹) =
          (fun position : ℝ =>
            (((density position - density energy) *
              (position - energy)⁻¹ : ℝ) : ℂ)) := by
        funext position
        simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub]
      dsimp only [remainderVal]
      rw [hfun]
      exact integral_complex_ofReal
        (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) _
    have hremIm : remainderVal.im = 0 := by
      rw [hremReal, Complex.ofReal_im]
    have hcompReal :
        complementVal =
          ((∫ position in (Icc (energy - 2 * radius) (energy + 2 * radius))ᶜ,
            (position - energy)⁻¹ ∂measure : ℝ) : ℂ) := by
      have hfun :
          (fun position : ℝ => ((position : ℂ) - (energy : ℂ))⁻¹) =
          (fun position : ℝ => (((position - energy)⁻¹ : ℝ) : ℂ)) := by
        funext position
        simp only [Complex.ofReal_inv, Complex.ofReal_sub]
      dsimp only [complementVal]
      rw [hfun]
      exact integral_complex_ofReal
        (measure.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))ᶜ) _
    have hcompIm : complementVal.im = 0 := by
      rw [hcompReal, Complex.ofReal_im]
    have hmainIm :
        ((density energy : ℂ) * ((Real.pi : ℂ) * Complex.I)).im =
          Real.pi * density energy := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, zero_mul, add_zero, sub_zero]
      exact mul_comm (density energy) Real.pi
    dsimp only [value]
    simp only [Complex.add_im, hremIm, hcompIm, hmainIm, zero_add, add_zero]
  · have hcombinedLimit :
        Tendsto
          (fun point : ℂ =>
            ((∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
                ((density position - density point.re : ℝ) : ℂ) *
                  ((position : ℂ) - point)⁻¹) +
              (density point.re : ℂ) *
                (∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
                  ((position : ℂ) - point)⁻¹)) +
            (∫ position in (Icc (energy - 2 * radius) (energy + 2 * radius))ᶜ,
              ((position : ℂ) - point)⁻¹ ∂measure))
          (𝓝[{point : ℂ | 0 < point.im}] (energy : ℂ)) (𝓝 value) :=
      (hremainderLimit.add (hdensityComplexLimit.mul hkernelLimit)).add
        hcomplementLimitWithin
    have hdensityMeas :
        AEStronglyMeasurable (fun position => (density position : ℂ))
          (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) :=
      (Complex.continuous_ofReal.comp_continuousOn
        hlipschitz.continuousOn).aestronglyMeasurable measurableSet_Icc
    let densityENN : ℝ → ℝ≥0∞ := fun position => ENNReal.ofReal (density position)
    have hdensityAEMeas :
        AEMeasurable densityENN
          (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((hlipschitz.continuousOn.aestronglyMeasurable
          measurableSet_Icc).aemeasurable)
    have hltTop :
        ∀ᵐ position ∂(volume.restrict
            (Icc (energy - 2 * radius) (energy + 2 * radius))),
          hdensityAEMeas.mk densityENN position < ⊤ := by
      filter_upwards [hdensityAEMeas.ae_eq_mk] with position hposition
      rw [← hposition]
      exact ENNReal.ofReal_lt_top
    have hmeasureWindow' :
        measure.restrict (Icc (energy - 2 * radius) (energy + 2 * radius)) =
          (volume.restrict
            (Icc (energy - 2 * radius) (energy + 2 * radius))).withDensity
              densityENN := hmeasureWindow
    apply hcombinedLimit.congr'
    filter_upwards [self_mem_nhdsWithin, hrealLimit hwindowNhds] with
      point hpointIm hpointReal
    have hremMeas :
        AEStronglyMeasurable
          (fun position =>
            ((density position - density point.re : ℝ) : ℂ) *
              ((position : ℂ) - point)⁻¹)
          (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) := by
      have hnumMeas :
          AEStronglyMeasurable
            (fun position => (density position : ℂ) - (density point.re : ℂ))
            (volume.restrict
              (Icc (energy - 2 * radius) (energy + 2 * radius))) :=
        hdensityMeas.sub aestronglyMeasurable_const
      have hproduct :=
        hnumMeas.mul
          (cauchy_kernel_aestronglyMeasurable
            (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius)))
            point)
      apply hproduct.congr
      filter_upwards [] with position
      simp only [Pi.mul_apply, Complex.ofReal_sub]
    have hremInt :
        Integrable
          (fun position =>
            ((density position - density point.re : ℝ) : ℂ) *
              ((position : ℂ) - point)⁻¹)
          (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) := by
      refine (integrable_const (constant : ℝ)).mono' hremMeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with position hposition
      exact hkernelBound position hposition point hpointReal
    have hkernelWindowInt :
        Integrable (fun position : ℝ => ((position : ℂ) - point)⁻¹)
          (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) :=
      cauchy_kernel_integrable
        (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius)))
        point hpointIm
    have hconstKernelInt :
        Integrable
          (fun position : ℝ => (density point.re : ℂ) * ((position : ℂ) - point)⁻¹)
          (volume.restrict (Icc (energy - 2 * radius) (energy + 2 * radius))) :=
      hkernelWindowInt.const_mul (density point.re : ℂ)
    have hsplitWindow :
        ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
            (density position : ℂ) * ((position : ℂ) - point)⁻¹ =
          (∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
            ((density position - density point.re : ℝ) : ℂ) *
              ((position : ℂ) - point)⁻¹) +
          (density point.re : ℂ) *
            (∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
              ((position : ℂ) - point)⁻¹) := by
      calc
        ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
            (density position : ℂ) * ((position : ℂ) - point)⁻¹
          = ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
              (((density position - density point.re : ℝ) : ℂ) *
                ((position : ℂ) - point)⁻¹ +
              (density point.re : ℂ) * ((position : ℂ) - point)⁻¹) := by
            congr 1
            funext position
            rw [Complex.ofReal_sub, sub_mul, sub_add_cancel]
        _ = (∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
              ((density position - density point.re : ℝ) : ℂ) *
                ((position : ℂ) - point)⁻¹) +
            (∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
              (density point.re : ℂ) * ((position : ℂ) - point)⁻¹) :=
            integral_add hremInt hconstKernelInt
        _ = (∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
              ((density position - density point.re : ℝ) : ℂ) *
                ((position : ℂ) - point)⁻¹) +
            (density point.re : ℂ) *
              (∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
                ((position : ℂ) - point)⁻¹) := by
            rw [integral_const_mul]
    have hmeasureIntegral :
        ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
            ((position : ℂ) - point)⁻¹ ∂measure =
          ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
            (density position : ℂ) * ((position : ℂ) - point)⁻¹ := by
      calc
        ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
            ((position : ℂ) - point)⁻¹ ∂measure
          = ∫ position, ((position : ℂ) - point)⁻¹
              ∂((volume.restrict
                (Icc (energy - 2 * radius) (energy + 2 * radius))).withDensity
                  densityENN) := by
            rw [hmeasureWindow']
        _ = ∫ position, ((position : ℂ) - point)⁻¹
              ∂((volume.restrict
                (Icc (energy - 2 * radius) (energy + 2 * radius))).withDensity
                  (hdensityAEMeas.mk densityENN)) := by
            rw [withDensity_congr_ae hdensityAEMeas.ae_eq_mk]
        _ = ∫ position,
              (hdensityAEMeas.mk densityENN position).toReal •
                ((position : ℂ) - point)⁻¹
              ∂(volume.restrict
                (Icc (energy - 2 * radius) (energy + 2 * radius))) := by
            rw [integral_withDensity_eq_integral_toReal_smul
              hdensityAEMeas.measurable_mk hltTop]
        _ = ∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
              (density position : ℂ) * ((position : ℂ) - point)⁻¹ := by
            apply integral_congr_ae
            filter_upwards [hdensityAEMeas.ae_eq_mk,
              ae_restrict_mem measurableSet_Icc] with position hposition hmem
            rw [← hposition]
            dsimp only [densityENN]
            rw [ENNReal.toReal_ofReal (hnonneg position hmem),
              Complex.real_smul]
    have hfullSplit :
        (∫ position in Icc (energy - 2 * radius) (energy + 2 * radius),
            ((position : ℂ) - point)⁻¹ ∂measure) +
          (∫ position in (Icc (energy - 2 * radius) (energy + 2 * radius))ᶜ,
            ((position : ℂ) - point)⁻¹ ∂measure) =
          ∫ position, ((position : ℂ) - point)⁻¹ ∂measure :=
      integral_add_compl measurableSet_Icc
        (cauchy_kernel_integrable measure point hpointIm)
    rw [← hsplitWindow, ← hmeasureIntegral, hfullSplit]

/-- The boundary value exists at every point of `U` and has the imaginary part `π ρ`. -/
private lemma stieltjes_boundary_pointwise
    (μ : Measure ℝ) [IsFiniteMeasure μ] (U : Set ℝ) (hU : IsOpen U)
    (ρ : ℝ → ℝ) (hρ : LocallyLipschitzOn U ρ)
    (hpos : ∀ x ∈ U, 0 ≤ ρ x)
    (hμ : μ.restrict U =
      (volume.restrict U).withDensity fun x => ENNReal.ofReal (ρ x))
    (energy : ℝ) (henergy : energy ∈ U) :
    ∃ value : ℂ, value.im = Real.pi * ρ energy ∧
      Tendsto (fun z : ℂ => ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
        (𝓝[{z : ℂ | 0 < z.im}] (energy : ℂ)) (𝓝 value) := by
  obtain ⟨radius, hradius, constant, hsubset, hlipschitz⟩ :=
    locallyLipschitzOn_has_window U hU ρ hρ energy henergy
  exact stieltjes_boundary_on_lipschitz_window μ U ρ energy radius constant
    hradius hsubset hlipschitz
    (fun position hposition => hpos position (hsubset hposition)) hμ

/-- If the finite measure `μ` has a locally Lipschitz density `ρ` on the open set `U`, then
`∫ (x - z)⁻¹ dμ(x)` has boundary values on `U` from the upper half-plane. They are continuous, and their
imaginary part is `π ρ`. -/
theorem stieltjes_boundary (μ : Measure ℝ) [IsFiniteMeasure μ] (U : Set ℝ) (hU : IsOpen U) (ρ : ℝ → ℝ)
    (hρ : LocallyLipschitzOn U ρ) (hpos : ∀ x ∈ U, 0 ≤ ρ x)
    (hμ : μ.restrict U = (volume.restrict U).withDensity fun x => ENNReal.ofReal (ρ x)) :
    ∃ b : ℝ → ℂ, ContinuousOn b U ∧ (∀ E ∈ U, (b E).im = Real.pi * ρ E) ∧
      ∀ E ∈ U, Tendsto (fun z : ℂ => ∫ x, ((x : ℂ) - z)⁻¹ ∂μ) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (b E)) := by
  classical
  have hpointwise : ∀ energy : ℝ, ∃ value : ℂ, energy ∈ U →
      value.im = Real.pi * ρ energy ∧
        Tendsto (fun z : ℂ => ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
          (𝓝[{z : ℂ | 0 < z.im}] (energy : ℂ)) (𝓝 value) := by
    intro energy
    by_cases henergy : energy ∈ U
    · obtain ⟨value, hvalue⟩ :=
        stieltjes_boundary_pointwise μ U hU ρ hρ hpos hμ energy henergy
      exact ⟨value, fun _ => hvalue⟩
    · exact ⟨0, fun hmembership => (henergy hmembership).elim⟩
  let boundary : ℝ → ℂ := fun energy => Classical.choose (hpointwise energy)
  have hboundary : ∀ energy ∈ U,
      (boundary energy).im = Real.pi * ρ energy ∧
        Tendsto (fun z : ℂ => ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
          (𝓝[{z : ℂ | 0 < z.im}] (energy : ℂ)) (𝓝 (boundary energy)) := by
    intro energy henergy
    exact Classical.choose_spec (hpointwise energy) henergy
  have hlimits : ∀ energy ∈ U,
      Tendsto (fun z : ℂ => ∫ x, ((x : ℂ) - z)⁻¹ ∂μ)
        (𝓝[{z : ℂ | 0 < z.im}] (energy : ℂ)) (𝓝 (boundary energy)) :=
    fun energy henergy => (hboundary energy henergy).2
  refine ⟨boundary, ?_, ?_, hlimits⟩
  · exact continuousOn_of_upper_half_plane_limits
      (fun z : ℂ => ∫ x, ((x : ℂ) - z)⁻¹ ∂μ) boundary U hlimits
  · intro energy henergy
    exact (hboundary energy henergy).1

end AndersonDiffusion.Shells
