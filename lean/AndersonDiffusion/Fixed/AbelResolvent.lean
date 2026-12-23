-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements

/-!
# The Abel average as an energy average of the resolvent

At the rate `η` the Abel average gives to every set of sites at most a constant times the energy
integral of the mean of `η |G(E+iη)_{x0}|²` over the set, plus a term of order `√η`. The proof is
Lemma 4.2 with an indicator function in place of the phase, as in the last display of the proof of
Proposition 5.4.
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-- The indicator of a set of sites is a contractive multiplier. -/
private theorem abel_resolvent_indicator_bound (sites : Set (Site d)) :
    ∀ position : Site d, ‖sites.indicator (fun _ => (1 : ℂ)) position‖ ≤ 1 := by
  classical
  intro position
  by_cases hPosition : position ∈ sites
  · simp only [Set.indicator_of_mem hPosition, norm_one, le_refl]
  · simp only [Set.indicator_of_notMem hPosition, norm_zero, zero_le_one]

/-- The squared norm of the indicator multiplier is the mass in the indicated sites. -/
private theorem abel_resolvent_indicator_norm_sq
    (sites : Set (Site d)) (packet : State d) :
    ‖mulOp (sites.indicator (fun _ => (1 : ℂ)))
        (abel_resolvent_indicator_bound sites) packet‖ ^ 2 =
      ∑' position : Site d,
        sites.indicator (fun position => ‖packet position‖ ^ 2) position := by
  classical
  rw [norm_sq_eq_tsum]
  apply tsum_congr
  intro position
  rw [mulOp_apply]
  by_cases hPosition : position ∈ sites
  · simp [Set.indicator_of_mem hPosition]
  · simp [Set.indicator_of_notMem hPosition]

/-- The multiplication by an indicator function has norm at most one. -/
private theorem abel_resolvent_indicator_norm_le (sites : Set (Site d)) :
    ‖mulOp (sites.indicator (fun _ => (1 : ℂ)))
        (abel_resolvent_indicator_bound sites)‖ ≤ 1 := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
  intro packet
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg packet)
  rw [abel_resolvent_indicator_norm_sq, norm_sq_eq_tsum]
  have hTerm :
      ∀ position : Site d,
        sites.indicator (fun position => ‖packet position‖ ^ 2) position ≤
          ‖packet position‖ ^ 2 := by
    intro position
    by_cases hPosition : position ∈ sites
    · simp only [Set.indicator_of_mem hPosition, le_refl]
    · simp only [Set.indicator_of_notMem hPosition]
      exact sq_nonneg _
  exact (drude_indicator_summable sites packet).tsum_le_tsum hTerm (summable_sq packet)

/-- The complex indicator-weighted sum is the real restricted mass, embedded in `ℂ`. -/
private theorem abel_resolvent_indicator_complex_mass
    (sites : Set (Site d)) (packet : State d) :
    (∑' position : Site d,
      sites.indicator (fun _ => (1 : ℂ)) position *
        ((‖packet position‖ ^ 2 : ℝ) : ℂ)) =
      ((∑' position : Site d,
        sites.indicator (fun position => ‖packet position‖ ^ 2) position : ℝ) : ℂ) := by
  classical
  calc
    (∑' position : Site d,
      sites.indicator (fun _ => (1 : ℂ)) position *
        ((‖packet position‖ ^ 2 : ℝ) : ℂ)) =
        ∑' position : Site d,
          ((sites.indicator (fun position => ‖packet position‖ ^ 2) position : ℝ) : ℂ) := by
      apply tsum_congr
      intro position
      by_cases hPosition : position ∈ sites
      · simp [Set.indicator_of_mem hPosition]
      · simp [Set.indicator_of_notMem hPosition]
    _ = _ := by
      first
      | exact (Complex.ofReal_tsum).symm
      | exact (Complex.ofReal_tsum _).symm
      | exact (Complex.ofReal_tsum
          (drude_indicator_summable sites packet)).symm
      | exact (Complex.ofRealCLM.map_tsum
          (drude_indicator_summable sites packet)).symm

/-- The Plancherel identity (4.1) for the vector `F(H) e₀` and an indicator function. -/
private theorem abel_resolvent_indicator_plancherel
    (coupling rate : ℝ) (hRate : 0 < rate)
    (configuration : Disorder d) (filterFunction : ℝ → ℂ)
    (sites : Set (Site d)) :
    (2 * (rate : ℂ) *
      ∫ time in Set.Ioi (0 : ℝ), (Real.exp (-(2 * rate * time)) : ℂ) *
        ∑' position : Site d,
          sites.indicator (fun _ => (1 : ℂ)) position *
            ((‖wave coupling filterFunction time configuration position‖ ^ 2 : ℝ) : ℂ)) =
      ((rate / Real.pi : ℝ) : ℂ) *
        ∫ energy : ℝ,
          ⟪resolventOp (hamiltonian coupling configuration)
              (energy + rate * Complex.I)
              (filterOp filterFunction (hamiltonian coupling configuration) (delta 0)),
            mulOp (sites.indicator (fun _ => (1 : ℂ)))
              (abel_resolvent_indicator_bound sites)
              (resolventOp (hamiltonian coupling configuration)
                (energy + rate * Complex.I)
                (filterOp filterFunction (hamiltonian coupling configuration)
                  (delta 0)))⟫_ℂ := by
  classical
  simp_rw [plancherel_tsum_mulOp
    (sites.indicator (fun _ => (1 : ℂ))) (abel_resolvent_indicator_bound sites)]
  rw [Complex.ofReal_div,
    ← plancherel_identity (hamiltonian_isSelfAdjoint coupling configuration) hRate]
  rfl

/-- For a coupling in `(0, 1]` and a filter with support in a compact interval: one number `M` bounds the
Hamiltonian by `M - 1` for every disorder, and the filter vanishes outside `[-M, M]`. -/
private theorem abel_resolvent_spectral_bound
    (coupling : ℝ) (hCoupling : 0 < coupling) (hCouplingOne : coupling ≤ 1)
    (filterFunction : ℝ → ℂ) (lowerEnergy upperEnergy : ℝ)
    (hSupport : tsupport filterFunction ⊆ Set.Icc lowerEnergy upperEnergy) :
    ∃ spectralBound : ℝ, 0 < spectralBound ∧
      (∀ configuration : Disorder d,
        ‖hamiltonian coupling configuration‖ ≤ spectralBound - 1) ∧
      ∀ energy : ℝ, spectralBound < |energy| → filterFunction energy = 0 := by
  let spectralBound : ℝ :=
    max (2 * (d : ℝ) + 2) (max (|lowerEnergy| + 1) (|upperEnergy| + 1))
  have hDimension : 2 * (d : ℝ) + 2 ≤ spectralBound := by
    exact le_max_left _ _
  have hLower : |lowerEnergy| + 1 ≤ spectralBound := by
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hUpper : |upperEnergy| + 1 ≤ spectralBound := by
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨spectralBound, ?_, ?_, ?_⟩
  · have hDimensionNonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  · intro configuration
    have hNorm := (hamiltonian_selfAdjoint coupling configuration).2
    rw [abs_of_pos hCoupling] at hNorm
    linarith
  · intro energy hEnergy
    apply image_eq_zero_of_notMem_tsupport
    intro hMem
    have hInterval := hSupport hMem
    have hEnergyAbs : |energy| ≤ spectralBound := by
      apply abs_le.mpr
      constructor
      · have hLowerAbs := neg_le_abs lowerEnergy
        linarith [hInterval.1]
      · have hUpperAbs := le_abs_self upperEnergy
        linarith [hInterval.2]
    exact (not_le_of_gt hEnergy) hEnergyAbs

/-- The bound (4.2) for one disorder, an indicator function and a filter with support in any compact
interval. -/
private theorem abel_resolvent_filter_replacement
    (coupling rate spectralBound : ℝ) (hRate : 0 < rate)
    (configuration : Disorder d)
    (filterFunction : ℝ → ℂ)
    (hFilterSmooth : ContDiff ℝ 1 filterFunction)
    (hFilterCompact : HasCompactSupport filterFunction)
    (lowerEnergy upperEnergy : ℝ)
    (hSupport : tsupport filterFunction ⊆ Set.Icc lowerEnergy upperEnergy)
    (hHamiltonian :
      ‖hamiltonian coupling configuration‖ ≤ spectralBound - 1)
    (hFilterFarZero :
      ∀ energy : ℝ, spectralBound < |energy| → filterFunction energy = 0)
    (sites : Set (Site d)) :
    ‖(2 * (rate : ℂ) *
        ∫ time in Set.Ioi (0 : ℝ),
          (Real.exp (-(2 * rate * time)) : ℂ) *
            ∑' position : Site d,
              sites.indicator (fun _ => (1 : ℂ)) position *
                ((‖wave coupling filterFunction time configuration position‖ ^ 2 : ℝ) : ℂ)) -
      ((rate / Real.pi : ℂ) *
        ∫ energy in Set.Icc lowerEnergy upperEnergy,
          ((‖filterFunction energy‖ ^ 2 : ℝ) : ℂ) *
            ∑' position : Site d,
              sites.indicator (fun _ => (1 : ℂ)) position *
                ((‖green (hamiltonian coupling configuration)
                  (energy + rate * Complex.I) 0 position‖ ^ 2 : ℝ) : ℂ))‖ ≤
      2 * supNorm filterFunction *
          √((2 * spectralBound * supNorm (deriv filterFunction) ^ 2 +
              2 * supNorm filterFunction ^ 2) / Real.pi * rate) +
        (2 * spectralBound * supNorm (deriv filterFunction) ^ 2 +
            2 * supNorm filterFunction ^ 2) / Real.pi * rate := by
  classical
  have hSelfAdjoint := hamiltonian_isSelfAdjoint coupling configuration
  have hFilterOutside :
      ∀ energy : ℝ, energy ∉ Set.Icc lowerEnergy upperEnergy →
        filterFunction energy = 0 := by
    intro energy hEnergy
    exact image_eq_zero_of_notMem_tsupport fun hMem => hEnergy (hSupport hMem)
  have hResolventMem := plancherel_memLp_resolvent hSelfAdjoint hRate
    (filterOp filterFunction (hamiltonian coupling configuration) (delta 0))
  obtain ⟨hMainMem, hMainBound⟩ :=
    plancherel_main_integral hSelfAdjoint hFilterSmooth.continuous hFilterCompact
      hRate (delta 0) (norm_delta 0)
  have hRemainderBound :=
    plancherel_remainder_integral hSelfAdjoint hHamiltonian hFilterSmooth
      hFilterCompact hFilterFarZero hRate (delta 0) (norm_delta 0)
      (hResolventMem.sub hMainMem)
  have hReplacement :=
    plancherel_replace
      (mulOp (sites.indicator (fun _ => (1 : ℂ)))
        (abel_resolvent_indicator_bound sites))
      (abel_resolvent_indicator_norm_le sites)
      hResolventMem hMainMem
      (by positivity : 0 ≤ rate / Real.pi)
      (plancherel_supNorm_nonneg filterFunction) hMainBound hRemainderBound
  have hMainEquality :
      ((rate / Real.pi : ℂ) *
        ∫ energy in Set.Icc lowerEnergy upperEnergy,
          ((‖filterFunction energy‖ ^ 2 : ℝ) : ℂ) *
            ∑' position : Site d,
              sites.indicator (fun _ => (1 : ℂ)) position *
                ((‖green (hamiltonian coupling configuration)
                  (energy + rate * Complex.I) 0 position‖ ^ 2 : ℝ) : ℂ)) =
        ((rate / Real.pi : ℝ) : ℂ) *
          ∫ energy : ℝ,
            ⟪filterFunction energy •
                resolventOp (hamiltonian coupling configuration)
                  (energy + rate * Complex.I) (delta 0),
              mulOp (sites.indicator (fun _ => (1 : ℂ)))
                (abel_resolvent_indicator_bound sites)
                (filterFunction energy •
                  resolventOp (hamiltonian coupling configuration)
                    (energy + rate * Complex.I) (delta 0))⟫_ℂ := by
    rw [Complex.ofReal_div, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1
      refine integral_congr_ae (.of_forall fun energy => ?_)
      have hEntries :
          ∀ position : Site d,
            green (hamiltonian coupling configuration)
                (energy + rate * Complex.I) 0 position =
              (resolventOp (hamiltonian coupling configuration)
                (energy + rate * Complex.I) (delta 0)) position :=
        fun position =>
          green_symm coupling configuration _
            (plancherel_resolvent_im_ne hRate energy) 0 position
      simp only [hEntries]
      rw [plancherel_tsum_mulOp
          (sites.indicator (fun _ => (1 : ℂ)))
          (abel_resolvent_indicator_bound sites),
        map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
        mul_comm ((starRingEnd ℂ) (filterFunction energy)),
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro energy hEnergy
      simp [hFilterOutside energy hEnergy]
  rw [abel_resolvent_indicator_plancherel coupling rate hRate configuration
    filterFunction sites, hMainEquality]
  refine hReplacement.trans_eq ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm rate]

/-- The error of (4.2) is at most a constant times `√η + η`. -/
private theorem abel_resolvent_replacement_error
    (filterBound remainder rate : ℝ)
    (hFilterBound : 0 ≤ filterBound) (hRemainder : 0 ≤ remainder)
    (hRate : 0 ≤ rate) :
    2 * filterBound * √(remainder * rate) + remainder * rate ≤
      (2 * filterBound * √remainder + remainder + 1) * (√rate + rate) := by
  rw [Real.sqrt_mul hRemainder]
  have hMainNonneg : 0 ≤ 2 * filterBound * √remainder := by positivity
  have hFirst :
      2 * filterBound * √remainder ≤
        2 * filterBound * √remainder + remainder + 1 := by
    linarith
  have hSecond :
      remainder ≤ 2 * filterBound * √remainder + remainder + 1 := by
    linarith
  calc
    2 * filterBound * (√remainder * √rate) + remainder * rate =
        (2 * filterBound * √remainder) * √rate + remainder * rate := by ring
    _ ≤ (2 * filterBound * √remainder + remainder + 1) * √rate +
        (2 * filterBound * √remainder + remainder + 1) * rate :=
      add_le_add
        (mul_le_mul_of_nonneg_right hFirst (Real.sqrt_nonneg rate))
        (mul_le_mul_of_nonneg_right hSecond hRate)
    _ = (2 * filterBound * √remainder + remainder + 1) * (√rate + rate) := by ring

/-- The resolvent of a self-adjoint operator is continuous along a horizontal line in the upper half-plane. -/
private theorem abel_resolvent_continuous_resolvent
    (hamiltonianOperator : Op d) (hSelfAdjoint : IsSelfAdjoint hamiltonianOperator)
    (rate : ℝ) (hRate : 0 < rate) :
    Continuous (fun energy : ℝ =>
      resolventOp hamiltonianOperator (energy + rate * Complex.I)) := by
  have hContinuous :
      Continuous (fun energy : ℝ =>
        hamiltonianOperator - ((energy : ℂ) + rate * Complex.I) • (1 : Op d)) := by
    fun_prop
  refine continuous_iff_continuousAt.mpr fun energy => ?_
  have hImaginary :
      ((energy : ℂ) + rate * Complex.I).im ≠ 0 := by
    simpa using hRate.ne'
  let inverseUnit : (Op d)ˣ :=
    ⟨_, _, mul_resolventOp_cancel hSelfAdjoint hImaginary,
      resolventOp_mul_cancel hSelfAdjoint hImaginary⟩
  exact (NormedRing.inverse_continuousAt inverseUnit).tendsto.comp
    (hContinuous.tendsto energy)

/-- A Green-function column entry is jointly measurable in energy and disorder. -/
private theorem abel_resolvent_green_measurable
    (coupling rate : ℝ) (hRate : 0 < rate) (position : Site d) :
    Measurable (fun parameters : ℝ × Disorder d =>
      green (hamiltonian coupling parameters.2)
        (parameters.1 + rate * Complex.I) position 0) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (energy : ℝ) (configuration : Disorder d) =>
      green (hamiltonian coupling configuration)
        (energy + rate * Complex.I) position 0) ?_ ?_
  · intro configuration
    simp_rw [green, ← inner_delta_left]
    exact continuous_const.inner
      ((abel_resolvent_continuous_resolvent
        (hamiltonian coupling configuration)
        (hamiltonian_isSelfAdjoint coupling configuration) rate hRate).clm_apply
          continuous_const)
  · intro energy
    exact (random_resolventOp d coupling
      (plancherel_resolvent_im_ne hRate energy)).1.1 position 0

/-- The mass `∑ |G(E+iη)_{x0}|²` over a set of sites is jointly measurable in energy and
disorder. -/
private theorem abel_resolvent_green_mass_measurable
    (coupling rate : ℝ) (hRate : 0 < rate) (sites : Set (Site d)) :
    Measurable (fun parameters : ℝ × Disorder d =>
      ∑' position : Site d,
        sites.indicator
          (fun position =>
            ‖green (hamiltonian coupling parameters.2)
              (parameters.1 + rate * Complex.I) position 0‖ ^ 2) position) := by
  classical
  refine Measurable.tsum fun position => ?_
  by_cases hPosition : position ∈ sites
  · simpa only [Set.indicator_of_mem hPosition] using
      (abel_resolvent_green_measurable coupling rate hRate position).norm.pow_const 2
  · simp only [Set.indicator_of_notMem hPosition]
    exact measurable_const

/-- At a positive rate `η` the restricted Green-function mass is nonnegative and at most `η⁻²`. -/
private theorem abel_resolvent_green_mass_bounds
    (coupling rate : ℝ) (hRate : 0 < rate) (sites : Set (Site d))
    (energy : ℝ) (configuration : Disorder d) :
    0 ≤ (∑' position : Site d,
      sites.indicator
        (fun position =>
          ‖green (hamiltonian coupling configuration)
            (energy + rate * Complex.I) position 0‖ ^ 2) position) ∧
      (∑' position : Site d,
        sites.indicator
          (fun position =>
            ‖green (hamiltonian coupling configuration)
              (energy + rate * Complex.I) position 0‖ ^ 2) position) ≤ rate⁻¹ ^ 2 := by
  classical
  let resolventOperator : Op d :=
    resolventOp (hamiltonian coupling configuration) (energy + rate * Complex.I)
  have hResolventBound : ‖resolventOperator‖ ≤ rate⁻¹ := by
    simpa [resolventOperator, abs_of_pos hRate] using
      norm_resolventOp_le (hamiltonian_isSelfAdjoint coupling configuration)
        (plancherel_resolvent_im_ne hRate energy)
  have hRestricted :
      (∑' position : Site d,
        sites.indicator
          (fun position =>
            ‖green (hamiltonian coupling configuration)
              (energy + rate * Complex.I) position 0‖ ^ 2) position) ≤
        ‖resolventOperator (delta 0)‖ ^ 2 := by
    change (∑' position : Site d,
      sites.indicator
        (fun position => ‖(resolventOperator (delta 0)) position‖ ^ 2) position) ≤
      ‖resolventOperator (delta 0)‖ ^ 2
    rw [norm_sq_eq_tsum]
    refine (drude_indicator_summable sites
      (resolventOperator (delta 0))).tsum_le_tsum ?_
        (summable_sq (resolventOperator (delta 0)))
    intro position
    by_cases hPosition : position ∈ sites
    · simp only [Set.indicator_of_mem hPosition, le_refl]
    · simp only [Set.indicator_of_notMem hPosition]
      exact sq_nonneg _
  constructor
  · apply tsum_nonneg
    intro position
    by_cases hPosition : position ∈ sites
    · simp only [Set.indicator_of_mem hPosition]
      exact sq_nonneg _
    · simp only [Set.indicator_of_notMem hPosition]
      exact le_rfl
  · refine hRestricted.trans ?_
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (resolventOperator.le_opNorm _).trans
      (by rw [norm_delta, mul_one]; exact hResolventBound)

/-- For a test function `F` and a positive rate, the mass over a set of sites, weighted by `|F(E)|²`, is at
most `‖F‖_∞²` times the mass. -/
private theorem abel_resolvent_filter_mass_le
    (coupling rate : ℝ) (hRate : 0 < rate)
    (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (sites : Set (Site d)) (energy : ℝ) (configuration : Disorder d) :
    ‖filterFunction energy‖ ^ 2 *
        (∑' position : Site d,
          sites.indicator
            (fun position =>
              ‖green (hamiltonian coupling configuration)
                (energy + rate * Complex.I) position 0‖ ^ 2) position) ≤
      supNorm filterFunction ^ 2 *
        (∑' position : Site d,
          sites.indicator
            (fun position =>
              ‖green (hamiltonian coupling configuration)
                (energy + rate * Complex.I) position 0‖ ^ 2) position) := by
  refine mul_le_mul_of_nonneg_right ?_
    (abel_resolvent_green_mass_bounds coupling rate hRate sites energy configuration).1
  exact pow_le_pow_left₀ (norm_nonneg _)
    (filterbounds_norm_le_supNorm hFilter energy) 2

/-- At a positive rate the Green mass on a bounded energy interval is integrable jointly in energy and
disorder. -/
private theorem abel_resolvent_green_mass_integrable
    (coupling rate : ℝ) (hRate : 0 < rate)
    (lowerEnergy upperEnergy : ℝ) (sites : Set (Site d)) :
    Integrable
      (fun parameters : ℝ × Disorder d =>
        ∑' position : Site d,
          sites.indicator
            (fun position =>
              ‖green (hamiltonian coupling parameters.2)
                (parameters.1 + rate * Complex.I) position 0‖ ^ 2) position)
      ((volume.restrict (Set.Icc lowerEnergy upperEnergy)).prod (disorder d)) := by
  haveI : IsFiniteMeasure
      ((volume : Measure ℝ).restrict (Set.Icc lowerEnergy upperEnergy)) := by
    constructor
    simp [Measure.restrict_apply_univ, Real.volume_Icc]
  refine (integrable_const
    (μ := (volume.restrict (Set.Icc lowerEnergy upperEnergy)).prod (disorder d))
    (rate⁻¹ ^ 2)).mono'
      (abel_resolvent_green_mass_measurable coupling rate hRate sites).aestronglyMeasurable ?_
  refine .of_forall fun parameters => ?_
  have hBounds := abel_resolvent_green_mass_bounds coupling rate hRate sites
    parameters.1 parameters.2
  rw [Real.norm_of_nonneg hBounds.1]
  exact hBounds.2

/-- For a test function `F` and a positive rate `η`, the mean of the weighted energy integral is at most
`‖F‖_∞²/π` times the energy integral of the mean of `η ∑ |G(E+iη)_{x0}|²` over the set. -/
private theorem abel_resolvent_spectral_average_le
    (coupling rate : ℝ) (hRate : 0 < rate)
    (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (lowerEnergy upperEnergy : ℝ) (sites : Set (Site d)) :
    (∫ configuration, (rate / Real.pi) *
      (∫ energy in Set.Icc lowerEnergy upperEnergy,
        ‖filterFunction energy‖ ^ 2 *
          ∑' position : Site d, sites.indicator
            (fun position =>
              ‖green (hamiltonian coupling configuration)
                (energy + rate * Complex.I) position 0‖ ^ 2) position)
      ∂disorder d) ≤
      (supNorm filterFunction ^ 2 / Real.pi) *
        (∫ energy in Set.Icc lowerEnergy upperEnergy,
          ∫ configuration, rate * ∑' position : Site d, sites.indicator
            (fun position =>
              ‖green (hamiltonian coupling configuration)
                (energy + rate * Complex.I) position 0‖ ^ 2) position
          ∂disorder d) := by
  let energyMeasure : Measure ℝ :=
    volume.restrict (Set.Icc lowerEnergy upperEnergy)
  let greenMass : ℝ × Disorder d → ℝ := fun parameters =>
    ∑' position : Site d,
      sites.indicator
        (fun position =>
          ‖green (hamiltonian coupling parameters.2)
            (parameters.1 + rate * Complex.I) position 0‖ ^ 2) position
  have hGreenMeasurable : Measurable greenMass :=
    abel_resolvent_green_mass_measurable coupling rate hRate sites
  have hGreenIntegrable :
      Integrable greenMass (energyMeasure.prod (disorder d)) :=
    abel_resolvent_green_mass_integrable coupling rate hRate
      lowerEnergy upperEnergy sites
  have hWeightedMeasurable :
      Measurable (fun parameters : ℝ × Disorder d =>
        ‖filterFunction parameters.1‖ ^ 2 * greenMass parameters) :=
    ((hFilter.smooth.continuous.measurable.comp measurable_fst).norm.pow_const 2).mul
      hGreenMeasurable
  have hWeightedIntegrable :
      Integrable
        (fun parameters : ℝ × Disorder d =>
          ‖filterFunction parameters.1‖ ^ 2 * greenMass parameters)
        (energyMeasure.prod (disorder d)) := by
    refine (hGreenIntegrable.const_mul (supNorm filterFunction ^ 2)).mono'
      hWeightedMeasurable.aestronglyMeasurable ?_
    refine .of_forall fun parameters => ?_
    have hNonneg : 0 ≤ greenMass parameters :=
      (abel_resolvent_green_mass_bounds coupling rate hRate sites
        parameters.1 parameters.2).1
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hNonneg)]
    exact abel_resolvent_filter_mass_le coupling rate hRate filterFunction hFilter
      sites parameters.1 parameters.2
  have hSwap :
      (∫ configuration,
        ∫ energy, ‖filterFunction energy‖ ^ 2 * greenMass (energy, configuration)
          ∂energyMeasure
        ∂disorder d) =
      ∫ energy,
        ∫ configuration, ‖filterFunction energy‖ ^ 2 * greenMass (energy, configuration)
          ∂disorder d
        ∂energyMeasure :=
    (integral_prod_symm _ hWeightedIntegrable).symm.trans
      (integral_prod _ hWeightedIntegrable)
  have hIntegrated :
      (∫ energy,
        ∫ configuration, ‖filterFunction energy‖ ^ 2 * greenMass (energy, configuration)
          ∂disorder d
        ∂energyMeasure) ≤
      supNorm filterFunction ^ 2 *
        (∫ energy, ∫ configuration, greenMass (energy, configuration) ∂disorder d
          ∂energyMeasure) := by
    calc
      (∫ energy,
        ∫ configuration, ‖filterFunction energy‖ ^ 2 * greenMass (energy, configuration)
          ∂disorder d
        ∂energyMeasure) =
          ∫ parameters, ‖filterFunction parameters.1‖ ^ 2 * greenMass parameters
            ∂(energyMeasure.prod (disorder d)) :=
        (integral_prod _ hWeightedIntegrable).symm
      _ ≤ ∫ parameters, supNorm filterFunction ^ 2 * greenMass parameters
          ∂(energyMeasure.prod (disorder d)) := by
        refine integral_mono hWeightedIntegrable
          (hGreenIntegrable.const_mul (supNorm filterFunction ^ 2)) ?_
        intro parameters
        exact abel_resolvent_filter_mass_le coupling rate hRate filterFunction hFilter
          sites parameters.1 parameters.2
      _ = supNorm filterFunction ^ 2 *
          ∫ parameters, greenMass parameters ∂(energyMeasure.prod (disorder d)) :=
        integral_const_mul _ _
      _ = supNorm filterFunction ^ 2 *
          (∫ energy, ∫ configuration, greenMass (energy, configuration) ∂disorder d
            ∂energyMeasure) := by
        rw [integral_prod _ hGreenIntegrable]
  change
    (∫ configuration, (rate / Real.pi) *
      ∫ energy, ‖filterFunction energy‖ ^ 2 * greenMass (energy, configuration)
        ∂energyMeasure
      ∂disorder d) ≤
    (supNorm filterFunction ^ 2 / Real.pi) *
      (∫ energy, ∫ configuration, rate * greenMass (energy, configuration)
        ∂disorder d ∂energyMeasure)
  rw [integral_const_mul, hSwap]
  calc
    (rate / Real.pi) *
        (∫ energy,
          ∫ configuration, ‖filterFunction energy‖ ^ 2 * greenMass (energy, configuration)
            ∂disorder d
          ∂energyMeasure) ≤
      (rate / Real.pi) *
        (supNorm filterFunction ^ 2 *
          (∫ energy, ∫ configuration, greenMass (energy, configuration) ∂disorder d
            ∂energyMeasure)) :=
      mul_le_mul_of_nonneg_left hIntegrated (by positivity)
    _ = (supNorm filterFunction ^ 2 / Real.pi) *
        (∫ energy, ∫ configuration, rate * greenMass (energy, configuration)
          ∂disorder d ∂energyMeasure) := by
      simp_rw [integral_const_mul]
      ring

/-- The mass of a set of sites is the indicator series of the law. -/
private theorem abel_resolvent_siteMass_eq (law : Site d → ℝ) (sites : Set (Site d)) :
    siteMass law sites = ∑' position : Site d, sites.indicator law position := by
  classical
  unfold siteMass
  first
  | rfl
  | exact tsum_subtype sites law
  | (refine tsum_congr fun position => ?_
     by_cases hPosition : position ∈ sites <;> simp [Set.indicator, hPosition])

private theorem abel_resolvent_avgLaw_eq
    (coupling : ℝ) (filterFunction : ℝ → ℂ)
    (hMass : 0 < avgMass d coupling filterFunction)
    (time : ℝ) (position : Site d) :
    avgLaw (d := d) coupling filterFunction time position =
      (avgMass d coupling filterFunction)⁻¹ *
        ∫ configuration,
          ‖wave coupling filterFunction time configuration position‖ ^ 2
          ∂disorder d := by
  unfold avgLaw
  first
  | rfl
  | rw [div_eq_inv_mul]
  | rw [integral_const_mul]
  | (simp only [div_eq_inv_mul, integral_const_mul, Complex.normSq_eq_norm_sq] <;> ring)
  | (simp only [hMass, hMass.ne', hMass.ne, ↓reduceIte, div_eq_inv_mul, integral_const_mul,
      Complex.normSq_eq_norm_sq] <;> ring)

private theorem abel_resolvent_abelLaw_eq
    (coupling rate : ℝ) (filterFunction : ℝ → ℂ)
    (hMass : 0 < avgMass d coupling filterFunction)
    (position : Site d) :
    abelLaw (d := d) coupling filterFunction rate position =
      2 * rate *
        ∫ time in Set.Ioi (0 : ℝ),
          Real.exp (-(2 * rate * time)) *
            avgLaw (d := d) coupling filterFunction time position := by
  unfold abelLaw
  first
  | rfl
  | (congr 1
     refine setIntegral_congr_fun measurableSet_Ioi fun time _ => ?_
     congr 2; ring)
  | (rw [← integral_const_mul]
     refine setIntegral_congr_fun measurableSet_Ioi fun time _ => ?_
     simp only [neg_mul, mul_assoc] <;> ring)
  | (rw [integral_Ici_eq_integral_Ioi]
     first
     | rfl
     | (congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun time _ => ?_
        congr 2; ring)
     | (rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun time _ => ?_
        simp only [neg_mul, mul_assoc] <;> ring))
  | (simp_rw [abel_resolvent_avgLaw_eq coupling filterFunction hMass]
     have hPush :
         ∀ time : ℝ,
           Real.exp (-(2 * rate * time)) *
               ((avgMass d coupling filterFunction)⁻¹ *
                 ∫ configuration,
                   ‖wave coupling filterFunction time configuration position‖ ^ 2
                   ∂disorder d) =
             (avgMass d coupling filterFunction)⁻¹ *
               (Real.exp (-(2 * rate * time)) *
                 ∫ configuration,
                   ‖wave coupling filterFunction time configuration position‖ ^ 2
                   ∂disorder d) :=
       fun _ => by ring
     simp_rw [hPush, integral_const_mul]
     ring)

/-- A countable sum over lattice sites and a Bochner integral can be exchanged for nonnegative measurable
terms whose sum converges at each point and is integrable. -/
private theorem abel_resolvent_hasSum_integral_nonneg
    {Domain : Type*} [MeasurableSpace Domain] {measure : Measure Domain}
    (term : Site d → Domain → ℝ)
    (hNonneg : ∀ position point, 0 ≤ term position point)
    (hMeasurable : ∀ position, Measurable (term position))
    (hSummable : ∀ point, Summable fun position => term position point)
    (hIntegrable : Integrable (fun point => ∑' position : Site d, term position point) measure) :
    HasSum (fun position : Site d => ∫ point, term position point ∂measure)
      (∫ point, (∑' position : Site d, term position point) ∂measure) := by
  have hTermIntegrable (position : Site d) : Integrable (term position) measure := by
    refine hIntegrable.mono' (hMeasurable position).aestronglyMeasurable
      (.of_forall fun point => ?_)
    rw [Real.norm_of_nonneg (hNonneg position point)]
    simpa using (hSummable point).sum_le_tsum ({position} : Finset (Site d))
      (fun other _ => hNonneg other point)
  have hTendsto :
      Tendsto
        (fun finiteSites : Finset (Site d) =>
          ∫ point, (∑ position ∈ finiteSites, term position point) ∂measure)
        atTop (𝓝 (∫ point, (∑' position : Site d, term position point) ∂measure)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun point => ∑' position : Site d, term position point)
      (.of_forall fun finiteSites =>
        (Finset.measurable_sum finiteSites fun position _ =>
          hMeasurable position).aestronglyMeasurable)
      (.of_forall fun finiteSites => .of_forall fun point => ?_)
      hIntegrable
      (.of_forall fun point => (hSummable point).hasSum)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun position _ => hNonneg position point)]
    exact (hSummable point).sum_le_tsum finiteSites (fun other _ => hNonneg other point)
  change Tendsto
    (fun finiteSites : Finset (Site d) =>
      ∑ position ∈ finiteSites, ∫ point, term position point ∂measure)
    atTop (𝓝 (∫ point, (∑' position : Site d, term position point) ∂measure))
  exact hTendsto.congr fun finiteSites =>
    integral_finset_sum finiteSites fun position _ => hTermIntegrable position

/-- For a positive rate the exponential Abel weight is integrable on `(0, ∞)`. -/
private theorem abel_resolvent_exp_integrable (rate : ℝ) (hRate : 0 < rate) :
    Integrable (fun time : ℝ => Real.exp (-(2 * rate * time)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hAntiContinuous :
      ContinuousOn (fun time : ℝ => -(2 * rate)⁻¹ * Real.exp (-(2 * rate * time)))
        (Set.Ici (0 : ℝ)) := by
    fun_prop
  have hAntiDeriv :
      ∀ time ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun timeVar : ℝ => -(2 * rate)⁻¹ * Real.exp (-(2 * rate * timeVar)))
          (Real.exp (-(2 * rate * time))) time := by
    intro time _
    have hInner : HasDerivAt (fun timeVar : ℝ => -(2 * rate * timeVar)) (-(2 * rate)) time := by
      have hMul : HasDerivAt (fun timeVar : ℝ => -(2 * rate) * timeVar) (-(2 * rate) * 1) time :=
        (hasDerivAt_id time).const_mul (-(2 * rate))
      rw [mul_one] at hMul
      have hFun : (fun timeVar : ℝ => -(2 * rate * timeVar)) =
          (fun timeVar : ℝ => -(2 * rate) * timeVar) := by
        funext timeVar
        ring
      rw [hFun]
      exact hMul
    have hScaled := hInner.exp.const_mul (-(2 * rate)⁻¹)
    convert hScaled using 1
    have hTwoRate : 2 * rate ≠ 0 := by positivity
    symm
    rw [mul_comm (Real.exp _), ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hTwoRate, one_mul]
  have hAntiTendsto :
      Tendsto (fun time : ℝ => -(2 * rate)⁻¹ * Real.exp (-(2 * rate * time)))
        atTop (𝓝 0) := by
    have hNeg : Tendsto (fun time : ℝ => -(2 * rate * time)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by positivity : (0 : ℝ) < 2 * rate))
    simpa using (Real.tendsto_exp_atBot.comp hNeg).const_mul (-(2 * rate)⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg (hAntiContinuous 0 le_rfl) hAntiDeriv
    (fun time _ => (Real.exp_pos _).le) hAntiTendsto

/-- For a test function `F` a filtered wavepacket entry is jointly measurable in time and disorder. -/
private theorem abel_resolvent_wave_measurable
    (coupling : ℝ) (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (position : Site d) :
    Measurable (fun parameters : ℝ × Disorder d =>
      wave coupling filterFunction parameters.1 parameters.2 position) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (time : ℝ) (configuration : Disorder d) =>
      wave coupling filterFunction time configuration position) ?_ ?_
  · intro configuration
    have hEvolCont : Continuous (evol (hamiltonian coupling configuration)) :=
      continuous_iff_continuousAt.mpr fun time =>
        ((evolution_group coupling configuration).2.2 time).continuousAt
    have hWaveCont :
        Continuous (fun time : ℝ => wave coupling filterFunction time configuration) :=
      hEvolCont.clm_apply continuous_const
    simp_rw [← inner_delta_left]
    exact continuous_const.inner hWaveCont
  · intro time
    exact Fields.wave_meas coupling time hFilter position

/-- For a test function `F` the restricted wavepacket mass is jointly measurable in time and disorder. -/
private theorem abel_resolvent_wave_mass_measurable
    (coupling : ℝ) (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (sites : Set (Site d)) :
    Measurable (fun parameters : ℝ × Disorder d =>
      ∑' position : Site d,
        sites.indicator
          (fun position =>
            ‖wave coupling filterFunction parameters.1 parameters.2 position‖ ^ 2)
          position) := by
  classical
  refine Measurable.tsum fun position => ?_
  by_cases hPosition : position ∈ sites
  · simpa only [Set.indicator_of_mem hPosition] using
      (abel_resolvent_wave_measurable coupling filterFunction hFilter position).norm.pow_const 2
  · simp only [Set.indicator_of_notMem hPosition]
    exact measurable_const

/-- For a test function `F` the restricted wavepacket mass is nonnegative and at most `supNorm F ^ 2`, at
every time and for every disorder. -/
private theorem abel_resolvent_wave_mass_bounds
    (coupling : ℝ) (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (sites : Set (Site d)) (time : ℝ) (configuration : Disorder d) :
    0 ≤ (∑' position : Site d,
      sites.indicator
        (fun position =>
          ‖wave coupling filterFunction time configuration position‖ ^ 2)
        position) ∧
      (∑' position : Site d,
        sites.indicator
          (fun position =>
            ‖wave coupling filterFunction time configuration position‖ ^ 2)
          position) ≤ supNorm filterFunction ^ 2 := by
  classical
  constructor
  · apply tsum_nonneg
    intro position
    by_cases hPosition : position ∈ sites
    · simp only [Set.indicator_of_mem hPosition]
      exact sq_nonneg _
    · simp only [Set.indicator_of_notMem hPosition]
      exact le_rfl
  · refine (drude_mass_le coupling sites time configuration).trans ?_
    have hWaveNorm :
        ‖filterOp filterFunction (hamiltonian coupling configuration) (delta 0)‖ ≤
          supNorm filterFunction :=
      ((filterOp filterFunction (hamiltonian coupling configuration)).le_opNorm (delta 0)).trans
        (by
          rw [norm_delta, mul_one]
          exact filterbounds_norm_filterOp_le_supNorm hFilter
            (hamiltonian_isSelfAdjoint coupling configuration))
    exact pow_le_pow_left₀ (norm_nonneg _) hWaveNorm 2

/-- For each site, the averaged position law is measurable in time. -/
private theorem abel_resolvent_avgLaw_measurable
    (coupling : ℝ) (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (hMass : 0 < avgMass d coupling filterFunction)
    (position : Site d) :
    Measurable (fun time : ℝ => avgLaw (d := d) coupling filterFunction time position) := by
  have hIntegralMeasurable :
      Measurable (fun time : ℝ =>
        ∫ configuration,
          ‖wave coupling filterFunction time configuration position‖ ^ 2 ∂disorder d) :=
    ((abel_resolvent_wave_measurable coupling filterFunction hFilter
      position).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hRewrite :
      (fun time : ℝ => avgLaw (d := d) coupling filterFunction time position) =
        fun time : ℝ =>
          (avgMass d coupling filterFunction)⁻¹ *
            ∫ configuration,
              ‖wave coupling filterFunction time configuration position‖ ^ 2 ∂disorder d := by
    ext time
    exact abel_resolvent_avgLaw_eq coupling filterFunction hMass time position
  rw [hRewrite]
  exact hIntegralMeasurable.const_mul _

/-- The mass that `avgLaw` gives to a set of sites is the normalized mean of the mass of the
wavepacket in the set. -/
private theorem abel_resolvent_avgLaw_hasSum
    (coupling : ℝ) (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (hMass : 0 < avgMass d coupling filterFunction)
    (sites : Set (Site d)) (time : ℝ) :
    HasSum (sites.indicator (avgLaw (d := d) coupling filterFunction time))
      ((avgMass d coupling filterFunction)⁻¹ *
        ∫ configuration,
          ∑' position : Site d,
            sites.indicator
              (fun position =>
                ‖wave coupling filterFunction time configuration position‖ ^ 2)
              position
          ∂disorder d) := by
  classical
  let term : Site d → Disorder d → ℝ := fun position configuration =>
    sites.indicator
      (fun position =>
        ‖wave coupling filterFunction time configuration position‖ ^ 2)
      position
  have hNonneg (position : Site d) (configuration : Disorder d) :
      0 ≤ term position configuration := by
    dsimp only [term]
    by_cases hPosition : position ∈ sites
    · simp only [Set.indicator_of_mem hPosition]
      exact sq_nonneg _
    · simp only [Set.indicator_of_notMem hPosition]
      exact le_rfl
  have hMeasurable (position : Site d) : Measurable (term position) := by
    dsimp only [term]
    by_cases hPosition : position ∈ sites
    · simpa only [Set.indicator_of_mem hPosition] using
        (Fields.wave_meas coupling time hFilter position).norm.pow_const 2
    · simp only [Set.indicator_of_notMem hPosition]
      exact measurable_const
  have hSummable (configuration : Disorder d) :
      Summable fun position => term position configuration :=
    drude_indicator_summable sites (wave coupling filterFunction time configuration)
  have hIntegrable :
      Integrable (fun configuration => ∑' position : Site d, term position configuration)
        (disorder d) := by
    refine (integrable_const (supNorm filterFunction ^ 2)).mono'
      (Measurable.tsum hMeasurable).aestronglyMeasurable (.of_forall fun configuration => ?_)
    have hBounds := abel_resolvent_wave_mass_bounds coupling filterFunction hFilter sites
      time configuration
    rw [Real.norm_of_nonneg hBounds.1]
    exact hBounds.2
  have hScaled :=
    (abel_resolvent_hasSum_integral_nonneg term hNonneg hMeasurable hSummable
      hIntegrable).mul_left (avgMass d coupling filterFunction)⁻¹
  convert hScaled using 1
  ext position
  dsimp only [term]
  by_cases hPosition : position ∈ sites
  · simp only [Set.indicator_of_mem hPosition]
    exact abel_resolvent_avgLaw_eq coupling filterFunction hMass time position
  · simp only [Set.indicator_of_notMem hPosition, integral_zero, mul_zero]

/-- At each time, `m` times the averaged mass of a set of sites is the mean of the mass of the
wavepacket in the set. -/
private theorem abel_resolvent_siteMass_avgLaw
    (coupling : ℝ) (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (hMass : 0 < avgMass d coupling filterFunction)
    (sites : Set (Site d)) (time : ℝ) :
    avgMass d coupling filterFunction *
        siteMass (avgLaw (d := d) coupling filterFunction time) sites =
      ∫ configuration,
        ∑' position : Site d,
          sites.indicator
            (fun position =>
              ‖wave coupling filterFunction time configuration position‖ ^ 2)
            position
        ∂disorder d := by
  rw [abel_resolvent_siteMass_eq,
    (abel_resolvent_avgLaw_hasSum coupling filterFunction hFilter hMass sites time).tsum_eq,
    mul_inv_cancel_left₀ hMass.ne']

/-- The Abel mass of a set of sites is the Laplace average of its fixed-time averaged mass. -/
private theorem abel_resolvent_siteMass_abelLaw
    (coupling rate : ℝ) (hRate : 0 < rate)
    (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (hMass : 0 < avgMass d coupling filterFunction)
    (sites : Set (Site d)) :
    siteMass (abelLaw (d := d) coupling filterFunction rate) sites =
      2 * rate *
        ∫ time in Set.Ioi (0 : ℝ),
          Real.exp (-(2 * rate * time)) *
            siteMass (avgLaw (d := d) coupling filterFunction time) sites := by
  classical
  let timeMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let term : Site d → ℝ → ℝ := fun position time =>
    Real.exp (-(2 * rate * time)) *
      sites.indicator (avgLaw (d := d) coupling filterFunction time) position
  have hAvgNonneg (time : ℝ) (position : Site d) :
      0 ≤ avgLaw (d := d) coupling filterFunction time position := by
    rw [abel_resolvent_avgLaw_eq coupling filterFunction hMass time position]
    exact mul_nonneg (inv_nonneg.mpr hMass.le) (integral_nonneg fun _ => sq_nonneg _)
  have hNonneg (position : Site d) (time : ℝ) : 0 ≤ term position time := by
    dsimp only [term]
    refine mul_nonneg (Real.exp_pos _).le ?_
    by_cases hPosition : position ∈ sites
    · simp only [Set.indicator_of_mem hPosition]
      exact hAvgNonneg time position
    · simp only [Set.indicator_of_notMem hPosition]
      exact le_rfl
  have hMeasurable (position : Site d) : Measurable (term position) := by
    dsimp only [term]
    have hExpMeas : Measurable fun time : ℝ => Real.exp (-(2 * rate * time)) := by fun_prop
    refine hExpMeas.mul ?_
    by_cases hPosition : position ∈ sites
    · simpa only [Set.indicator_of_mem hPosition] using
        abel_resolvent_avgLaw_measurable coupling filterFunction hFilter hMass position
    · simp only [Set.indicator_of_notMem hPosition]
      exact measurable_const
  have hSummable (time : ℝ) : Summable fun position => term position time :=
    (abel_resolvent_avgLaw_hasSum coupling filterFunction hFilter hMass sites
      time).summable.mul_left (Real.exp (-(2 * rate * time)))
  have hSumEq (time : ℝ) :
      (∑' position : Site d, term position time) =
        Real.exp (-(2 * rate * time)) *
          siteMass (avgLaw (d := d) coupling filterFunction time) sites := by
    dsimp only [term]
    rw [tsum_mul_left, abel_resolvent_siteMass_eq]
  have hMassBound (time : ℝ) :
      siteMass (avgLaw (d := d) coupling filterFunction time) sites ≤
        (avgMass d coupling filterFunction)⁻¹ * supNorm filterFunction ^ 2 := by
    rw [abel_resolvent_siteMass_eq,
      (abel_resolvent_avgLaw_hasSum coupling filterFunction hFilter hMass sites time).tsum_eq]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hMass.le)
    have hWaveIntegrable :
        Integrable
          (fun configuration : Disorder d =>
            ∑' position : Site d,
              sites.indicator
                (fun position =>
                  ‖wave coupling filterFunction time configuration position‖ ^ 2)
                position)
          (disorder d) := by
      refine (integrable_const (supNorm filterFunction ^ 2)).mono'
        (Measurable.tsum fun position => ?_).aestronglyMeasurable
        (.of_forall fun configuration => ?_)
      · by_cases hPosition : position ∈ sites
        · simpa only [Set.indicator_of_mem hPosition] using
            (Fields.wave_meas coupling time hFilter position).norm.pow_const 2
        · simp only [Set.indicator_of_notMem hPosition]
          exact measurable_const
      · have hBounds := abel_resolvent_wave_mass_bounds coupling filterFunction hFilter sites
          time configuration
        rw [Real.norm_of_nonneg hBounds.1]
        exact hBounds.2
    have hMono := integral_mono hWaveIntegrable
      (integrable_const (supNorm filterFunction ^ 2))
      (fun configuration =>
        (abel_resolvent_wave_mass_bounds coupling filterFunction hFilter sites
          time configuration).2)
    simpa using hMono
  have hIntegrable :
      Integrable (fun time : ℝ => ∑' position : Site d, term position time) timeMeasure := by
    refine ((abel_resolvent_exp_integrable rate hRate).mul_const
      ((avgMass d coupling filterFunction)⁻¹ * supNorm filterFunction ^ 2)).mono'
      (Measurable.tsum hMeasurable).aestronglyMeasurable (.of_forall fun time => ?_)
    have hSumNonneg : 0 ≤ ∑' position : Site d, term position time :=
      tsum_nonneg fun position => hNonneg position time
    rw [Real.norm_of_nonneg hSumNonneg, hSumEq time]
    exact mul_le_mul_of_nonneg_left (hMassBound time) (Real.exp_pos _).le
  have hSwap :=
    (abel_resolvent_hasSum_integral_nonneg term hNonneg hMeasurable hSummable hIntegrable).tsum_eq
  have hTermRewrite (position : Site d) :
      sites.indicator (abelLaw (d := d) coupling filterFunction rate) position =
        2 * rate * ∫ time, term position time ∂timeMeasure := by
    dsimp only [term, timeMeasure]
    by_cases hPosition : position ∈ sites
    · simp only [Set.indicator_of_mem hPosition]
      exact abel_resolvent_abelLaw_eq coupling rate filterFunction hMass position
    · simp only [Set.indicator_of_notMem hPosition, mul_zero, integral_zero]
  rw [abel_resolvent_siteMass_eq]
  calc
    (∑' position : Site d,
        sites.indicator (abelLaw (d := d) coupling filterFunction rate) position) =
        ∑' position : Site d, 2 * rate * ∫ time, term position time ∂timeMeasure :=
      tsum_congr hTermRewrite
    _ = 2 * rate * ∑' position : Site d, ∫ time, term position time ∂timeMeasure :=
      tsum_mul_left
    _ = 2 * rate * ∫ time, (∑' position : Site d, term position time) ∂timeMeasure := by
      rw [hSwap]
    _ = 2 * rate *
          ∫ time, Real.exp (-(2 * rate * time)) *
            siteMass (avgLaw (d := d) coupling filterFunction time) sites ∂timeMeasure := by
      congr 1
      exact integral_congr_ae (.of_forall hSumEq)

/-- Fubini exchanges the time and disorder integrals of the damped restricted wavepacket mass. -/
private theorem abel_resolvent_time_disorder_swap
    (coupling rate : ℝ) (hRate : 0 < rate)
    (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (sites : Set (Site d)) :
    2 * rate *
      (∫ time in Set.Ioi (0 : ℝ),
        Real.exp (-(2 * rate * time)) *
          ∫ configuration,
            ∑' position : Site d,
              sites.indicator
                (fun position =>
                  ‖wave coupling filterFunction time configuration position‖ ^ 2)
                position
            ∂disorder d) =
      ∫ configuration, 2 * rate *
        (∫ time in Set.Ioi (0 : ℝ),
          Real.exp (-(2 * rate * time)) *
            ∑' position : Site d,
              sites.indicator
                (fun position =>
                  ‖wave coupling filterFunction time configuration position‖ ^ 2)
                position)
        ∂disorder d := by
  let timeMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let integrand : ℝ × Disorder d → ℝ := fun parameters =>
    Real.exp (-(2 * rate * parameters.1)) *
      ∑' position : Site d,
        sites.indicator
          (fun position =>
            ‖wave coupling filterFunction parameters.1 parameters.2 position‖ ^ 2)
          position
  have hExpMeas :
      Measurable (fun parameters : ℝ × Disorder d => Real.exp (-(2 * rate * parameters.1))) := by
    fun_prop
  have hMeasurable : Measurable integrand :=
    hExpMeas.mul (abel_resolvent_wave_mass_measurable coupling filterFunction hFilter sites)
  have hDominator :
      Integrable (fun parameters : ℝ × Disorder d =>
        Real.exp (-(2 * rate * parameters.1)) * supNorm filterFunction ^ 2)
        (timeMeasure.prod (disorder d)) := by
    have hDomMeas :
        AEStronglyMeasurable
          (fun parameters : ℝ × Disorder d =>
            Real.exp (-(2 * rate * parameters.1)) * supNorm filterFunction ^ 2)
          (timeMeasure.prod (disorder d)) :=
      (hExpMeas.mul measurable_const).aestronglyMeasurable
    rw [integrable_prod_iff hDomMeas]
    refine ⟨.of_forall fun time => ?_, ?_⟩
    · change Integrable (fun _ : Disorder d =>
          Real.exp (-(2 * rate * time)) * supNorm filterFunction ^ 2) (disorder d)
      exact integrable_const _
    · change Integrable (fun time : ℝ =>
          ∫ _ : Disorder d,
            ‖Real.exp (-(2 * rate * time)) * supNorm filterFunction ^ 2‖ ∂disorder d) timeMeasure
      have hNormEq :
          (fun time : ℝ =>
            ∫ _ : Disorder d,
              ‖Real.exp (-(2 * rate * time)) * supNorm filterFunction ^ 2‖ ∂disorder d) =
            fun time : ℝ =>
              Real.exp (-(2 * rate * time)) * supNorm filterFunction ^ 2 := by
        funext time
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
          integral_const]
        simp
      rw [hNormEq]
      exact (abel_resolvent_exp_integrable rate hRate).mul_const (supNorm filterFunction ^ 2)
  have hIntegrable : Integrable integrand (timeMeasure.prod (disorder d)) := by
    refine hDominator.mono' hMeasurable.aestronglyMeasurable (.of_forall fun parameters => ?_)
    have hBounds := abel_resolvent_wave_mass_bounds coupling filterFunction hFilter sites
      parameters.1 parameters.2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hBounds.1)]
    exact mul_le_mul_of_nonneg_left hBounds.2 (Real.exp_pos _).le
  have hSwap :
      (∫ time, ∫ configuration, integrand (time, configuration) ∂disorder d ∂timeMeasure) =
        ∫ configuration, ∫ time, integrand (time, configuration) ∂timeMeasure ∂disorder d :=
    (integral_prod _ hIntegrable).symm.trans (integral_prod_symm _ hIntegrable)
  rw [integral_const_mul]
  congr 1
  calc
    (∫ time, Real.exp (-(2 * rate * time)) *
        ∫ configuration,
          ∑' position : Site d,
            sites.indicator
              (fun position =>
                ‖wave coupling filterFunction time configuration position‖ ^ 2)
              position
          ∂disorder d
        ∂timeMeasure) =
        ∫ time, ∫ configuration, integrand (time, configuration) ∂disorder d ∂timeMeasure := by
      refine integral_congr_ae (.of_forall fun time => ?_)
      exact (integral_const_mul _ _).symm
    _ = ∫ configuration, ∫ time, integrand (time, configuration) ∂timeMeasure ∂disorder d :=
      hSwap

/-- `m` times the Abel mass of a set of sites is the mean of the Laplace average of the mass of the
wavepacket in the set. -/
private theorem abel_resolvent_abel_mass_identity
    (coupling rate : ℝ) (hRate : 0 < rate)
    (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (hMass : 0 < avgMass d coupling filterFunction)
    (sites : Set (Site d)) :
    avgMass d coupling filterFunction *
        siteMass (abelLaw (d := d) coupling filterFunction rate) sites =
      ∫ configuration, 2 * rate *
        (∫ time in Set.Ioi (0 : ℝ),
          Real.exp (-(2 * rate * time)) *
            ∑' position : Site d,
              sites.indicator
                (fun position =>
                  ‖wave coupling filterFunction time configuration position‖ ^ 2)
                position)
        ∂disorder d := by
  calc
    avgMass d coupling filterFunction *
        siteMass (abelLaw (d := d) coupling filterFunction rate) sites =
        avgMass d coupling filterFunction *
          (2 * rate *
            ∫ time in Set.Ioi (0 : ℝ),
              Real.exp (-(2 * rate * time)) *
                siteMass (avgLaw (d := d) coupling filterFunction time) sites) := by
      rw [abel_resolvent_siteMass_abelLaw coupling rate hRate filterFunction hFilter hMass sites]
    _ = 2 * rate *
          ∫ time in Set.Ioi (0 : ℝ),
            Real.exp (-(2 * rate * time)) *
              (avgMass d coupling filterFunction *
                siteMass (avgLaw (d := d) coupling filterFunction time) sites) := by
      rw [mul_left_comm, ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun time _ => ?_
      ring
    _ = 2 * rate *
          ∫ time in Set.Ioi (0 : ℝ),
            Real.exp (-(2 * rate * time)) *
              ∫ configuration,
                ∑' position : Site d,
                  sites.indicator
                    (fun position =>
                      ‖wave coupling filterFunction time configuration position‖ ^ 2)
                    position
                ∂disorder d := by
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun time _ => ?_
      rw [abel_resolvent_siteMass_avgLaw coupling filterFunction hFilter hMass sites time]
    _ = ∫ configuration, 2 * rate *
          (∫ time in Set.Ioi (0 : ℝ),
            Real.exp (-(2 * rate * time)) *
              ∑' position : Site d,
                sites.indicator
                  (fun position =>
                    ‖wave coupling filterFunction time configuration position‖ ^ 2)
                  position)
          ∂disorder d :=
      abel_resolvent_time_disorder_swap coupling rate hRate filterFunction hFilter sites

/-- For a test function `F` with positive averaged mass `m` and a positive rate: if for every disorder the
Laplace average is at most the energy integral plus an error, then `m` times the Abel mass is at most the mean
of the energy integral plus this error. -/
private theorem abel_resolvent_real_average
    (coupling rate : ℝ) (hRate : 0 < rate)
    (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (hMass : 0 < avgMass d coupling filterFunction)
    (lowerEnergy upperEnergy : ℝ)
    (sites : Set (Site d))
    (errorBound : ℝ)
    (hReplacement : ∀ configuration : Disorder d,
      2 * rate *
        (∫ time in Set.Ioi (0 : ℝ),
          Real.exp (-(2 * rate * time)) *
            ∑' position : Site d,
              sites.indicator
                (fun position =>
                  ‖wave coupling filterFunction time configuration position‖ ^ 2)
                position) ≤
        (rate / Real.pi) *
          (∫ energy in Set.Icc lowerEnergy upperEnergy,
            ‖filterFunction energy‖ ^ 2 *
              ∑' position : Site d,
                sites.indicator
                  (fun position =>
                    ‖green (hamiltonian coupling configuration)
                      (energy + rate * Complex.I) position 0‖ ^ 2)
                  position) + errorBound) :
    avgMass d coupling filterFunction *
        siteMass (abelLaw (d := d) coupling filterFunction rate) sites ≤
      (∫ configuration, (rate / Real.pi) *
        (∫ energy in Set.Icc lowerEnergy upperEnergy,
          ‖filterFunction energy‖ ^ 2 *
            ∑' position : Site d, sites.indicator
              (fun position =>
                ‖green (hamiltonian coupling configuration)
                  (energy + rate * Complex.I) position 0‖ ^ 2) position)
        ∂disorder d) + errorBound := by
  classical
  let energyMeasure : Measure ℝ :=
    volume.restrict (Set.Icc lowerEnergy upperEnergy)
  let greenMass : ℝ × Disorder d → ℝ := fun parameters =>
    ∑' position : Site d,
      sites.indicator
        (fun position =>
          ‖green (hamiltonian coupling parameters.2)
            (parameters.1 + rate * Complex.I) position 0‖ ^ 2) position
  let timeMass : Disorder d → ℝ := fun configuration =>
    2 * rate *
      (∫ time in Set.Ioi (0 : ℝ),
        Real.exp (-(2 * rate * time)) *
          ∑' position : Site d,
            sites.indicator
              (fun position =>
                ‖wave coupling filterFunction time configuration position‖ ^ 2)
              position)
  let spectralMass : Disorder d → ℝ := fun configuration =>
    (rate / Real.pi) *
      (∫ energy, ‖filterFunction energy‖ ^ 2 * greenMass (energy, configuration)
        ∂energyMeasure)
  have hGreenIntegrable :
      Integrable greenMass (energyMeasure.prod (disorder d)) :=
    abel_resolvent_green_mass_integrable coupling rate hRate
      lowerEnergy upperEnergy sites
  have hWeightedMeasurable :
      Measurable (fun parameters : ℝ × Disorder d =>
        ‖filterFunction parameters.1‖ ^ 2 * greenMass parameters) :=
    ((hFilter.smooth.continuous.measurable.comp measurable_fst).norm.pow_const 2).mul
      (abel_resolvent_green_mass_measurable coupling rate hRate sites)
  have hWeightedIntegrable :
      Integrable
        (fun parameters : ℝ × Disorder d =>
          ‖filterFunction parameters.1‖ ^ 2 * greenMass parameters)
        (energyMeasure.prod (disorder d)) := by
    refine (hGreenIntegrable.const_mul (supNorm filterFunction ^ 2)).mono'
      hWeightedMeasurable.aestronglyMeasurable ?_
    refine .of_forall fun parameters => ?_
    have hNonneg : 0 ≤ greenMass parameters :=
      (abel_resolvent_green_mass_bounds coupling rate hRate sites
        parameters.1 parameters.2).1
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hNonneg)]
    exact abel_resolvent_filter_mass_le coupling rate hRate filterFunction hFilter
      sites parameters.1 parameters.2
  have hMainIntegrable : Integrable spectralMass (disorder d) := by
    first
    | exact hWeightedIntegrable.integral_prod_right.const_mul (rate / Real.pi)
    | exact hWeightedIntegrable.prod_swap.integral_prod_left.const_mul (rate / Real.pi)
  have hTimeNonneg (configuration : Disorder d) : 0 ≤ timeMass configuration := by
    dsimp only [timeMass]
    refine mul_nonneg (mul_nonneg (by norm_num) hRate.le) ?_
    apply integral_nonneg
    intro time
    refine mul_nonneg (Real.exp_pos _).le ?_
    apply tsum_nonneg
    intro position
    by_cases hPosition : position ∈ sites
    · simp only [Set.indicator_of_mem hPosition]
      exact sq_nonneg _
    · simp only [Set.indicator_of_notMem hPosition]
      exact le_rfl
  have hComparison (configuration : Disorder d) :
      timeMass configuration ≤ spectralMass configuration + errorBound :=
    hReplacement configuration
  rw [abel_resolvent_abel_mass_identity coupling rate hRate
    filterFunction hFilter hMass sites]
  change (∫ configuration, timeMass configuration ∂disorder d) ≤
    (∫ configuration, spectralMass configuration ∂disorder d) + errorBound
  calc
    (∫ configuration, timeMass configuration ∂disorder d) ≤
        ∫ configuration, spectralMass configuration + errorBound ∂disorder d := by
      by_cases hTimeIntegrable : Integrable timeMass (disorder d)
      · exact integral_mono hTimeIntegrable
          (hMainIntegrable.add (integrable_const errorBound)) hComparison
      · rw [integral_undef hTimeIntegrable]
        exact integral_nonneg fun configuration =>
          (hTimeNonneg configuration).trans (hComparison configuration)
    _ = (∫ configuration, spectralMass configuration ∂disorder d) + errorBound := by
      rw [integral_add hMainIntegrable (integrable_const errorBound)]
      simp

/-- A uniform bound for the error of the filter replacement gives an upper bound for the Abel mass
by the mean of the energy integral with the weight `|F(E)|²`. -/
private theorem abel_resolvent_quenched_average
    (coupling rate : ℝ) (hRate : 0 < rate)
    (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (hMass : 0 < avgMass d coupling filterFunction)
    (lowerEnergy upperEnergy : ℝ)
    (sites : Set (Site d))
    (errorBound : ℝ) (hErrorBound : 0 ≤ errorBound)
    (hReplacement : ∀ configuration : Disorder d,
      ‖(2 * (rate : ℂ) *
          ∫ time in Set.Ioi (0 : ℝ),
            (Real.exp (-(2 * rate * time)) : ℂ) *
              ∑' position : Site d,
                sites.indicator (fun _ => (1 : ℂ)) position *
                  ((‖wave coupling filterFunction time configuration position‖ ^ 2 : ℝ) : ℂ)) -
        ((rate / Real.pi : ℂ) *
          ∫ energy in Set.Icc lowerEnergy upperEnergy,
            ((‖filterFunction energy‖ ^ 2 : ℝ) : ℂ) *
              ∑' position : Site d,
                sites.indicator (fun _ => (1 : ℂ)) position *
                  ((‖green (hamiltonian coupling configuration)
                    (energy + rate * Complex.I) 0 position‖ ^ 2 : ℝ) : ℂ))‖ ≤
        errorBound) :
    avgMass d coupling filterFunction *
        siteMass (abelLaw (d := d) coupling filterFunction rate) sites ≤
      (∫ configuration, (rate / Real.pi) *
        (∫ energy in Set.Icc lowerEnergy upperEnergy,
          ‖filterFunction energy‖ ^ 2 *
            ∑' position : Site d, sites.indicator
              (fun position =>
                ‖green (hamiltonian coupling configuration)
                  (energy + rate * Complex.I) position 0‖ ^ 2) position)
        ∂disorder d) + errorBound := by
  classical
  apply abel_resolvent_real_average coupling rate hRate filterFunction hFilter hMass
    lowerEnergy upperEnergy sites errorBound
  intro configuration
  have hTimeCast (time : ℝ) :=
    abel_resolvent_indicator_complex_mass sites
      (wave coupling filterFunction time configuration)
  have hGreenCast (energy : ℝ) :
      (∑' position : Site d,
        sites.indicator (fun _ => (1 : ℂ)) position *
          ((‖green (hamiltonian coupling configuration)
            (energy + rate * Complex.I) 0 position‖ ^ 2 : ℝ) : ℂ)) =
        ((∑' position : Site d,
          sites.indicator
            (fun position =>
              ‖green (hamiltonian coupling configuration)
                (energy + rate * Complex.I) position 0‖ ^ 2) position : ℝ) : ℂ) := by
    have hEntries :
        ∀ position : Site d,
          green (hamiltonian coupling configuration)
              (energy + rate * Complex.I) 0 position =
            (resolventOp (hamiltonian coupling configuration)
              (energy + rate * Complex.I) (delta 0)) position :=
      fun position =>
        green_symm coupling configuration _
          (plancherel_resolvent_im_ne hRate energy) 0 position
    simp_rw [hEntries]
    exact abel_resolvent_indicator_complex_mass sites
      (resolventOp (hamiltonian coupling configuration)
        (energy + rate * Complex.I) (delta 0))
  have hComplex := hReplacement configuration
  simp_rw [hTimeCast, hGreenCast] at hComplex
  have hReal :
      |2 * rate *
          (∫ time in Set.Ioi (0 : ℝ),
            Real.exp (-(2 * rate * time)) *
              ∑' position : Site d,
                sites.indicator
                  (fun position =>
                    ‖wave coupling filterFunction time configuration position‖ ^ 2)
                  position) -
        (rate / Real.pi) *
          (∫ energy in Set.Icc lowerEnergy upperEnergy,
            ‖filterFunction energy‖ ^ 2 *
              ∑' position : Site d,
                sites.indicator
                  (fun position =>
                    ‖green (hamiltonian coupling configuration)
                      (energy + rate * Complex.I) position 0‖ ^ 2)
                  position)| ≤ errorBound := by
    have hTwoRate :
        (2 : ℂ) * (rate : ℂ) = ((2 * rate : ℝ) : ℂ) := by
      norm_num [Complex.ofReal_mul]
    rw [hTwoRate] at hComplex
    simpa only [← Complex.ofReal_mul, integral_complex_ofReal,
      ← Complex.ofReal_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] using hComplex
  have hDifference := (le_abs_self _).trans hReal
  linarith only [hDifference]

/-- A uniform bound for the error of the filter replacement gives an upper bound for the Abel mass
by the energy integral of the mean of `η ∑ |G(E+iη)_{x0}|²`. The squared filter is replaced by its
supremum. -/
private theorem abel_resolvent_average_replacement
    (coupling rate : ℝ) (hRate : 0 < rate)
    (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (hMass : 0 < avgMass d coupling filterFunction)
    (lowerEnergy upperEnergy : ℝ) (hEnergyOrder : lowerEnergy < upperEnergy)
    (hSupport : tsupport filterFunction ⊆ Set.Icc lowerEnergy upperEnergy)
    (sites : Set (Site d))
    (errorBound : ℝ) (hErrorBound : 0 ≤ errorBound)
    (hReplacement : ∀ configuration : Disorder d,
      ‖(2 * (rate : ℂ) *
          ∫ time in Set.Ioi (0 : ℝ),
            (Real.exp (-(2 * rate * time)) : ℂ) *
              ∑' position : Site d,
                sites.indicator (fun _ => (1 : ℂ)) position *
                  ((‖wave coupling filterFunction time configuration position‖ ^ 2 : ℝ) : ℂ)) -
        ((rate / Real.pi : ℂ) *
          ∫ energy in Set.Icc lowerEnergy upperEnergy,
            ((‖filterFunction energy‖ ^ 2 : ℝ) : ℂ) *
              ∑' position : Site d,
                sites.indicator (fun _ => (1 : ℂ)) position *
                  ((‖green (hamiltonian coupling configuration)
                    (energy + rate * Complex.I) 0 position‖ ^ 2 : ℝ) : ℂ))‖ ≤
        errorBound) :
    siteMass (abelLaw (d := d) coupling filterFunction rate) sites ≤
      (supNorm filterFunction ^ 2 /
          (Real.pi * avgMass d coupling filterFunction)) *
        (∫ energy in Set.Icc lowerEnergy upperEnergy,
          ∫ configuration, rate * ∑' site : Site d, sites.indicator
            (fun position =>
              ‖green (hamiltonian coupling configuration)
                (energy + rate * Complex.I) position 0‖ ^ 2) site ∂disorder d) +
        (avgMass d coupling filterFunction)⁻¹ * errorBound := by
  have hQuenched :=
    abel_resolvent_quenched_average coupling rate hRate filterFunction hFilter hMass
      lowerEnergy upperEnergy sites errorBound hErrorBound hReplacement
  have hSpectral :=
    abel_resolvent_spectral_average_le coupling rate hRate filterFunction hFilter
      lowerEnergy upperEnergy sites
  calc
    siteMass (abelLaw (d := d) coupling filterFunction rate) sites =
        (avgMass d coupling filterFunction)⁻¹ *
          (avgMass d coupling filterFunction *
            siteMass (abelLaw (d := d) coupling filterFunction rate) sites) := by
      rw [inv_mul_cancel_left₀ hMass.ne']
    _ ≤ (avgMass d coupling filterFunction)⁻¹ *
        ((supNorm filterFunction ^ 2 / Real.pi) *
          (∫ energy in Set.Icc lowerEnergy upperEnergy,
            ∫ configuration, rate * ∑' site : Site d, sites.indicator
              (fun position =>
                ‖green (hamiltonian coupling configuration)
                  (energy + rate * Complex.I) position 0‖ ^ 2) site ∂disorder d) +
          errorBound) :=
      mul_le_mul_of_nonneg_left
        (hQuenched.trans (add_le_add hSpectral (le_refl errorBound)))
        (inv_nonneg.mpr hMass.le)
    _ = (supNorm filterFunction ^ 2 /
          (Real.pi * avgMass d coupling filterFunction)) *
        (∫ energy in Set.Icc lowerEnergy upperEnergy,
          ∫ configuration, rate * ∑' site : Site d, sites.indicator
            (fun position =>
              ‖green (hamiltonian coupling configuration)
                (energy + rate * Complex.I) position 0‖ ^ 2) site ∂disorder d) +
        (avgMass d coupling filterFunction)⁻¹ * errorBound := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- One positive constant serves for the main term and for the error if `η ≤ 1`. -/
private theorem abel_resolvent_absorb
    (mainCoefficient errorCoefficient energyMass rate : ℝ)
    (hError : 0 ≤ errorCoefficient) (hEnergy : 0 ≤ energyMass)
    (hRate : 0 < rate) (hRateOne : rate ≤ 1) :
    mainCoefficient * energyMass + errorCoefficient * (√rate + rate) ≤
      (|mainCoefficient| + 2 * errorCoefficient + 1) * energyMass +
        (|mainCoefficient| + 2 * errorCoefficient + 1) * √rate := by
  have hRootNonneg : 0 ≤ √rate := Real.sqrt_nonneg rate
  have hRootSquare : (√rate) ^ 2 = rate := Real.sq_sqrt hRate.le
  have hRootOne : √rate ≤ 1 := by
    nlinarith [sq_nonneg (√rate - 1)]
  have hRateRoot : rate ≤ √rate := by
    have hProduct := mul_nonneg hRootNonneg (sub_nonneg.mpr hRootOne)
    nlinarith
  have hMain :
      mainCoefficient * energyMass ≤ |mainCoefficient| * energyMass :=
    mul_le_mul_of_nonneg_right (le_abs_self mainCoefficient) hEnergy
  have hErrorBound :
      errorCoefficient * (√rate + rate) ≤ errorCoefficient * (2 * √rate) :=
    mul_le_mul_of_nonneg_left (by linarith) hError
  have hMainExtra : 0 ≤ (2 * errorCoefficient + 1) * energyMass :=
    mul_nonneg (by linarith) hEnergy
  have hRootExtra : 0 ≤ (|mainCoefficient| + 1) * √rate :=
    mul_nonneg (by positivity) hRootNonneg
  nlinarith only [hMain, hErrorBound, hMainExtra, hRootExtra]

/-- The upper bound for the Abel mass with the constant `‖F‖_∞² / (π m)` in the main term and an
error of the order `√η + η`. -/
private theorem abel_resolvent_quantitative
    (coupling : ℝ) (hCoupling : 0 < coupling) (hCouplingOne : coupling ≤ 1)
    (filterFunction : ℝ → ℂ) (hFilter : IsTestFunction filterFunction)
    (hMass : 0 < avgMass d coupling filterFunction)
    (lowerEnergy upperEnergy : ℝ) (hEnergyOrder : lowerEnergy < upperEnergy)
    (hSupport : tsupport filterFunction ⊆ Set.Icc lowerEnergy upperEnergy) :
    ∃ errorCoefficient : ℝ, 0 < errorCoefficient ∧
      ∀ (rate : ℝ), 0 < rate → rate ≤ 1 → ∀ sites : Set (Site d),
        siteMass (abelLaw (d := d) coupling filterFunction rate) sites ≤
          (supNorm filterFunction ^ 2 /
              (Real.pi * avgMass d coupling filterFunction)) *
            (∫ energy in Set.Icc lowerEnergy upperEnergy,
              ∫ configuration, rate * ∑' site : Site d, sites.indicator
                (fun position =>
                  ‖green (hamiltonian coupling configuration)
                    (energy + rate * Complex.I) position 0‖ ^ 2) site ∂disorder d) +
            errorCoefficient * (√rate + rate) := by
  obtain ⟨spectralBound, hSpectralPositive, hHamiltonianBound, hFilterZero⟩ :=
    abel_resolvent_spectral_bound (d := d) coupling hCoupling hCouplingOne
      filterFunction lowerEnergy upperEnergy hSupport
  have hFilterSmooth : ContDiff ℝ 1 filterFunction :=
    hFilter.smooth.of_le (by norm_num)
  have hFilterCompact : HasCompactSupport filterFunction := by
    change IsCompact (tsupport filterFunction)
    exact isCompact_Icc.of_isClosed_subset isClosed_closure hSupport
  have hSupNonneg : 0 ≤ supNorm filterFunction :=
    plancherel_supNorm_nonneg filterFunction
  let remainderCoefficient : ℝ :=
    (2 * spectralBound * supNorm (deriv filterFunction) ^ 2 +
      2 * supNorm filterFunction ^ 2) / Real.pi
  have hRemainderNonneg : 0 ≤ remainderCoefficient := by
    dsimp only [remainderCoefficient]
    positivity
  let quenchedCoefficient : ℝ :=
    2 * supNorm filterFunction * √remainderCoefficient + remainderCoefficient + 1
  have hQuenchedPositive : 0 < quenchedCoefficient := by
    dsimp only [quenchedCoefficient]
    positivity
  refine ⟨(avgMass d coupling filterFunction)⁻¹ * quenchedCoefficient,
    mul_pos (inv_pos.mpr hMass) hQuenchedPositive, ?_⟩
  intro rate hRate hRateOne sites
  have hEstimate :=
    abel_resolvent_average_replacement coupling rate hRate filterFunction hFilter hMass
      lowerEnergy upperEnergy hEnergyOrder hSupport sites
      (quenchedCoefficient * (√rate + rate)) (by positivity)
      (fun configuration =>
        (abel_resolvent_filter_replacement coupling rate spectralBound hRate
          configuration filterFunction hFilterSmooth hFilterCompact
          lowerEnergy upperEnergy hSupport (hHamiltonianBound configuration)
          hFilterZero sites).trans
          (abel_resolvent_replacement_error
            (supNorm filterFunction) remainderCoefficient rate
            hSupNonneg hRemainderNonneg hRate.le))
  simpa only [mul_assoc] using hEstimate

/-- An upper bound for the mass that the Abel average gives to a set of sites, by an energy average
of squared resolvent entries. It follows from the last display in the proof of Proposition 5.4. -/
theorem abel_resolvent (g : ℝ) (hg : 0 < g) (hg1 : g ≤ 1) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (hmass : 0 < avgMass d g F) (a b : ℝ) (hab : a < b) (hsupp : tsupport F ⊆ Set.Icc a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ), 0 < η → η ≤ 1 → ∀ D : Set (Site d),
      siteMass (abelLaw (d := d) g F η) D ≤
        C * (∫ E in Set.Icc a b, ∫ ω, η * ∑' x : Site d, D.indicator
          (fun y => ‖green (hamiltonian g ω) (E + η * Complex.I) y 0‖ ^ 2) x ∂disorder d) +
          C * √η := by
  classical
  obtain ⟨errorCoefficient, hErrorPositive, hEstimate⟩ :=
    abel_resolvent_quantitative g hg hg1 F hF hmass a b hab hsupp
  let mainCoefficient : ℝ := supNorm F ^ 2 / (Real.pi * avgMass d g F)
  refine ⟨|mainCoefficient| + 2 * errorCoefficient + 1, by positivity, ?_⟩
  intro rate hRate hRateOne sites
  let energyMass : ℝ :=
    ∫ energy in Set.Icc a b, ∫ configuration, rate * ∑' site : Site d,
      sites.indicator
        (fun position =>
          ‖green (hamiltonian g configuration)
            (energy + rate * Complex.I) position 0‖ ^ 2) site ∂disorder d
  have hEnergy : 0 ≤ energyMass := by
    dsimp only [energyMass]
    apply integral_nonneg
    intro energy
    apply integral_nonneg
    intro configuration
    apply mul_nonneg hRate.le
    apply tsum_nonneg
    intro site
    by_cases hSite : site ∈ sites
    · simp only [Set.indicator_of_mem hSite]
      positivity
    · simp only [Set.indicator_of_notMem hSite]
      exact le_rfl
  exact (hEstimate rate hRate hRateOne sites).trans
    (abel_resolvent_absorb mainCoefficient errorCoefficient energyMass rate
      hErrorPositive.le hEnergy hRate hRateOne)

end AndersonDiffusion.Fixed
