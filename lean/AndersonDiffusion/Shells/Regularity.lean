-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Shells.EnergyDensity
public import AndersonDiffusion.Shells.VelocityDensity
public import AndersonDiffusion.Shells.BoundaryValue

/-!
# The regularity of the free energy shells in the band

`shell_regularity` proves `ShellRegularity`: on a neighbourhood of the closed band `r_free` exists
and is continuous, `Im r_free = π ρ₀ > 0`, and `D₀` is positive and continuous. These are the facts
on the free energy shells in Section 1.1 that the proofs use.
-/

@[expose] public section

namespace AndersonDiffusion.Shells

open MeasureTheory Filter Topology Set

variable {d : ℕ}

/-- The closed band is inside the energies next to the bottom of the free spectrum. -/
theorem band_subset_bottom (hd : 3 ≤ d) {e₂ : ℝ} (he₂ : e₂ ∈ Ioo (0 : ℝ) (1 / 100)) :
    closure (band d e₂) ⊆ bottom d := by
  unfold band bottom
  split_ifs with hd3
  · have hd3_real : (d : ℝ) = 3 := by simp [hd3]
    rw [hd3_real]
    refine (closure_minimal Ioo_subset_Icc_self isClosed_Icc).trans ?_
    intro energy henergy
    rcases he₂ with ⟨he_pos, he_lt⟩
    rcases henergy with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  · refine (closure_minimal Ioo_subset_Icc_self isClosed_Icc).trans ?_
    intro energy henergy
    rcases henergy with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩

private lemma green_freeH_eq_integral (zval : ℂ) (hz : 0 < zval.im) :
    green (freeH d) zval 0 0 = ∫ mom, ((dispersion mom : ℂ) - zval)⁻¹ ∂momentum d := by
  let omegaZero : Disorder d := fun _ => ⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩
  have hham : hamiltonian 0 omegaZero = freeH d := by
    have hle : ‖hamiltonian 0 omegaZero - freeH d‖ ≤ |(0 : ℝ)| :=
      norm_hamiltonian_sub_freeH_le 0 omegaZero
    rw [abs_zero] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  have hfree : IsSelfAdjoint (freeH d) := by
    have hsa := (hamiltonian_selfAdjoint 0 omegaZero).1
    rwa [hham] at hsa
  have hres : resolventOp (freeH d) zval =
      filterOp (fun energy : ℝ => ((energy : ℂ) - zval)⁻¹) (freeH d) :=
    resolventOp_eq_filterOp hfree hz.ne'
  have hcont : Continuous (fun energy : ℝ => ((energy : ℂ) - zval)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀
      (fun energy => propagatordecay_sub_ne hz.ne' energy)
  have hchar0 : ∀ mom : Fin d → ℝ, filterboundsChar (0 : Site d) mom = 1 := by
    intro mom
    have hmul : filterboundsChar (0 : Site d) mom =
        filterboundsChar (0 : Site d) mom * filterboundsChar (0 : Site d) mom := by
      simpa using filterbounds_char_add (0 : Site d) 0 mom
    have hne : filterboundsChar (0 : Site d) mom ≠ 0 := by
      intro hzero
      have hnorm := filterbounds_norm_char (0 : Site d) mom
      rw [hzero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    exact mul_left_cancel₀ hne (hmul.symm.trans (mul_one _).symm)
  calc
    green (freeH d) zval 0 0
      = (resolventOp (freeH d) zval (delta 0)) 0 := rfl
    _ = (filterOp (fun energy : ℝ => ((energy : ℂ) - zval)⁻¹) (freeH d) (delta 0)) 0 := by
        rw [hres]
    _ = ∫ mom, filterboundsChar (0 : Site d) mom * ((dispersion mom : ℂ) - zval)⁻¹ ∂momentum d :=
        free_spectral (fun energy : ℝ => ((energy : ℂ) - zval)⁻¹) hcont 0
    _ = ∫ mom, ((dispersion mom : ℂ) - zval)⁻¹ ∂momentum d := by
        have hfun :
            (fun mom : Fin d → ℝ =>
              filterboundsChar (0 : Site d) mom * ((dispersion mom : ℂ) - zval)⁻¹) =
            (fun mom : Fin d → ℝ => ((dispersion mom : ℂ) - zval)⁻¹) :=
          funext fun mom => by rw [hchar0 mom, one_mul]
        exact congrArg (fun fn : (Fin d → ℝ) → ℂ => ∫ mom, fn mom ∂momentum d) hfun

/-- The free resolvent has continuous boundary values next to the bottom of the spectrum, from every direction in the upper
half-plane. They are `rFree`, and their imaginary part is `π ρ₀`. -/
theorem free_boundary (hd : 2 ≤ d) :
    ContinuousOn (rFree d) (bottom d) ∧ (∀ E ∈ bottom d, (rFree d E).im = Real.pi * rho0 d E) ∧
      (∀ E ∈ bottom d, Tendsto (fun ε : ℝ => green (freeH d) (E + ε * Complex.I) 0 0) (𝓝[>] 0) (𝓝 (rFree d E))) ∧
      ∀ E ∈ bottom d, Tendsto (fun z : ℂ => ∫ q, ((dispersion q : ℂ) - z)⁻¹ ∂momentum d)
        (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (rFree d E)) := by
  obtain ⟨hlip, hpos, hdens, _⟩ := energy_density hd
  have hdisp : Measurable (dispersion (d := d)) := filterbounds_continuous_dispersion.measurable
  haveI : IsFiniteMeasure ((momentum d).map dispersion) := ⟨by
    rw [Measure.map_apply hdisp MeasurableSet.univ, preimage_univ,
      filterbounds_isProbabilityMeasure_momentum.measure_univ]
    simp⟩
  obtain ⟨bdy, hb_cont, hb_im, hb_tend⟩ :=
    stieltjes_boundary ((momentum d).map dispersion) (bottom d) isOpen_Ioo (rho0 d) hlip
      (fun energy henergy => (hpos energy henergy).le) hdens
  have hint_eq : ∀ zval : ℂ, 0 < zval.im →
      ∫ mom, ((dispersion mom : ℂ) - zval)⁻¹ ∂momentum d =
        ∫ pt, ((pt : ℂ) - zval)⁻¹ ∂((momentum d).map dispersion) := by
    intro zval hz
    have hcont_inv : Continuous (fun pt : ℝ => ((pt : ℂ) - zval)⁻¹) :=
      (Complex.continuous_ofReal.sub continuous_const).inv₀
        (fun pt => propagatordecay_sub_ne hz.ne' pt)
    exact (integral_map hdisp.aemeasurable hcont_inv.aestronglyMeasurable).symm
  have hstieltjes_tend : ∀ energy ∈ bottom d,
      Tendsto (fun zval : ℂ => ∫ mom, ((dispersion mom : ℂ) - zval)⁻¹ ∂momentum d)
        (𝓝[{zval : ℂ | 0 < zval.im}] (energy : ℂ)) (𝓝 (bdy energy)) := by
    intro energy henergy
    refine (hb_tend energy henergy).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with zval hz
    exact (hint_eq zval hz).symm
  have hmap_tend : ∀ energy : ℝ,
      Tendsto (fun eps : ℝ => (energy : ℂ) + (eps : ℂ) * Complex.I)
        (𝓝[>] (0 : ℝ)) (𝓝[{zval : ℂ | 0 < zval.im}] (energy : ℂ)) := by
    intro energy
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun eps : ℝ => (energy : ℂ) + (eps : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with eps heps
      simpa using heps
  have hgreen_tend : ∀ energy ∈ bottom d,
      Tendsto (fun eps : ℝ => green (freeH d) (energy + eps * Complex.I) 0 0)
        (𝓝[>] 0) (𝓝 (bdy energy)) := by
    intro energy henergy
    refine ((hstieltjes_tend energy henergy).comp (hmap_tend energy)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have him : 0 < ((energy : ℂ) + (eps : ℂ) * Complex.I).im := by simpa using heps
    exact (green_freeH_eq_integral _ him).symm
  have hr_eq : ∀ energy ∈ bottom d, rFree d energy = bdy energy := fun energy henergy =>
    (hgreen_tend energy henergy).limUnder_eq
  refine ⟨hb_cont.congr hr_eq, ?_, ?_, ?_⟩
  · intro energy henergy
    rw [hr_eq energy henergy]
    exact hb_im energy henergy
  · intro energy henergy
    rw [hr_eq energy henergy]
    exact hgreen_tend energy henergy
  · intro energy henergy
    rw [hr_eq energy henergy]
    exact hstieltjes_tend energy henergy

/-- The constant `D₀(E)` of (1.3) in terms of the density of states and the velocity density. -/
theorem drude_eq (hd : 2 ≤ d) {E : ℝ} (hE : E ∈ bottom d) :
    drude d E = 3 * velocityDensity d E / (2 * Real.pi * rho0 d E ^ 2) := by
  have hrho : rho0 d E ≠ 0 := ((energy_density hd).2.1 E hE).ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold drude velocityDensity
  field_simp <;> ring

/-- The proposition `ShellRegularity` holds for every `d ≥ 3` and every `e₂` in `(0, 1/100)`. -/
theorem shell_regularity (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Ioo (0 : ℝ) (1 / 100)) : ShellRegularity d e₂ := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨_, hrho_pos, _, hE_dens⟩ := energy_density hd2
  obtain ⟨hvel_cont, hvel_pos, _⟩ := velocity_density hd2
  obtain ⟨hr_cont, hr_im, hr_tend, _⟩ := free_boundary hd2
  have hband : closure (band d e₂) ⊆ bottom d := band_subset_bottom hd he₂
  refine ⟨bottom d, isOpen_Ioo, hband, hr_tend, hr_cont, ?_, ?_, ?_, ?_⟩
  · intro energy henergy
    exact ⟨hr_im energy henergy, hrho_pos energy henergy⟩
  · have hcont_rhs : ContinuousOn
        (fun energy => 3 * velocityDensity d energy / (2 * Real.pi * rho0 d energy ^ 2))
        (bottom d) := by
      refine (continuousOn_const.mul hvel_cont).div
        (continuousOn_const.mul (hE_dens.1.pow 2)) ?_
      intro energy henergy
      have hpos_rho : 0 < rho0 d energy := hrho_pos energy henergy
      have hpos_pi : 0 < Real.pi := Real.pi_pos
      exact ne_of_gt (by positivity)
    exact hcont_rhs.congr (fun energy henergy => drude_eq hd2 henergy)
  · intro energy henergy
    rw [drude_eq hd2 henergy]
    have hpos_vel : 0 < velocityDensity d energy := hvel_pos energy henergy
    have hpos_rho : 0 < rho0 d energy := hrho_pos energy henergy
    have hpos_pi : 0 < Real.pi := Real.pi_pos
    positivity
  · intro fn hfn_cont hfn_comp hfn_supp
    have hband_sub : band d e₂ ⊆ bottom d := subset_closure.trans hband
    rw [hE_dens.2 fn hfn_cont hfn_comp (hfn_supp.trans hband_sub)]
    have htsupp_meas : MeasurableSet (tsupport fn) := (isClosed_tsupport fn).measurableSet
    have hind : ∀ energy, (tsupport fn).indicator (fun val => fn val * rho0 d val) energy =
        fn energy * rho0 d energy := by
      intro energy
      by_cases henergy : energy ∈ tsupport fn
      · simp [henergy]
      · have hzero : fn energy = 0 := by
          by_contra hne
          exact henergy (subset_tsupport fn hne)
        simp [henergy, hzero]
    have hbot : ∫ energy in bottom d, fn energy * rho0 d energy =
        ∫ energy in tsupport fn, fn energy * rho0 d energy := by
      calc ∫ energy in bottom d, fn energy * rho0 d energy
          = ∫ energy in bottom d,
              (tsupport fn).indicator (fun val => fn val * rho0 d val) energy := by
            simp_rw [hind]
        _ = ∫ energy in tsupport fn, fn energy * rho0 d energy ∂(volume.restrict (bottom d)) :=
            integral_indicator htsupp_meas
        _ = ∫ energy in tsupport fn, fn energy * rho0 d energy := by
            rw [Measure.restrict_restrict htsupp_meas,
              inter_eq_left.mpr (hfn_supp.trans hband_sub)]
    have hband_eq : ∫ energy in band d e₂, fn energy * rho0 d energy =
        ∫ energy in tsupport fn, fn energy * rho0 d energy := by
      calc ∫ energy in band d e₂, fn energy * rho0 d energy
          = ∫ energy in band d e₂,
              (tsupport fn).indicator (fun val => fn val * rho0 d val) energy := by
            simp_rw [hind]
        _ = ∫ energy in tsupport fn, fn energy * rho0 d energy ∂(volume.restrict (band d e₂)) :=
            integral_indicator htsupp_meas
        _ = ∫ energy in tsupport fn, fn energy * rho0 d energy := by
            rw [Measure.restrict_restrict htsupp_meas, inter_eq_left.mpr hfn_supp]
    rw [hbot, hband_eq]

end AndersonDiffusion.Shells
