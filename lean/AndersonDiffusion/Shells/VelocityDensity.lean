-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Shells.Density
public import AndersonDiffusion.Shells.Disintegration
public import AndersonDiffusion.Shells.EnergyDensity

/-!
# The velocity density near the bottom of the spectrum

`velocityDensity` is positive and continuous near the bottom of the spectrum, and it is the density
of `v_l²` with respect to the free energy for every direction `l`, by the symmetry of the shells. It
is `ρ₀ ⟨|v|²⟩ / d` in the notation of Section 1.1.
-/

@[expose] public section

namespace AndersonDiffusion.Shells

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

private noncomputable def velShellIntegral (d : ℕ) (energy : ℝ) : ℝ≥0∞ :=
  ∫⁻ vec in energyShell d energy, ENNReal.ofReal (√(speedSq vec.ofLp)) ∂μHE[d - 1]

private noncomputable def shellArea (d : ℕ) (energy : ℝ) : ℝ≥0∞ :=
  (μHE[d - 1] : Measure (Vec d)) (energyShell d energy)

private lemma mul_inv_sqrt_eq_sqrt {val : ℝ} (hval : 0 ≤ val) :
    val * (√val)⁻¹ = √val := by
  rcases eq_or_lt_of_le hval with rfl | hpos
  · simp
  · calc val * (√val)⁻¹
        = (√val * √val) * (√val)⁻¹ := by rw [Real.mul_self_sqrt hval]
      _ = √val * (√val * (√val)⁻¹) := by rw [mul_assoc]
      _ = √val := by rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', mul_one]

private lemma norm_coord_le (vec : Vec d) (idx : Fin d) :
    |vec.ofLp idx| ≤ ‖vec‖ := by
  rw [PiLp.norm_eq_of_L2]
  have hsq : |vec.ofLp idx| ^ 2 ≤ ∑ coord : Fin d, ‖vec.ofLp coord‖ ^ 2 := by
    have hle := Finset.single_le_sum (f := fun coord : Fin d => ‖vec.ofLp coord‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ idx)
    simpa [Real.norm_eq_abs] using hle
  calc |vec.ofLp idx| = √(|vec.ofLp idx| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
    _ ≤ √(∑ coord : Fin d, ‖vec.ofLp coord‖ ^ 2) := Real.sqrt_le_sqrt hsq

private lemma continuous_ofLp : Continuous (fun vec : Vec d => vec.ofLp) := by
  refine continuous_pi fun idx => Metric.continuous_iff.mpr fun vec eps heps => ⟨eps, heps, ?_⟩
  intro vec' hdist
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  have hsub : vec'.ofLp idx - vec.ofLp idx = (vec' - vec).ofLp idx := by simp
  rw [hsub]
  exact lt_of_le_of_lt (norm_coord_le (vec' - vec) idx) hdist

private lemma measurableSet_energyShell (d : ℕ) (energy : ℝ) :
    MeasurableSet (energyShell d energy) := by
  have heq : energyShell d energy =
      (⋂ idx : Fin d, (fun vec : Vec d => vec.ofLp idx) ⁻¹' Ico (-Real.pi) Real.pi) ∩
        ((fun vec : Vec d => dispersion vec.ofLp) ⁻¹' {energy}) := by
    ext vec
    simp [energyShell]
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun idx =>
      measurableSet_Ico.preimage ((continuous_apply idx).comp continuous_ofLp).measurable
  · exact (measurableSet_singleton energy).preimage
      (filterbounds_continuous_dispersion.comp continuous_ofLp).measurable

private lemma speedSq_eq_sum_sin_sq (mom : Fin d → ℝ) :
    speedSq mom = ∑ idx : Fin d, (2 * Real.sin (mom idx)) ^ 2 := rfl

private lemma speedSq_nonneg (mom : Fin d → ℝ) : 0 ≤ speedSq mom := by
  rw [speedSq_eq_sum_sin_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma speedSq_le (mom : Fin d → ℝ) : speedSq mom ≤ 4 * (d : ℝ) := by
  rw [speedSq_eq_sum_sin_sq]
  calc ∑ idx : Fin d, (2 * Real.sin (mom idx)) ^ 2
      ≤ ∑ _ : Fin d, (4 : ℝ) := by
        refine Finset.sum_le_sum fun idx _ => ?_
        have hsin1 : Real.sin (mom idx) ≤ 1 := Real.sin_le_one (mom idx)
        have hsin2 : -1 ≤ Real.sin (mom idx) := Real.neg_one_le_sin (mom idx)
        nlinarith
    _ = 4 * (d : ℝ) := by simp [mul_comm]

private lemma sqrt_speedSq_le (mom : Fin d → ℝ) : √(speedSq mom) ≤ 2 * √(d : ℝ) := by
  have hfour : (4 : ℝ) * (d : ℝ) = 2 ^ 2 * (d : ℝ) := by ring
  calc √(speedSq mom)
      ≤ √(4 * (d : ℝ)) := Real.sqrt_le_sqrt (speedSq_le mom)
    _ = √(2 ^ 2 * (d : ℝ)) := by rw [hfour]
    _ = 2 * √(d : ℝ) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma continuous_speedSq : Continuous (speedSq (d := d)) := by
  have heq : (speedSq (d := d)) = fun mom => ∑ idx : Fin d, (2 * Real.sin (mom idx)) ^ 2 := by
    ext mom
    exact speedSq_eq_sum_sin_sq mom
  rw [heq]
  exact continuous_finset_sum _ fun idx _ =>
    (continuous_const.mul (Real.continuous_sin.comp (continuous_apply idx))).pow 2

private lemma abs_sin_sub_sin_le_of_lt {val₁ val₂ : ℝ} (hlt : val₁ < val₂) :
    |Real.sin val₁ - Real.sin val₂| ≤ |val₁ - val₂| := by
  obtain ⟨mid, _, hmid⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hlt
    Real.continuous_sin.continuousOn (fun point _ => Real.hasDerivAt_sin point)
  have hdiff_pos : 0 < val₂ - val₁ := sub_pos.mpr hlt
  have hval : Real.sin val₂ - Real.sin val₁ = Real.cos mid * (val₂ - val₁) :=
    ((eq_div_iff hdiff_pos.ne').mp hmid).symm
  rw [abs_sub_comm, abs_sub_comm val₁ val₂, hval, abs_mul]
  have hcos : |Real.cos mid| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos mid, Real.cos_le_one mid⟩
  nlinarith [abs_nonneg (val₂ - val₁)]

private lemma abs_sin_sub_sin_le (val₁ val₂ : ℝ) :
    |Real.sin val₁ - Real.sin val₂| ≤ |val₁ - val₂| := by
  rcases lt_trichotomy val₁ val₂ with hlt | rfl | hgt
  · exact abs_sin_sub_sin_le_of_lt hlt
  · simp
  · rw [abs_sub_comm, abs_sub_comm val₁ val₂]
    exact abs_sin_sub_sin_le_of_lt hgt

private lemma abs_sqrt_speedSq_sub_le (vec₁ vec₂ : Vec d) :
    |√(speedSq vec₁.ofLp) - √(speedSq vec₂.ofLp)| ≤ 2 * ‖vec₁ - vec₂‖ := by
  let sinVec : Vec d → Vec d := fun vec => WithLp.toLp 2 fun idx => 2 * Real.sin (vec.ofLp idx)
  have hnorm : ∀ vec : Vec d, ‖sinVec vec‖ = √(speedSq vec.ofLp) := by
    intro vec
    rw [PiLp.norm_eq_of_L2]
    congr 1
    rw [speedSq_eq_sum_sin_sq]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hval : (sinVec vec).ofLp idx = 2 * Real.sin (vec.ofLp idx) := rfl
    rw [hval, Real.norm_eq_abs, sq_abs]
  rw [← hnorm vec₁, ← hnorm vec₂]
  refine (abs_norm_sub_norm_le (sinVec vec₁) (sinVec vec₂)).trans ?_
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  have hsum : ∑ idx : Fin d, ‖(sinVec vec₁ - sinVec vec₂).ofLp idx‖ ^ 2 ≤
      4 * ∑ idx : Fin d, ‖(vec₁ - vec₂).ofLp idx‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ => ?_
    have hsub1 : (sinVec vec₁ - sinVec vec₂).ofLp idx =
        2 * (Real.sin (vec₁.ofLp idx) - Real.sin (vec₂.ofLp idx)) := by
      simp [sinVec]
      ring
    have h1 : ‖(sinVec vec₁ - sinVec vec₂).ofLp idx‖ =
        2 * |Real.sin (vec₁.ofLp idx) - Real.sin (vec₂.ofLp idx)| := by
      rw [hsub1, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : ‖(vec₁ - vec₂).ofLp idx‖ = |vec₁.ofLp idx - vec₂.ofLp idx| := by
      rw [Real.norm_eq_abs]
      congr 1
    rw [h1, h2]
    have hlip := abs_sin_sub_sin_le (vec₁.ofLp idx) (vec₂.ofLp idx)
    nlinarith [abs_nonneg (Real.sin (vec₁.ofLp idx) - Real.sin (vec₂.ofLp idx)),
      abs_nonneg (vec₁.ofLp idx - vec₂.ofLp idx)]
  calc √(∑ idx : Fin d, ‖(sinVec vec₁ - sinVec vec₂).ofLp idx‖ ^ 2)
      ≤ √(4 * ∑ idx : Fin d, ‖(vec₁ - vec₂).ofLp idx‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √(2 ^ 2 * ∑ idx : Fin d, ‖(vec₁ - vec₂).ofLp idx‖ ^ 2) := by
          congr 1; ring
    _ = 2 * √(∑ idx : Fin d, ‖(vec₁ - vec₂).ofLp idx‖ ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma velocityDensity_eq_shell (hd : 2 ≤ d) {energy : ℝ} (henergy : energy ∈ bottom d) :
    velocityDensity d energy =
      ((2 * Real.pi) ^ d)⁻¹ * (velShellIntegral d energy).toReal / (d : ℝ) := by
  have hrho_pos : 0 < rho0 d energy := (energy_density hd).2.1 energy henergy
  have hrho_ne : rho0 d energy ≠ 0 := hrho_pos.ne'
  unfold velocityDensity meanSqVelocity
  have hint_eq :
      ∫ vec in energyShell d energy, speedSq vec.ofLp * (√(speedSq vec.ofLp))⁻¹ ∂μHE[d - 1] =
        (velShellIntegral d energy).toReal := by
    have hfun : (fun vec : Vec d => speedSq vec.ofLp * (√(speedSq vec.ofLp))⁻¹) =
        fun vec : Vec d => √(speedSq vec.ofLp) := by
      ext vec
      exact mul_inv_sqrt_eq_sqrt (speedSq_nonneg vec.ofLp)
    rw [hfun]
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ => Real.sqrt_nonneg _)
      (Real.continuous_sqrt.comp (continuous_speedSq.comp continuous_ofLp)).aestronglyMeasurable
  rw [hint_eq]
  congr 1
  rw [← mul_assoc]
  congr 1
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hrho_ne, one_mul]

private lemma speedSq_ge_three_mul_shift {energy : ℝ} (henergy : energy ∈ bottom d)
    {vec : Vec d} (hvec : vec ∈ energyShell d energy) :
    3 * (energy + 2 * (d : ℝ)) ≤ speedSq vec.ofLp := by
  have hdisp : -2 * ∑ idx : Fin d, Real.cos (vec.ofLp idx) = energy := hvec.2
  have hsum_eq : ∑ idx : Fin d, (2 - 2 * Real.cos (vec.ofLp idx)) = energy + 2 * (d : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    linarith
  have hterm_nonneg : ∀ idx : Fin d, 0 ≤ 2 - 2 * Real.cos (vec.ofLp idx) := fun idx => by
    linarith [Real.cos_le_one (vec.ofLp idx)]
  calc 3 * (energy + 2 * (d : ℝ))
      = 3 * ∑ idx : Fin d, (2 - 2 * Real.cos (vec.ofLp idx)) := by rw [hsum_eq]
    _ = ∑ idx : Fin d, 3 * (2 - 2 * Real.cos (vec.ofLp idx)) := by rw [Finset.mul_sum]
    _ ≤ ∑ idx : Fin d, (2 * Real.sin (vec.ofLp idx)) ^ 2 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          have hterm_le : 2 - 2 * Real.cos (vec.ofLp idx) ≤ energy + 2 * (d : ℝ) := by
            rw [← hsum_eq]
            exact Finset.single_le_sum (fun coord _ => hterm_nonneg coord) (Finset.mem_univ idx)
          have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (vec.ofLp idx) := by
            linarith [henergy.2, hterm_le]
          have hcos_le : Real.cos (vec.ofLp idx) ≤ 1 := Real.cos_le_one (vec.ofLp idx)
          have hquad : 0 ≤ (1 - Real.cos (vec.ofLp idx)) * (2 * Real.cos (vec.ofLp idx) - 1) :=
            mul_nonneg (by linarith) (by linarith)
          have halg : (2 * Real.sin (vec.ofLp idx)) ^ 2 - 3 * (2 - 2 * Real.cos (vec.ofLp idx)) =
              4 * (Real.sin (vec.ofLp idx) ^ 2 + Real.cos (vec.ofLp idx) ^ 2 - 1) +
                2 * ((1 - Real.cos (vec.ofLp idx)) * (2 * Real.cos (vec.ofLp idx) - 1)) := by ring
          linarith [Real.sin_sq_add_cos_sq (vec.ofLp idx), hquad, halg]
    _ = speedSq vec.ofLp := rfl

private lemma shellArea_ne_zero (hd : 2 ≤ d) {energy : ℝ} (henergy : energy ∈ bottom d) :
    shellArea d energy ≠ 0 := by
  intro hzero
  have hrho_pos : 0 < rho0 d energy := (energy_density hd).2.1 energy henergy
  have hrestrict : ((μHE[d - 1] : Measure (Vec d)).restrict (energyShell d energy)) = 0 :=
    Measure.restrict_eq_zero.mpr hzero
  have hrho_zero : rho0 d energy = 0 := by
    unfold rho0
    rw [hrestrict, integral_zero_measure, mul_zero]
  linarith

private lemma dispersion_comp_equiv (perm : Fin d ≃ Fin d) (mom : Fin d → ℝ) :
    dispersion (mom ∘ perm) = dispersion mom := by
  apply Complex.ofReal_injective
  rw [filterbounds_dispersion_eq, filterbounds_dispersion_eq]
  congr 1
  simp_rw [filterbounds_char_unitSite, filterbounds_char_neg_unitSite, Function.comp_apply]
  exact Equiv.sum_comp perm (fun idx =>
    Complex.exp ((mom idx : ℂ) * Complex.I) + Complex.exp (-(mom idx : ℂ) * Complex.I))

private lemma continuousAt_of_lipschitz_Ioo {func : ℝ → ℝ} {low high lip energy₀ : ℝ}
    (hlip : 0 ≤ lip) (henergy₀ : energy₀ ∈ Ioo low high)
    (hbound : ∀ energy₁ ∈ Ioo low high, ∀ energy₂ ∈ Ioo low high,
      |func energy₁ - func energy₂| ≤ lip * |energy₁ - energy₂|) :
    ContinuousAt func energy₀ := by
  rw [Metric.continuousAt_iff]
  intro eps heps
  refine ⟨min (min (energy₀ - low) (high - energy₀)) (eps / (lip + 1)), ?_, ?_⟩
  · exact lt_min (lt_min (sub_pos.mpr henergy₀.1) (sub_pos.mpr henergy₀.2))
      (div_pos heps (by linarith))
  · intro energy hdist
    rw [Real.dist_eq] at hdist ⊢
    have hlt1 : |energy - energy₀| < min (energy₀ - low) (high - energy₀) :=
      lt_of_lt_of_le hdist (min_le_left _ _)
    have hlt2 : |energy - energy₀| < eps / (lip + 1) :=
      lt_of_lt_of_le hdist (min_le_right _ _)
    have hmem : energy ∈ Ioo low high := by
      have hmin1 := lt_min_iff.mp hlt1
      have habs1 := abs_lt.mp hmin1.1
      have habs2 := abs_lt.mp hmin1.2
      exact ⟨by linarith, by linarith⟩
    have hpos : (0 : ℝ) < lip + 1 := by linarith
    have hstep : |energy - energy₀| * (lip + 1) < eps := (lt_div_iff₀ hpos).mp hlt2
    have hle := hbound energy hmem energy₀ henergy₀
    nlinarith [abs_nonneg (energy - energy₀)]

private lemma shellArea_lt_top_and_bounded (hd : 2 ≤ d) {lowShift : ℝ} (hlow : 0 < lowShift)
    (hlow_lt : lowShift < 1 / 50) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ shift ∈ Icc lowShift (1 / 50 : ℝ),
        shellArea d (-2 * (d : ℝ) + shift) ≤ ENNReal.ofReal bound := by
  let subInt : Set ℝ := Ioo (-2 * (d : ℝ) + lowShift) (-2 * (d : ℝ) + 1 / 50)
  have hsub_meas : MeasurableSet subInt := measurableSet_Ioo
  have hsub_bot : subInt ⊆ bottom d := fun energy henergy =>
    ⟨by linarith [henergy.1], henergy.2⟩
  have hW_meas : Measurable (fun vec : Vec d => ENNReal.ofReal (√(speedSq vec.ofLp))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      (continuous_speedSq.measurable.comp continuous_ofLp.measurable))
  have hdis := shell_disintegration hd (fun vec => ENNReal.ofReal (√(speedSq vec.ofLp)))
    hW_meas subInt hsub_meas
  have hlhs_lt : ∫⁻ mom, subInt.indicator
      (fun _ => ENNReal.ofReal (√(speedSq (WithLp.toLp 2 mom).ofLp))) (dispersion mom)
        ∂momentum d < ⊤ := by
    have hle : ∫⁻ mom, subInt.indicator
        (fun _ => ENNReal.ofReal (√(speedSq (WithLp.toLp 2 mom).ofLp))) (dispersion mom)
          ∂momentum d ≤ ∫⁻ _, ENNReal.ofReal (2 * √(d : ℝ)) ∂momentum d := by
      refine lintegral_mono fun mom => ?_
      by_cases hmem : dispersion mom ∈ subInt
      · simp only [Set.indicator_of_mem hmem]
        exact ENNReal.ofReal_le_ofReal (sqrt_speedSq_le _)
      · simp [hmem]
    refine lt_of_le_of_lt hle ?_
    haveI : IsProbabilityMeasure (momentum d) := filterbounds_isProbabilityMeasure_momentum
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hrhs_eq : ∫⁻ energy in subInt, ∫⁻ vec in energyShell d energy,
      ENNReal.ofReal (√(speedSq vec.ofLp)) * ENNReal.ofReal (√(speedSq vec.ofLp))⁻¹ ∂μHE[d - 1] =
      ∫⁻ energy in subInt, shellArea d energy := by
    refine setLIntegral_congr_fun hsub_meas fun energy henergy => ?_
    have hinner : ∫⁻ vec in energyShell d energy,
        ENNReal.ofReal (√(speedSq vec.ofLp)) * ENNReal.ofReal (√(speedSq vec.ofLp))⁻¹ ∂μHE[d - 1] =
        ∫⁻ _ in energyShell d energy, (1 : ℝ≥0∞) ∂μHE[d - 1] := by
      refine setLIntegral_congr_fun (measurableSet_energyShell d energy) fun vec hvec => ?_
      have hbot := hsub_bot henergy
      have hsq : 0 < speedSq vec.ofLp := by
        have hge := speedSq_ge_three_mul_shift hbot hvec
        linarith [hbot.1]
      have hrt : 0 < √(speedSq vec.ofLp) := Real.sqrt_pos.mpr hsq
      rw [← ENNReal.ofReal_mul hrt.le, mul_inv_cancel₀ hrt.ne', ENNReal.ofReal_one]
    rw [hinner, lintegral_one, Measure.restrict_apply_univ]
    rfl
  have hint_lt : ∫⁻ energy in subInt, shellArea d energy < ⊤ := by
    rw [hdis, hrhs_eq] at hlhs_lt
    have hconst_ne : ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      push_neg
      positivity
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hconst_ne] at hlhs_lt
    exact lt_irrefl ⊤ hlhs_lt
  have hex : ∃ energyFin ∈ subInt, shellArea d energyFin ≠ ⊤ := by
    by_contra hall
    push_neg at hall
    have htop : ∫⁻ energy in subInt, shellArea d energy = ⊤ := by
      have hcongr : ∫⁻ energy in subInt, shellArea d energy = ∫⁻ _ in subInt, (⊤ : ℝ≥0∞) :=
        setLIntegral_congr_fun hsub_meas fun energy henergy => hall energy henergy
      rw [hcongr, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      have hvol_ne : ENNReal.ofReal ((-2 * (d : ℝ) + 1 / 50) - (-2 * (d : ℝ) + lowShift)) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]
        push_neg
        linarith
      exact ENNReal.top_mul hvol_ne
    rw [htop] at hint_lt
    exact lt_irrefl ⊤ hint_lt
  obtain ⟨energyFin, henergyFin, hfin⟩ := hex
  let shiftFin : ℝ := energyFin + 2 * (d : ℝ)
  have hshiftFin_mem : shiftFin ∈ Icc lowShift (1 / 50 : ℝ) :=
    ⟨by linarith [henergyFin.1], by linarith [henergyFin.2]⟩
  have henergyFin_eq : -2 * (d : ℝ) + shiftFin = energyFin := by simp [shiftFin]
  obtain ⟨coeff, hcoeff, hcmp⟩ := shell_compare hd lowShift 1 hlow zero_le_one
  refine ⟨(1 + 2 * coeff * (1 / 50)) * (shellArea d energyFin).toReal, by positivity, ?_⟩
  intro shift hshift
  have hstep := hcmp shiftFin hshiftFin_mem shift hshift (fun _ => (1 : ℝ))
    (fun _ => zero_le_one) (fun _ _ => le_rfl)
    (fun vec₁ vec₂ _ _ => by simp [norm_nonneg])
  simp only [ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply_univ, henergyFin_eq] at hstep
  have habs_le : |shiftFin - shift| ≤ 1 / 50 := by
    rw [abs_le]
    constructor <;> linarith [hshiftFin_mem.1, hshiftFin_mem.2, hshift.1, hshift.2]
  calc shellArea d (-2 * (d : ℝ) + shift)
      ≤ ENNReal.ofReal (1 + coeff * |shiftFin - shift|) * shellArea d energyFin +
          ENNReal.ofReal (coeff * |shiftFin - shift|) * shellArea d energyFin := hstep
    _ = (ENNReal.ofReal (1 + coeff * |shiftFin - shift|) +
          ENNReal.ofReal (coeff * |shiftFin - shift|)) * shellArea d energyFin := by
          rw [add_mul]
    _ = ENNReal.ofReal (1 + 2 * coeff * |shiftFin - shift|) * shellArea d energyFin := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
    _ ≤ ENNReal.ofReal (1 + 2 * coeff * (1 / 50)) * ENNReal.ofReal (shellArea d energyFin).toReal := by
          rw [ENNReal.ofReal_toReal hfin]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl
    _ = ENNReal.ofReal ((1 + 2 * coeff * (1 / 50)) * (shellArea d energyFin).toReal) := by
          rw [← ENNReal.ofReal_mul (by positivity)]

private lemma velShellIntegral_le_mul_shellArea (energy : ℝ) :
    velShellIntegral d energy ≤ ENNReal.ofReal (2 * √(d : ℝ)) * shellArea d energy := by
  calc velShellIntegral d energy
      ≤ ∫⁻ _ in energyShell d energy, ENNReal.ofReal (2 * √(d : ℝ)) ∂μHE[d - 1] :=
        lintegral_mono fun vec => ENNReal.ofReal_le_ofReal (sqrt_speedSq_le _)
    _ = ENNReal.ofReal (2 * √(d : ℝ)) * shellArea d energy := by
        rw [lintegral_const, Measure.restrict_apply_univ]; rfl

private lemma velShellIntegral_ne_top (hd : 2 ≤ d) {energy : ℝ} (henergy : energy ∈ bottom d) :
    velShellIntegral d energy ≠ ⊤ := by
  let lowShift : ℝ := (energy + 2 * (d : ℝ)) / 2
  have hlow : 0 < lowShift := by simp only [lowShift]; linarith [henergy.1]
  have hlow_lt : lowShift < 1 / 50 := by simp only [lowShift]; linarith [henergy.2]
  obtain ⟨bound, _, harea⟩ := shellArea_lt_top_and_bounded hd hlow hlow_lt
  have hshift_mem : energy + 2 * (d : ℝ) ∈ Icc lowShift (1 / 50 : ℝ) :=
    ⟨by simp only [lowShift]; linarith [henergy.1], by linarith [henergy.2]⟩
  have heq : -2 * (d : ℝ) + (energy + 2 * (d : ℝ)) = energy := by ring
  have harea_le : shellArea d energy ≤ ENNReal.ofReal bound := by
    rw [← heq]
    exact harea (energy + 2 * (d : ℝ)) hshift_mem
  have hle := (velShellIntegral_le_mul_shellArea energy).trans (mul_le_mul' le_rfl harea_le)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hle

private lemma velShellIntegral_lipschitz_Icc (hd : 2 ≤ d) {lowShift : ℝ} (hlow : 0 < lowShift)
    (hlow_lt : lowShift < 1 / 50) :
    ∃ lip : ℝ, 0 ≤ lip ∧
      ∀ energy₁ ∈ Icc (-2 * (d : ℝ) + lowShift) (-2 * (d : ℝ) + 1 / 50),
      ∀ energy₂ ∈ Icc (-2 * (d : ℝ) + lowShift) (-2 * (d : ℝ) + 1 / 50),
        |(velShellIntegral d energy₁).toReal - (velShellIntegral d energy₂).toReal| ≤
          lip * |energy₁ - energy₂| := by
  obtain ⟨bound, hbound, harea⟩ := shellArea_lt_top_and_bounded hd hlow hlow_lt
  obtain ⟨coeff, hcoeff, hcmp⟩ := shell_compare hd lowShift (2 * √(d : ℝ)) hlow (by positivity)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hone_le_sqrt : (1 : ℝ) ≤ √(d : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hd1
  have hone_side : ∀ shift₁ ∈ Icc lowShift (1 / 50 : ℝ), ∀ shift₂ ∈ Icc lowShift (1 / 50 : ℝ),
      (velShellIntegral d (-2 * (d : ℝ) + shift₂)).toReal -
        (velShellIntegral d (-2 * (d : ℝ) + shift₁)).toReal ≤
        coeff * (2 * √(d : ℝ) * bound + bound) * |shift₁ - shift₂| := by
    intro shift₁ hshift₁ shift₂ hshift₂
    have harea₁ : shellArea d (-2 * (d : ℝ) + shift₁) ≤ ENNReal.ofReal bound :=
      harea shift₁ hshift₁
    have harea₁_ne : shellArea d (-2 * (d : ℝ) + shift₁) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top harea₁
    have harea₁_toReal : (shellArea d (-2 * (d : ℝ) + shift₁)).toReal ≤ bound := by
      have htmp := ENNReal.toReal_mono ENNReal.ofReal_ne_top harea₁
      rwa [ENNReal.toReal_ofReal hbound] at htmp
    have hvel₁_le : velShellIntegral d (-2 * (d : ℝ) + shift₁) ≤
        ENNReal.ofReal (2 * √(d : ℝ) * bound) := by
      calc velShellIntegral d (-2 * (d : ℝ) + shift₁)
          ≤ ENNReal.ofReal (2 * √(d : ℝ)) * shellArea d (-2 * (d : ℝ) + shift₁) :=
            velShellIntegral_le_mul_shellArea _
        _ ≤ ENNReal.ofReal (2 * √(d : ℝ)) * ENNReal.ofReal bound :=
            mul_le_mul' le_rfl harea₁
        _ = ENNReal.ofReal (2 * √(d : ℝ) * bound) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
    have hvel₁_ne : velShellIntegral d (-2 * (d : ℝ) + shift₁) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvel₁_le
    have hvel₁_toReal : (velShellIntegral d (-2 * (d : ℝ) + shift₁)).toReal ≤
        2 * √(d : ℝ) * bound := by
      have htmp := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvel₁_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at htmp
    have hstep : velShellIntegral d (-2 * (d : ℝ) + shift₂) ≤
        ENNReal.ofReal (1 + coeff * |shift₁ - shift₂|) *
            velShellIntegral d (-2 * (d : ℝ) + shift₁) +
          ENNReal.ofReal (coeff * |shift₁ - shift₂|) *
            shellArea d (-2 * (d : ℝ) + shift₁) :=
      hcmp shift₁ hshift₁ shift₂ hshift₂ (fun vec => √(speedSq vec.ofLp))
        (fun _ => Real.sqrt_nonneg _)
        (fun _ _ => sqrt_speedSq_le _)
        (fun vec₁ vec₂ _ _ => by
          have hlip2 := abs_sqrt_speedSq_sub_le vec₁ vec₂
          have hnorm : 0 ≤ ‖vec₁ - vec₂‖ := norm_nonneg _
          nlinarith)
    have hrhs_ne :
        ENNReal.ofReal (1 + coeff * |shift₁ - shift₂|) *
            velShellIntegral d (-2 * (d : ℝ) + shift₁) +
          ENNReal.ofReal (coeff * |shift₁ - shift₂|) *
            shellArea d (-2 * (d : ℝ) + shift₁) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvel₁_ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top harea₁_ne⟩
    have hreal := ENNReal.toReal_mono hrhs_ne hstep
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvel₁_ne)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top harea₁_ne),
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
    have hca : 0 ≤ coeff * |shift₁ - shift₂| := mul_nonneg hcoeff.le (abs_nonneg _)
    have hmul1 : coeff * |shift₁ - shift₂| *
        (velShellIntegral d (-2 * (d : ℝ) + shift₁)).toReal ≤
        coeff * |shift₁ - shift₂| * (2 * √(d : ℝ) * bound) :=
      mul_le_mul_of_nonneg_left hvel₁_toReal hca
    have hmul2 : coeff * |shift₁ - shift₂| *
        (shellArea d (-2 * (d : ℝ) + shift₁)).toReal ≤
        coeff * |shift₁ - shift₂| * bound :=
      mul_le_mul_of_nonneg_left harea₁_toReal hca
    have hexp : (1 + coeff * |shift₁ - shift₂|) *
        (velShellIntegral d (-2 * (d : ℝ) + shift₁)).toReal =
        (velShellIntegral d (-2 * (d : ℝ) + shift₁)).toReal +
          coeff * |shift₁ - shift₂| * (velShellIntegral d (-2 * (d : ℝ) + shift₁)).toReal := by
      ring
    have hrhs_exp : coeff * (2 * √(d : ℝ) * bound + bound) * |shift₁ - shift₂| =
        coeff * |shift₁ - shift₂| * (2 * √(d : ℝ) * bound) +
          coeff * |shift₁ - shift₂| * bound := by
      ring
    linarith
  refine ⟨coeff * (2 * √(d : ℝ) * bound + bound), by positivity, ?_⟩
  intro energy₁ henergy₁ energy₂ henergy₂
  let shift₁ : ℝ := energy₁ + 2 * (d : ℝ)
  let shift₂ : ℝ := energy₂ + 2 * (d : ℝ)
  have hshift₁ : shift₁ ∈ Icc lowShift (1 / 50 : ℝ) :=
    ⟨by simp only [shift₁]; linarith [henergy₁.1], by simp only [shift₁]; linarith [henergy₁.2]⟩
  have hshift₂ : shift₂ ∈ Icc lowShift (1 / 50 : ℝ) :=
    ⟨by simp only [shift₂]; linarith [henergy₂.1], by simp only [shift₂]; linarith [henergy₂.2]⟩
  have heq₁ : -2 * (d : ℝ) + shift₁ = energy₁ := by simp [shift₁]
  have heq₂ : -2 * (d : ℝ) + shift₂ = energy₂ := by simp [shift₂]
  have hdiff₁ : |shift₂ - shift₁| = |energy₁ - energy₂| := by
    rw [abs_sub_comm]
    congr 1; simp only [shift₁, shift₂]; ring
  have hdiff₂ : |shift₁ - shift₂| = |energy₁ - energy₂| := by
    congr 1; simp only [shift₁, shift₂]; ring
  rw [abs_sub_le_iff]
  constructor
  · have h1 := hone_side shift₂ hshift₂ shift₁ hshift₁
    rw [heq₁, heq₂, hdiff₁] at h1
    exact h1
  · have h2 := hone_side shift₁ hshift₁ shift₂ hshift₂
    rw [heq₁, heq₂, hdiff₂] at h2
    exact h2

private lemma continuousOn_velocityDensity (hd : 2 ≤ d) :
    ContinuousOn (velocityDensity d) (bottom d) := by
  intro energy₀ henergy₀
  apply ContinuousAt.continuousWithinAt
  let lowShift : ℝ := (energy₀ + 2 * (d : ℝ)) / 2
  have hlow : 0 < lowShift := by simp only [lowShift]; linarith [henergy₀.1]
  have hlow_lt : lowShift < 1 / 50 := by simp only [lowShift]; linarith [henergy₀.2]
  obtain ⟨lip, hlip, hbound⟩ := velShellIntegral_lipschitz_Icc hd hlow hlow_lt
  let scale : ℝ := ((2 * Real.pi) ^ d)⁻¹ / (d : ℝ)
  have hscale : 0 ≤ scale := by positivity
  refine continuousAt_of_lipschitz_Ioo (low := -2 * (d : ℝ) + lowShift)
    (high := -2 * (d : ℝ) + 1 / 50) (lip := scale * lip) (by positivity)
    ⟨by simp only [lowShift]; linarith [henergy₀.1], henergy₀.2⟩ ?_
  intro energy₁ henergy₁ energy₂ henergy₂
  have hbot₁ : energy₁ ∈ bottom d := ⟨by linarith [henergy₁.1], henergy₁.2⟩
  have hbot₂ : energy₂ ∈ bottom d := ⟨by linarith [henergy₂.1], henergy₂.2⟩
  rw [velocityDensity_eq_shell hd hbot₁, velocityDensity_eq_shell hd hbot₂]
  have hdiff : ((2 * Real.pi) ^ d)⁻¹ * (velShellIntegral d energy₁).toReal / (d : ℝ) -
      ((2 * Real.pi) ^ d)⁻¹ * (velShellIntegral d energy₂).toReal / (d : ℝ) =
      scale * ((velShellIntegral d energy₁).toReal - (velShellIntegral d energy₂).toReal) := by
    simp only [scale]; ring
  rw [hdiff, abs_mul, abs_of_nonneg hscale, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hbound energy₁ ⟨henergy₁.1.le, henergy₁.2.le⟩ energy₂ ⟨henergy₂.1.le, henergy₂.2.le⟩) hscale

private lemma pos_velocityDensity (hd : 2 ≤ d) {energy : ℝ} (henergy : energy ∈ bottom d) :
    0 < velocityDensity d energy := by
  rw [velocityDensity_eq_shell hd henergy]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hconst_pos : (0 : ℝ) < ((2 * Real.pi) ^ d)⁻¹ := by positivity
  refine div_pos (mul_pos hconst_pos ?_) hd_pos
  have hvel_ne_top : velShellIntegral d energy ≠ ⊤ := velShellIntegral_ne_top hd henergy
  have hvel_ne_zero : velShellIntegral d energy ≠ 0 := by
    have hrt_pos : 0 < √(3 * (energy + 2 * (d : ℝ))) :=
      Real.sqrt_pos.mpr (by linarith [henergy.1])
    have hlower : ENNReal.ofReal (√(3 * (energy + 2 * (d : ℝ)))) * shellArea d energy ≤
        velShellIntegral d energy := by
      calc ENNReal.ofReal (√(3 * (energy + 2 * (d : ℝ)))) * shellArea d energy
          = ∫⁻ _ in energyShell d energy, ENNReal.ofReal (√(3 * (energy + 2 * (d : ℝ))))
              ∂μHE[d - 1] := by
              rw [lintegral_const, Measure.restrict_apply_univ]; rfl
        _ ≤ velShellIntegral d energy := by
              refine setLIntegral_mono' (measurableSet_energyShell d energy) fun vec hvec => ?_
              exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt
                (speedSq_ge_three_mul_shift henergy hvec))
    have hprod_ne : ENNReal.ofReal (√(3 * (energy + 2 * (d : ℝ)))) * shellArea d energy ≠ 0 := by
      refine mul_ne_zero ?_ (shellArea_ne_zero hd henergy)
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      push_neg
      exact hrt_pos
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hprod_ne) hlower)
  exact ENNReal.toReal_pos hvel_ne_zero hvel_ne_top

private lemma momentum_integral_dir_eq (func : ℝ → ℝ) (hfunc : Continuous func)
    (dir₁ dir₂ : Fin d) :
    ∫ mom, func (dispersion mom) * (2 * Real.sin (mom dir₁)) ^ 2 ∂momentum d =
      ∫ mom, func (dispersion mom) * (2 * Real.sin (mom dir₂)) ^ 2 ∂momentum d := by
  let perm : Fin d ≃ Fin d := Equiv.swap dir₁ dir₂
  have hperm_meas : Measurable (fun mom : Fin d → ℝ => mom ∘ perm) :=
    measurable_pi_lambda fun idx => measurable_pi_apply (perm idx)
  have hmap : (momentum d).map (fun mom : Fin d → ℝ => mom ∘ perm) = momentum d := by
    rw [filterbounds_momentum_eq]
    have hsets_eq : ∀ sets : Fin d → Set ℝ, (∀ idx, MeasurableSet (sets idx)) →
        ((Measure.pi fun _ : Fin d => filterboundsCell).map
            (fun mom : Fin d → ℝ => mom ∘ perm)) (Set.univ.pi sets) =
          ∏ idx : Fin d, filterboundsCell (sets idx) := by
      intro sets hsets
      rw [Measure.map_apply hperm_meas (MeasurableSet.univ_pi hsets)]
      have hpre : (fun mom : Fin d → ℝ => mom ∘ perm) ⁻¹' Set.univ.pi sets =
          Set.univ.pi (fun idx => sets (perm.symm idx)) := by
        ext mom
        simp only [Set.mem_preimage, Set.mem_univ_pi, Function.comp_apply]
        exact ⟨fun hmem idx => by simpa using hmem (perm.symm idx),
          fun hmem idx => by simpa using hmem (perm idx)⟩
      rw [hpre, Measure.pi_pi]
      exact Equiv.prod_comp perm.symm (fun idx => filterboundsCell (sets idx))
    exact (Measure.pi_eq hsets_eq).symm
  let integrand : (Fin d → ℝ) → ℝ := fun mom =>
    func (dispersion mom) * (2 * Real.sin (mom dir₂)) ^ 2
  have hint_cont : Continuous integrand :=
    (hfunc.comp filterbounds_continuous_dispersion).mul
      ((continuous_const.mul (Real.continuous_sin.comp (continuous_apply dir₂))).pow 2)
  calc ∫ mom, func (dispersion mom) * (2 * Real.sin (mom dir₁)) ^ 2 ∂momentum d
      = ∫ mom, integrand (mom ∘ perm) ∂momentum d := by
          congr 1
          ext mom
          simp only [integrand, Function.comp_apply, dispersion_comp_equiv, perm,
            Equiv.swap_apply_right]
    _ = ∫ mom, integrand mom ∂(momentum d).map (fun mom => mom ∘ perm) :=
          (integral_map hperm_meas.aemeasurable hint_cont.aestronglyMeasurable).symm
    _ = ∫ mom, func (dispersion mom) * (2 * Real.sin (mom dir₂)) ^ 2 ∂momentum d := by
          rw [hmap]

private lemma momentum_integral_dir_eq_avg (func : ℝ → ℝ) (hfunc : Continuous func)
    (dir : Fin d) :
    (d : ℝ) * ∫ mom, func (dispersion mom) * (2 * Real.sin (mom dir)) ^ 2 ∂momentum d =
      ∫ mom, func (dispersion mom) * speedSq mom ∂momentum d := by
  haveI : IsProbabilityMeasure (momentum d) := filterbounds_isProbabilityMeasure_momentum
  obtain ⟨bound, hbound⟩ :=
    (isCompact_Icc : IsCompact (Icc (-(2 * d : ℝ)) (2 * d))).exists_bound_of_continuousOn
      hfunc.continuousOn
  have hint : ∀ idx : Fin d,
      Integrable (fun mom => func (dispersion mom) * (2 * Real.sin (mom idx)) ^ 2) (momentum d) := by
    intro idx
    have hcont : Continuous (fun mom : Fin d → ℝ =>
        func (dispersion mom) * (2 * Real.sin (mom idx)) ^ 2) :=
      (hfunc.comp filterbounds_continuous_dispersion).mul
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_apply idx))).pow 2)
    refine Integrable.of_bound hcont.aestronglyMeasurable (max bound 0 * 4) (ae_of_all _ fun mom => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖func (dispersion mom)‖ ≤ max bound 0 :=
      (hbound (dispersion mom) (filterbounds_dispersion_mem mom)).trans (le_max_left _ _)
    have h2 : (2 * Real.sin (mom idx)) ^ 2 ≤ 4 := by
      have hsin1 := Real.sin_le_one (mom idx)
      have hsin2 := Real.neg_one_le_sin (mom idx)
      nlinarith
    exact mul_le_mul h1 h2 (sq_nonneg _) (le_max_right _ _)
  calc (d : ℝ) * ∫ mom, func (dispersion mom) * (2 * Real.sin (mom dir)) ^ 2 ∂momentum d
      = ∑ _ : Fin d, ∫ mom, func (dispersion mom) * (2 * Real.sin (mom dir)) ^ 2 ∂momentum d := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ idx : Fin d, ∫ mom, func (dispersion mom) * (2 * Real.sin (mom idx)) ^ 2 ∂momentum d :=
        Finset.sum_congr rfl fun idx _ => momentum_integral_dir_eq func hfunc dir idx
    _ = ∫ mom, ∑ idx : Fin d, func (dispersion mom) * (2 * Real.sin (mom idx)) ^ 2 ∂momentum d := by
        rw [integral_finset_sum _ fun idx _ => hint idx]
    _ = ∫ mom, func (dispersion mom) * speedSq mom ∂momentum d := by
        congr 1
        ext mom
        rw [← Finset.mul_sum, speedSq_eq_sum_sin_sq]

private lemma map_withDensity_speedSq_restrict (hd : 2 ≤ d) :
    (((momentum d).withDensity (fun mom => ENNReal.ofReal (speedSq mom))).map dispersion).restrict
        (bottom d) =
      (volume.restrict (bottom d)).withDensity
        (fun energy => ENNReal.ofReal ((d : ℝ) * velocityDensity d energy)) := by
  ext setA hsetA
  have hsub_meas : MeasurableSet (setA ∩ bottom d) := hsetA.inter measurableSet_Ioo
  have hdisp_meas : Measurable (dispersion (d := d)) := filterbounds_continuous_dispersion.measurable
  rw [Measure.restrict_apply hsetA,
    Measure.map_apply hdisp_meas hsub_meas,
    withDensity_apply _ (hsub_meas.preimage hdisp_meas),
    withDensity_apply _ hsetA,
    Measure.restrict_restrict hsetA,
    ← lintegral_indicator (hsub_meas.preimage hdisp_meas)]
  have hind :
      (fun mom : Fin d → ℝ =>
          (dispersion ⁻¹' (setA ∩ bottom d)).indicator
            (fun mom => ENNReal.ofReal (speedSq mom)) mom) =
        fun mom : Fin d → ℝ =>
          (setA ∩ bottom d).indicator
            (fun _ => ENNReal.ofReal (speedSq (WithLp.toLp 2 mom).ofLp)) (dispersion mom) := by
    ext mom
    simp only [Set.indicator]
    by_cases hmem : dispersion mom ∈ setA ∩ bottom d
    · have hmem' : mom ∈ dispersion ⁻¹' (setA ∩ bottom d) := Set.mem_preimage.mpr hmem
      simp only [if_pos hmem', if_pos hmem]
    · have hmem' : mom ∉ dispersion ⁻¹' (setA ∩ bottom d) := mt Set.mem_preimage.mp hmem
      simp only [if_neg hmem', if_neg hmem]
  rw [hind]
  have hW_meas : Measurable (fun vec : Vec d => ENNReal.ofReal (speedSq vec.ofLp)) :=
    ENNReal.measurable_ofReal.comp (continuous_speedSq.measurable.comp continuous_ofLp.measurable)
  rw [shell_disintegration hd (fun vec => ENNReal.ofReal (speedSq vec.ofLp))
    hW_meas (setA ∩ bottom d) hsub_meas]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hsub_meas fun energy henergy => ?_
  have hinner :
      ∫⁻ vec in energyShell d energy,
          ENNReal.ofReal (speedSq vec.ofLp) * ENNReal.ofReal (√(speedSq vec.ofLp))⁻¹ ∂μHE[d - 1] =
        velShellIntegral d energy := by
    refine setLIntegral_congr_fun (measurableSet_energyShell d energy) fun vec _ => ?_
    rw [← ENNReal.ofReal_mul (speedSq_nonneg _), mul_inv_sqrt_eq_sqrt (speedSq_nonneg _)]
  rw [hinner, ← ENNReal.ofReal_toReal (velShellIntegral_ne_top hd henergy.2),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [velocityDensity_eq_shell hd henergy.2, mul_comm (d : ℝ), div_mul_cancel₀ _ hd_ne]

private lemma integral_speedSq_eq_velocityDensity (hd : 2 ≤ d) (func : ℝ → ℝ)
    (hfunc : Continuous func) (_hsupp : HasCompactSupport func) (htsupp : tsupport func ⊆ bottom d) :
    ∫ mom, func (dispersion mom) * speedSq mom ∂momentum d =
      (d : ℝ) * ∫ energy in bottom d, func energy * velocityDensity d energy := by
  let weightedMom : Measure (Fin d → ℝ) :=
    (momentum d).withDensity fun mom => ENNReal.ofReal (speedSq mom)
  have hspeed_meas : Measurable (fun mom : Fin d → ℝ => ENNReal.ofReal (speedSq mom)) :=
    ENNReal.measurable_ofReal.comp continuous_speedSq.measurable
  have hstep1 : ∫ mom, func (dispersion mom) * speedSq mom ∂momentum d =
      ∫ mom, func (dispersion mom) ∂weightedMom := by
    dsimp only [weightedMom]
    rw [integral_withDensity_eq_integral_toReal_smul hspeed_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    ext mom
    rw [smul_eq_mul, ENNReal.toReal_ofReal (speedSq_nonneg mom), mul_comm]
  have hstep2 : ∫ mom, func (dispersion mom) ∂weightedMom =
      ∫ energy, func energy ∂(weightedMom.map dispersion) :=
    (integral_map filterbounds_continuous_dispersion.measurable.aemeasurable
      hfunc.aestronglyMeasurable).symm
  have hzero_compl : ∀ energy, energy ∉ bottom d → func energy = 0 := by
    intro energy hnot
    by_contra hne
    exact hnot (htsupp (subset_tsupport func (Function.mem_support.mpr hne)))
  have hstep3 : ∫ energy, func energy ∂(weightedMom.map dispersion) =
      ∫ energy in bottom d, func energy ∂(weightedMom.map dispersion) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl).symm
  have hvel_aemeas :
      AEMeasurable (fun energy => ENNReal.ofReal ((d : ℝ) * velocityDensity d energy))
        (volume.restrict (bottom d)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuousOn_const.mul (continuousOn_velocityDensity hd)).aemeasurable measurableSet_Ioo)
  have hstep4 : ∫ energy in bottom d, func energy ∂(weightedMom.map dispersion) =
      ∫ energy in bottom d,
        (ENNReal.ofReal ((d : ℝ) * velocityDensity d energy)).toReal • func energy := by
    change ∫ energy, func energy ∂((((momentum d).withDensity
      fun mom => ENNReal.ofReal (speedSq mom)).map dispersion).restrict (bottom d)) = _
    rw [map_withDensity_speedSq_restrict hd]
    exact integral_withDensity_eq_integral_toReal_smul₀ hvel_aemeas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) func
  have hstep5 :
      ∫ energy in bottom d,
          (ENNReal.ofReal ((d : ℝ) * velocityDensity d energy)).toReal • func energy =
        (d : ℝ) * ∫ energy in bottom d, func energy * velocityDensity d energy := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun energy henergy => ?_
    have hnonneg : 0 ≤ (d : ℝ) * velocityDensity d energy :=
      mul_nonneg (Nat.cast_nonneg d) (pos_velocityDensity hd henergy).le
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnonneg]
    ring
  rw [hstep1, hstep2, hstep3, hstep4, hstep5]

/-- For `d ≥ 2`, `velocityDensity` is positive and continuous next to the bottom of the spectrum, and it is
the density of `v_l²` with respect to the free energy, for every direction `l`. -/
theorem velocity_density (hd : 2 ≤ d) :
    ContinuousOn (velocityDensity d) (bottom d) ∧ (∀ E ∈ bottom d, 0 < velocityDensity d E) ∧
      Walk.IsVelocityDensity d (bottom d) (velocityDensity d) := by
  refine ⟨continuousOn_velocityDensity hd, fun energy henergy => pos_velocityDensity hd henergy,
    continuousOn_velocityDensity hd, fun dir func hfunc hsupp htsupp => ?_⟩
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  apply mul_left_cancel₀ hd_ne
  rw [momentum_integral_dir_eq_avg func hfunc dir]
  exact integral_speedSq_eq_velocityDensity hd func hfunc hsupp htsupp

end AndersonDiffusion.Shells
