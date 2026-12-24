-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Shells.Density
public import AndersonDiffusion.Shells.Disintegration
public import AndersonDiffusion.Shells.Compare

/-!
# The free density of states near the bottom of the spectrum

`ρ₀(E)` of Section 1.1 is positive and locally Lipschitz for energies near the bottom of the
spectrum, and there it is the density of the law of `a(q)` under the normalized measure on the
momentum cell.
-/

@[expose] public section

namespace AndersonDiffusion.Shells

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

private noncomputable def shellArea (dim : ℕ) (ene : ℝ) : ℝ≥0∞ :=
  (μHE[dim - 1] : Measure (Vec dim)) (energyShell dim ene)

private noncomputable def shellInt (dim : ℕ) (ene : ℝ) : ℝ≥0∞ :=
  ∫⁻ mom in energyShell dim ene, ENNReal.ofReal (√(speedSq mom.ofLp))⁻¹ ∂μHE[dim - 1]

private noncomputable def truncWeight (c0 : ℝ) (mom : Vec d) : ℝ :=
  (max √(speedSq mom.ofLp) c0)⁻¹

private lemma continuous_coord (idx : Fin d) :
    Continuous (fun mom : Vec d => mom.ofLp idx) := by
  rw [Metric.continuous_iff]
  intro mom0 eps heps
  refine ⟨eps / (√(d : ℝ) + 1), div_pos heps (by positivity), fun mom hmom => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hmom
  have habs : |mom.ofLp idx - mom0.ofLp idx| ≤ √(d : ℝ) * ‖mom - mom0‖ := by
    have hsub : (mom - mom0) idx = mom idx - mom0 idx := by rw [PiLp.sub_apply]
    change |mom idx - mom0 idx| ≤ √(d : ℝ) * ‖mom - mom0‖
    rw [← hsub]
    exact (Finset.single_le_sum (fun idx' _ => abs_nonneg ((mom - mom0) idx'))
      (Finset.mem_univ idx)).trans (filterbounds_sum_abs_le (mom - mom0))
  have hle1 : √(d : ℝ) * ‖mom - mom0‖ ≤ (√(d : ℝ) + 1) * ‖mom - mom0‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hlt2 : (√(d : ℝ) + 1) * ‖mom - mom0‖ < (√(d : ℝ) + 1) * (eps / (√(d : ℝ) + 1)) :=
    mul_lt_mul_of_pos_left hmom (by positivity)
  have hcancel : (√(d : ℝ) + 1) * (eps / (√(d : ℝ) + 1)) = eps :=
    mul_div_cancel₀ eps (by positivity : (0 : ℝ) < √(d : ℝ) + 1).ne'
  linarith

private lemma measurableSet_energyShell (ene : ℝ) :
    MeasurableSet (energyShell d ene) := by
  have hcont_ofLp : Continuous (fun mom : Vec d => mom.ofLp) :=
    continuous_pi fun idx => continuous_coord idx
  have hbox : MeasurableSet {mom : Vec d | ∀ idx : Fin d, mom idx ∈ Set.Ico (-Real.pi) Real.pi} := by
    have heq : {mom : Vec d | ∀ idx : Fin d, mom idx ∈ Set.Ico (-Real.pi) Real.pi} =
        ⋂ idx : Fin d, (fun mom : Vec d => mom.ofLp idx) ⁻¹' Set.Ico (-Real.pi) Real.pi := by
      ext mom
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
    rw [heq]
    exact MeasurableSet.iInter fun idx => measurableSet_Ico.preimage (continuous_coord idx).measurable
  have hlevel : MeasurableSet {mom : Vec d | dispersion mom.ofLp = ene} := by
    have heq : {mom : Vec d | dispersion mom.ofLp = ene} =
        (fun mom : Vec d => dispersion mom.ofLp) ⁻¹' ({ene} : Set ℝ) := rfl
    rw [heq]
    exact (isClosed_singleton.preimage
      (filterbounds_continuous_dispersion.comp hcont_ofLp)).measurableSet
  exact hbox.inter hlevel

private lemma sin_lower_quad {val : ℝ} (hval : 0 ≤ val) :
    val - val ^ 2 / 2 ≤ Real.sin val := by
  have hg_deriv : ∀ pt : ℝ, HasDerivAt (fun arg => Real.cos arg - 1 + arg)
      (-Real.sin pt + 1) pt := fun pt =>
    ((Real.hasDerivAt_cos pt).sub_const 1).add (hasDerivAt_id pt)
  have hg_mono : Monotone (fun arg : ℝ => Real.cos arg - 1 + arg) := by
    refine monotone_of_deriv_nonneg (fun pt => (hg_deriv pt).differentiableAt) fun pt => ?_
    rw [(hg_deriv pt).deriv]
    linarith [Real.sin_le_one pt]
  have hf_deriv : ∀ pt : ℝ, HasDerivAt (fun arg => Real.sin arg - arg + arg ^ 2 / 2)
      (Real.cos pt - 1 + pt) pt := by
    intro pt
    have hpow : HasDerivAt (fun arg : ℝ => arg ^ 2 / 2) pt pt := by
      have hsq := (hasDerivAt_pow 2 pt).div_const (2 : ℝ)
      have hsimp : ((2 : ℕ) : ℝ) * pt ^ (2 - 1) / 2 = pt := by
        rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
        ring
      rwa [hsimp] at hsq
    exact ((Real.hasDerivAt_sin pt).sub (hasDerivAt_id pt)).add hpow
  have hf_diff : Differentiable ℝ (fun arg : ℝ => Real.sin arg - arg + arg ^ 2 / 2) :=
    fun pt => (hf_deriv pt).differentiableAt
  have hf_mono : MonotoneOn (fun arg : ℝ => Real.sin arg - arg + arg ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      hf_diff.continuous.continuousOn hf_diff.differentiableOn fun pt hpt => ?_
    rw [(hf_deriv pt).deriv]
    have hpt0 : (0 : ℝ) ≤ pt := interior_subset hpt
    have hg0 := hg_mono hpt0
    have hg_zero : Real.cos 0 - 1 + 0 = 0 := by norm_num
    linarith
  have hle := hf_mono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hval) hval
  have hzero : Real.sin 0 - 0 + 0 ^ 2 / 2 = 0 := by norm_num
  linarith

private lemma sin_mono_Icc : MonotoneOn Real.sin (Set.Icc 0 (Real.pi / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn fun pt hpt => ?_
  rw [(Real.hasDerivAt_sin pt).deriv]
  have hmem : pt ∈ Set.Icc 0 (Real.pi / 2) := interior_subset hpt
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hmem.1], hmem.2⟩

private lemma shell_bounds (_hd : 2 ≤ d) {sh : ℝ} (_hs0 : 0 < sh) (hs1 : sh ≤ 1 / 50)
    {mom : Vec d} (hmom : mom ∈ energyShell d (-2 * (d : ℝ) + sh)) :
    (∀ idx : Fin d, |mom idx| ≤ 1 / 4) ∧ 3 * sh ≤ speedSq mom.ofLp := by
  have hcos_half : ∀ val : ℝ, 1 - Real.cos val = 2 * Real.sin (val / 2) ^ 2 := by
    intro val
    have htwo : Real.cos val = Real.cos (2 * (val / 2)) := by
      congr 1
      ring
    rw [htwo, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (val / 2)]
  have hsh_eq : sh = 4 * ∑ idx : Fin d, Real.sin (mom.ofLp idx / 2) ^ 2 := by
    have hdisp : -2 * ∑ idx : Fin d, Real.cos (mom.ofLp idx) = -2 * (d : ℝ) + sh := hmom.2
    have hsum_one : ∑ _idx : Fin d, (1 : ℝ) = (d : ℝ) := by simp
    have hdiff : ∑ idx : Fin d, (1 - Real.cos (mom.ofLp idx)) =
        ∑ idx : Fin d, (2 * Real.sin (mom.ofLp idx / 2) ^ 2) :=
      Finset.sum_congr rfl fun idx _ => hcos_half (mom.ofLp idx)
    rw [Finset.sum_sub_distrib, hsum_one, ← Finset.mul_sum] at hdiff
    linarith
  have hsin_sq_le : ∀ idx : Fin d, Real.sin (mom.ofLp idx / 2) ^ 2 ≤ 1 / 200 := by
    intro idx
    have hsingle : Real.sin (mom.ofLp idx / 2) ^ 2 ≤
        ∑ idx' : Fin d, Real.sin (mom.ofLp idx' / 2) ^ 2 :=
      Finset.single_le_sum (f := fun idx' : Fin d => Real.sin (mom.ofLp idx' / 2) ^ 2)
        (fun idx' _ => sq_nonneg (Real.sin (mom.ofLp idx' / 2))) (Finset.mem_univ idx)
    linarith
  refine ⟨fun idx => ?_, ?_⟩
  · by_contra hgt
    push_neg at hgt
    have hbox := hmom.1 idx
    have habs_le_pi : |mom idx| ≤ Real.pi := abs_le.mpr ⟨hbox.1, hbox.2.le⟩
    have h18_mem : (1 / 8 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨by norm_num, by linarith [habs_le_pi, hgt]⟩
    have hhalf_mem : |mom idx| / 2 ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨by positivity, by linarith⟩
    have hsin_ge : 15 / 128 ≤ Real.sin (|mom idx| / 2) := by
      have hquad := sin_lower_quad (by norm_num : (0 : ℝ) ≤ 1 / 8)
      have hmono := sin_mono_Icc h18_mem hhalf_mem (by linarith)
      linarith
    have hsin_abs_sq : Real.sin (|mom idx| / 2) ^ 2 = Real.sin (mom.ofLp idx / 2) ^ 2 := by
      change Real.sin (|mom.ofLp idx| / 2) ^ 2 = Real.sin (mom.ofLp idx / 2) ^ 2
      rcases le_total 0 (mom.ofLp idx) with hpos | hneg
      · rw [abs_of_nonneg hpos]
      · rw [abs_of_nonpos hneg, neg_div, Real.sin_neg, neg_sq]
    have hsq_ge : (15 / 128 : ℝ) ^ 2 ≤ Real.sin (|mom idx| / 2) ^ 2 := by nlinarith
    linarith [hsq_ge, hsin_abs_sq, hsin_sq_le idx]
  · have hterm : ∀ idx : Fin d,
        12 * Real.sin (mom.ofLp idx / 2) ^ 2 ≤ (2 * Real.sin (mom.ofLp idx)) ^ 2 := by
      intro idx
      have htwo : Real.sin (mom.ofLp idx) = Real.sin (2 * (mom.ofLp idx / 2)) := by
        congr 1
        ring
      rw [htwo, Real.sin_two_mul]
      have hpyth := Real.sin_sq_add_cos_sq (mom.ofLp idx / 2)
      have hle := hsin_sq_le idx
      have hcos_sq : (3 / 4 : ℝ) ≤ Real.cos (mom.ofLp idx / 2) ^ 2 := by linarith
      have hsq_eq : (2 * (2 * Real.sin (mom.ofLp idx / 2) * Real.cos (mom.ofLp idx / 2))) ^ 2 =
          16 * Real.sin (mom.ofLp idx / 2) ^ 2 * Real.cos (mom.ofLp idx / 2) ^ 2 := by ring
      rw [hsq_eq]
      nlinarith [sq_nonneg (Real.sin (mom.ofLp idx / 2))]
    have hsum := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hterm idx
    rw [← Finset.mul_sum] at hsum
    change 3 * sh ≤ ∑ idx : Fin d, (2 * Real.sin (mom.ofLp idx)) ^ 2
    linarith

private lemma abs_sin_sub_le (val1 val2 : ℝ) :
    |Real.sin val1 - Real.sin val2| ≤ |val1 - val2| := by
  have hsub_deriv : ∀ pt : ℝ, HasDerivAt (fun arg => arg - Real.sin arg) (1 - Real.cos pt) pt :=
    fun pt => (hasDerivAt_id pt).sub (Real.hasDerivAt_sin pt)
  have hsub_mono : Monotone (fun arg : ℝ => arg - Real.sin arg) := by
    refine monotone_of_deriv_nonneg (fun pt => (hsub_deriv pt).differentiableAt) fun pt => ?_
    rw [(hsub_deriv pt).deriv]
    linarith [Real.cos_le_one pt]
  have hadd_deriv : ∀ pt : ℝ, HasDerivAt (fun arg => arg + Real.sin arg) (1 + Real.cos pt) pt :=
    fun pt => (hasDerivAt_id pt).add (Real.hasDerivAt_sin pt)
  have hadd_mono : Monotone (fun arg : ℝ => arg + Real.sin arg) := by
    refine monotone_of_deriv_nonneg (fun pt => (hadd_deriv pt).differentiableAt) fun pt => ?_
    rw [(hadd_deriv pt).deriv]
    linarith [Real.neg_one_le_cos pt]
  rcases le_total val1 val2 with hle | hle
  · have h1 := hsub_mono hle
    have h2 := hadd_mono hle
    rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_sub_le_iff]
    constructor <;> linarith
  · have h1 := hsub_mono hle
    have h2 := hadd_mono hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_le_iff]
    constructor <;> linarith

private lemma speedSq_props :
    (∀ mom : Vec d, 0 ≤ speedSq mom.ofLp) ∧
    (∀ mom : Vec d, √(speedSq mom.ofLp) ≤ 2 * (d : ℝ)) ∧
    Measurable (fun mom : Vec d => √(speedSq mom.ofLp)) ∧
    (∀ mom mom' : Vec d, |√(speedSq mom.ofLp) - √(speedSq mom'.ofLp)| ≤ 2 * ‖mom - mom'‖) := by
  refine ⟨fun mom => Finset.sum_nonneg fun _ _ => sq_nonneg _, fun mom => ?_, ?_, fun mom mom' => ?_⟩
  · have hle_sq : speedSq mom.ofLp ≤ (2 * (d : ℝ)) ^ 2 := by
      have hsum_le : speedSq mom.ofLp ≤ ∑ _idx : Fin d, (4 : ℝ) := by
        refine Finset.sum_le_sum fun idx _ => ?_
        have hsin := abs_le.mp (Real.abs_sin_le_one (mom.ofLp idx))
        nlinarith
      have hcard : (∑ _idx : Fin d, (4 : ℝ)) = 4 * (d : ℝ) := by
        simp [mul_comm]
      have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
        have hnat : d ≤ d * d := Nat.le_mul_self d
        have hcast : (d : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        nlinarith
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hle_sq⟩
  · have hcont_sq : Continuous (fun mom : Vec d => speedSq mom.ofLp) :=
      continuous_finset_sum _ fun idx _ =>
        (continuous_const.mul (Real.continuous_sin.comp (continuous_coord idx))).pow 2
    exact (Real.continuous_sqrt.comp hcont_sq).measurable
  · let vel : Vec d → Vec d :=
      fun vec => WithLp.toLp 2 (fun idx : Fin d => 2 * Real.sin (vec.ofLp idx))
    have hnorm_vel : ∀ vec : Vec d, ‖vel vec‖ = √(speedSq vec.ofLp) := by
      intro vec
      rw [EuclideanSpace.norm_eq]
      congr 1
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hdiff_le : ‖vel mom - vel mom'‖ ≤ 2 * ‖mom - mom'‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      have hsum_le : ∑ idx : Fin d, ‖(vel mom - vel mom') idx‖ ^ 2 ≤
          4 * ∑ idx : Fin d, ‖(mom - mom') idx‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun idx _ => ?_
        rw [PiLp.sub_apply, PiLp.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        have hlip : (Real.sin (mom.ofLp idx) - Real.sin (mom'.ofLp idx)) ^ 2 ≤
            (mom.ofLp idx - mom'.ofLp idx) ^ 2 :=
          sq_le_sq.mpr (abs_sin_sub_le (mom.ofLp idx) (mom'.ofLp idx))
        have hmul : (2 * Real.sin (mom.ofLp idx) - 2 * Real.sin (mom'.ofLp idx)) ^ 2 =
            4 * (Real.sin (mom.ofLp idx) - Real.sin (mom'.ofLp idx)) ^ 2 := by ring
        change (2 * Real.sin (mom.ofLp idx) - 2 * Real.sin (mom'.ofLp idx)) ^ 2 ≤
          4 * (mom.ofLp idx - mom'.ofLp idx) ^ 2
        rw [hmul]
        linarith
      have hsqrt4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc
        √(∑ idx : Fin d, ‖(vel mom - vel mom') idx‖ ^ 2)
            ≤ √(4 * ∑ idx : Fin d, ‖(mom - mom') idx‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = √(4 : ℝ) * √(∑ idx : Fin d, ‖(mom - mom') idx‖ ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = 2 * √(∑ idx : Fin d, ‖(mom - mom') idx‖ ^ 2) := by rw [hsqrt4]
    rw [← hnorm_vel mom, ← hnorm_vel mom']
    exact (abs_norm_sub_norm_le (vel mom) (vel mom')).trans hdiff_le

private lemma rho0_eq_toReal {ene : ℝ} (_hene : ene ∈ bottom d) :
    rho0 d ene = ((2 * Real.pi) ^ d)⁻¹ * (shellInt d ene).toReal := by
  unfold rho0 shellInt
  congr 1
  exact integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun mom => inv_nonneg.mpr (Real.sqrt_nonneg _))
    (measurable_inv.comp speedSq_props.2.2.1).aestronglyMeasurable

private lemma truncWeight_props {c0 : ℝ} (hc0 : 0 < c0) :
    (∀ mom : Vec d, 0 ≤ truncWeight c0 mom) ∧
    (∀ mom : Vec d, truncWeight c0 mom ≤ c0⁻¹) ∧
    (∀ mom mom' : Vec d,
      |truncWeight c0 mom - truncWeight c0 mom'| ≤ 2 * c0⁻¹ ^ 2 * ‖mom - mom'‖) := by
  refine ⟨fun mom => ?_, fun mom => ?_, fun mom mom' => ?_⟩
  · exact inv_nonneg.mpr (le_trans hc0.le (le_max_right _ _))
  · exact inv_anti₀ hc0 (le_max_right _ _)
  · set val1 := max √(speedSq mom.ofLp) c0
    set val2 := max √(speedSq mom'.ofLp) c0
    have hv1 : c0 ≤ val1 := le_max_right _ _
    have hv2 : c0 ≤ val2 := le_max_right _ _
    have hv1_pos : 0 < val1 := lt_of_lt_of_le hc0 hv1
    have hv2_pos : 0 < val2 := lt_of_lt_of_le hc0 hv2
    have hdiff : truncWeight c0 mom - truncWeight c0 mom' = (val2 - val1) / (val1 * val2) := by
      change val1⁻¹ - val2⁻¹ = (val2 - val1) / (val1 * val2)
      rw [eq_div_iff (mul_ne_zero hv1_pos.ne' hv2_pos.ne'), sub_mul,
        inv_mul_cancel_left₀ hv1_pos.ne', mul_comm val1 val2, inv_mul_cancel_left₀ hv2_pos.ne']
    have hmax_lip : |val2 - val1| ≤ |√(speedSq mom.ofLp) - √(speedSq mom'.ofLp)| := by
      rw [abs_sub_comm val2 val1, abs_sub_le_iff]
      have hsub1 : val1 - val2 ≤ |√(speedSq mom.ofLp) - √(speedSq mom'.ofLp)| := by
        rw [sub_le_iff_le_add]
        exact max_le
          (by linarith [le_max_left √(speedSq mom'.ofLp) c0,
            le_abs_self (√(speedSq mom.ofLp) - √(speedSq mom'.ofLp))])
          (by linarith [le_max_right √(speedSq mom'.ofLp) c0,
            abs_nonneg (√(speedSq mom.ofLp) - √(speedSq mom'.ofLp))])
      have hsub2 : val2 - val1 ≤ |√(speedSq mom.ofLp) - √(speedSq mom'.ofLp)| := by
        rw [sub_le_iff_le_add]
        exact max_le
          (by linarith [le_max_left √(speedSq mom.ofLp) c0,
            neg_le_abs (√(speedSq mom.ofLp) - √(speedSq mom'.ofLp))])
          (by linarith [le_max_right √(speedSq mom.ofLp) c0,
            abs_nonneg (√(speedSq mom.ofLp) - √(speedSq mom'.ofLp))])
      exact ⟨hsub1, hsub2⟩
    have hprod : c0 ^ 2 ≤ val1 * val2 := by
      rw [sq]
      exact mul_le_mul hv1 hv2 hc0.le hv1_pos.le
    rw [hdiff, abs_div, abs_of_pos (mul_pos hv1_pos hv2_pos)]
    have hnum : |val2 - val1| ≤ 2 * ‖mom - mom'‖ :=
      hmax_lip.trans (speedSq_props.2.2.2 mom mom')
    calc
      |val2 - val1| / (val1 * val2)
          ≤ (2 * ‖mom - mom'‖) / (val1 * val2) :=
            div_le_div_of_nonneg_right hnum (mul_pos hv1_pos hv2_pos).le
      _ ≤ (2 * ‖mom - mom'‖) / c0 ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hc0 2) hprod
      _ = 2 * c0⁻¹ ^ 2 * ‖mom - mom'‖ := by
            rw [inv_pow]
            ring

private lemma lintegral_truncWeight_eq_shellInt (hd : 2 ≤ d) {s0 sh : ℝ} (hs0 : 0 < s0)
    (hsh : sh ∈ Set.Icc s0 (1 / 50 : ℝ)) :
    ∫⁻ mom in energyShell d (-2 * (d : ℝ) + sh),
        ENNReal.ofReal (truncWeight √(3 * s0) mom) ∂μHE[d - 1] =
      shellInt d (-2 * (d : ℝ) + sh) := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_energyShell _)] with mom hmom
  have hlow : 3 * sh ≤ speedSq mom.ofLp :=
    (shell_bounds hd (lt_of_lt_of_le hs0 hsh.1) hsh.2 hmom).2
  have hsqrt : √(3 * s0) ≤ √(speedSq mom.ofLp) :=
    Real.sqrt_le_sqrt (by linarith [hsh.1])
  simp only [truncWeight, max_eq_left hsqrt]

private lemma shell_compare_pair (hd : 2 ≤ d) {s0 : ℝ} (hs0 : 0 < s0) :
    ∃ constC : ℝ, 0 < constC ∧
      ∀ sh ∈ Set.Icc s0 (1 / 50 : ℝ), ∀ sh' ∈ Set.Icc s0 (1 / 50 : ℝ),
        shellArea d (-2 * (d : ℝ) + sh') ≤
          ENNReal.ofReal (1 + 2 * constC * |sh - sh'|) * shellArea d (-2 * (d : ℝ) + sh) ∧
        shellInt d (-2 * (d : ℝ) + sh') ≤
          ENNReal.ofReal (1 + constC * |sh - sh'|) * shellInt d (-2 * (d : ℝ) + sh) +
            ENNReal.ofReal (constC * |sh - sh'|) * shellArea d (-2 * (d : ℝ) + sh) := by
  set c0 := √(3 * s0)
  have hc0 : 0 < c0 := Real.sqrt_pos.mpr (by linarith)
  set boundB := max 1 (max c0⁻¹ (2 * c0⁻¹ ^ 2))
  have hB : 0 ≤ boundB := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨constC, hCpos, hcmp⟩ := shell_compare hd s0 boundB hs0 hB
  refine ⟨constC, hCpos, fun sh hsh sh' hsh' => ⟨?_, ?_⟩⟩
  · have hone := hcmp sh hsh sh' hsh' (fun _ => (1 : ℝ))
      (fun _ => zero_le_one)
      (fun _ _ => le_max_left _ _)
      (fun mom mom' _ _ => by simp only [sub_self, abs_zero]; positivity)
    simp only [ENNReal.ofReal_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at hone
    calc
      shellArea d (-2 * (d : ℝ) + sh')
          ≤ ENNReal.ofReal (1 + constC * |sh - sh'|) * shellArea d (-2 * (d : ℝ) + sh) +
              ENNReal.ofReal (constC * |sh - sh'|) * shellArea d (-2 * (d : ℝ) + sh) := hone
      _ = (ENNReal.ofReal (1 + constC * |sh - sh'|) +
              ENNReal.ofReal (constC * |sh - sh'|)) * shellArea d (-2 * (d : ℝ) + sh) := by
            rw [← add_mul]
      _ = ENNReal.ofReal (1 + 2 * constC * |sh - sh'|) * shellArea d (-2 * (d : ℝ) + sh) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              show (1 + constC * |sh - sh'|) + constC * |sh - sh'| =
                1 + 2 * constC * |sh - sh'| by ring]
  · have htr := truncWeight_props (d := d) hc0
    have hw := hcmp sh hsh sh' hsh' (truncWeight c0)
      htr.1
      (fun mom _ => (htr.2.1 mom).trans ((le_max_left _ _).trans (le_max_right _ _)))
      (fun mom mom' _ _ => (htr.2.2 mom mom').trans
        (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)))
    rw [lintegral_truncWeight_eq_shellInt hd hs0 hsh',
      lintegral_truncWeight_eq_shellInt hd hs0 hsh] at hw
    exact hw

private lemma lintegral_shellArea_bottom_lt_top (hd : 2 ≤ d) :
    ∫⁻ ene in bottom d, shellArea d ene < ⊤ := by
  have hW_meas : Measurable (fun mom : Vec d => ENNReal.ofReal √(speedSq mom.ofLp)) :=
    ENNReal.measurable_ofReal.comp speedSq_props.2.2.1
  have hdis := shell_disintegration hd (fun mom : Vec d => ENNReal.ofReal √(speedSq mom.ofLp))
    hW_meas (bottom d) isOpen_Ioo.measurableSet
  have hlhs_le :
      ∫⁻ mom, (bottom d).indicator
        (fun _ => ENNReal.ofReal √(speedSq (WithLp.toLp 2 mom).ofLp)) (dispersion mom) ∂momentum d ≤
        ENNReal.ofReal (2 * (d : ℝ)) := by
    calc
      _ ≤ ∫⁻ _ : Fin d → ℝ, ENNReal.ofReal (2 * (d : ℝ)) ∂momentum d := by
        refine lintegral_mono fun mom => ?_
        by_cases hmem : dispersion mom ∈ bottom d
        · simp only [Set.indicator, if_pos hmem]
          exact ENNReal.ofReal_le_ofReal (speedSq_props.2.1 (WithLp.toLp 2 mom))
        · simp only [Set.indicator, if_neg hmem]
          exact zero_le
      _ = ENNReal.ofReal (2 * (d : ℝ)) * (momentum d) Set.univ := lintegral_const _
      _ = ENNReal.ofReal (2 * (d : ℝ)) := by
        haveI : IsProbabilityMeasure (momentum d) := filterbounds_isProbabilityMeasure_momentum
        rw [measure_univ, mul_one]
  have hrhs_eq :
      ∫⁻ ene in bottom d, ∫⁻ mom in energyShell d ene,
        ENNReal.ofReal √(speedSq mom.ofLp) * ENNReal.ofReal (√(speedSq mom.ofLp))⁻¹ ∂μHE[d - 1] =
      ∫⁻ ene in bottom d, shellArea d ene := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with ene hene
    have hsh0 : 0 < ene + 2 * (d : ℝ) := by linarith [hene.1]
    have hsh1 : ene + 2 * (d : ℝ) ≤ 1 / 50 := by linarith [hene.2]
    have hene_eq : ene = -2 * (d : ℝ) + (ene + 2 * (d : ℝ)) := by ring
    calc
      ∫⁻ mom in energyShell d ene,
          ENNReal.ofReal √(speedSq mom.ofLp) * ENNReal.ofReal (√(speedSq mom.ofLp))⁻¹ ∂μHE[d - 1]
          = ∫⁻ _ in energyShell d ene, (1 : ℝ≥0∞) ∂μHE[d - 1] := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_mem (measurableSet_energyShell ene)] with mom hmom
            rw [hene_eq] at hmom
            have hspd_pos : 0 < √(speedSq mom.ofLp) :=
              Real.sqrt_pos.mpr (by linarith [(shell_bounds hd hsh0 hsh1 hmom).2])
            rw [← ENNReal.ofReal_mul hspd_pos.le, mul_inv_cancel₀ hspd_pos.ne', ENNReal.ofReal_one]
      _ = shellArea d ene := by
            rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
            rfl
  rw [hrhs_eq] at hdis
  have hprod_lt :
      ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ * ∫⁻ ene in bottom d, shellArea d ene < ⊤ :=
    lt_of_le_of_lt (hdis ▸ hlhs_le) ENNReal.ofReal_lt_top
  have hconst_ne : ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  by_contra hnot
  rw [not_lt, top_le_iff] at hnot
  rw [hnot, ENNReal.mul_top hconst_ne] at hprod_lt
  exact lt_irrefl _ hprod_lt

private lemma shell_bounds_uniform (hd : 2 ≤ d) {s0 : ℝ} (hs0 : 0 < s0) (hs0' : s0 < 1 / 50) :
    ∃ (constC areaBound intBound : ℝ), 0 < constC ∧ 0 ≤ areaBound ∧ 0 ≤ intBound ∧
      (∀ sh ∈ Set.Icc s0 (1 / 50 : ℝ),
        shellArea d (-2 * (d : ℝ) + sh) ≤ ENNReal.ofReal areaBound ∧
        shellInt d (-2 * (d : ℝ) + sh) ≤ ENNReal.ofReal intBound) ∧
      (∀ sh ∈ Set.Icc s0 (1 / 50 : ℝ), ∀ sh' ∈ Set.Icc s0 (1 / 50 : ℝ),
        shellInt d (-2 * (d : ℝ) + sh') ≤
          ENNReal.ofReal (1 + constC * |sh - sh'|) * shellInt d (-2 * (d : ℝ) + sh) +
            ENNReal.ofReal (constC * |sh - sh'|) * shellArea d (-2 * (d : ℝ) + sh)) := by
  obtain ⟨constC, hCpos, hcmp⟩ := shell_compare_pair hd hs0
  have hfin := lintegral_shellArea_bottom_lt_top hd
  have hex : ∃ ene1 ∈ Set.Ioo (-2 * (d : ℝ) + s0) (-2 * (d : ℝ) + 1 / 50),
      shellArea d ene1 ≠ ⊤ := by
    by_contra hnot
    push_neg at hnot
    have hsub : Set.Ioo (-2 * (d : ℝ) + s0) (-2 * (d : ℝ) + 1 / 50) ⊆ bottom d :=
      fun ene hene => ⟨by linarith [hene.1], hene.2⟩
    have htop_le : ⊤ ≤ ∫⁻ ene in bottom d, shellArea d ene := by
      have hvol_pos : (0 : ℝ) < (-2 * (d : ℝ) + 1 / 50) - (-2 * (d : ℝ) + s0) := by linarith
      calc
        (⊤ : ℝ≥0∞) = ⊤ * volume (Set.Ioo (-2 * (d : ℝ) + s0) (-2 * (d : ℝ) + 1 / 50)) := by
          rw [Real.volume_Ioo, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hvol_pos).ne']
        _ = ∫⁻ _ in Set.Ioo (-2 * (d : ℝ) + s0) (-2 * (d : ℝ) + 1 / 50), (⊤ : ℝ≥0∞) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
        _ = ∫⁻ ene in Set.Ioo (-2 * (d : ℝ) + s0) (-2 * (d : ℝ) + 1 / 50), shellArea d ene := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with ene hene
          exact (hnot ene hene).symm
        _ ≤ ∫⁻ ene in bottom d, shellArea d ene := lintegral_mono_set hsub
    exact not_lt_of_ge htop_le hfin
  obtain ⟨ene1, hene1_mem, hene1_fin⟩ := hex
  set sh1 := ene1 + 2 * (d : ℝ)
  have hsh1_mem : sh1 ∈ Set.Icc s0 (1 / 50 : ℝ) :=
    ⟨by linarith [hene1_mem.1], by linarith [hene1_mem.2]⟩
  have hene1_eq : -2 * (d : ℝ) + sh1 = ene1 := by ring
  have harea1_fin : shellArea d (-2 * (d : ℝ) + sh1) ≠ ⊤ := by rwa [hene1_eq]
  set areaBound := (1 + 2 * constC * (1 / 50)) * (shellArea d (-2 * (d : ℝ) + sh1)).toReal
  set intBound := (√(3 * s0))⁻¹ * areaBound
  have hareaB_nonneg : 0 ≤ areaBound := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hintB_nonneg : 0 ≤ intBound := mul_nonneg (by positivity) hareaB_nonneg
  refine ⟨constC, areaBound, intBound, hCpos, hareaB_nonneg, hintB_nonneg, ?_,
    fun sh hsh sh' hsh' => (hcmp sh hsh sh' hsh').2⟩
  intro sh hsh
  have hdist : |sh1 - sh| ≤ 1 / 50 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hsh.1, hsh.2, hsh1_mem.1, hsh1_mem.2]
  have harea_le : shellArea d (-2 * (d : ℝ) + sh) ≤ ENNReal.ofReal areaBound := by
    have hcoeff : 1 + 2 * constC * |sh1 - sh| ≤ 1 + 2 * constC * (1 / 50) := by
      have hmul := mul_le_mul_of_nonneg_left hdist (by positivity : (0 : ℝ) ≤ 2 * constC)
      linarith
    calc
      shellArea d (-2 * (d : ℝ) + sh)
          ≤ ENNReal.ofReal (1 + 2 * constC * |sh1 - sh|) * shellArea d (-2 * (d : ℝ) + sh1) :=
            (hcmp sh1 hsh1_mem sh hsh).1
      _ ≤ ENNReal.ofReal (1 + 2 * constC * (1 / 50)) * shellArea d (-2 * (d : ℝ) + sh1) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff) le_rfl
      _ = ENNReal.ofReal (1 + 2 * constC * (1 / 50)) *
            ENNReal.ofReal (shellArea d (-2 * (d : ℝ) + sh1)).toReal := by
            rw [ENNReal.ofReal_toReal harea1_fin]
      _ = ENNReal.ofReal areaBound := by
            rw [← ENNReal.ofReal_mul (by positivity)]
  have hint_le : shellInt d (-2 * (d : ℝ) + sh) ≤ ENNReal.ofReal intBound := by
    have hc0_pos : 0 < √(3 * s0) := Real.sqrt_pos.mpr (by linarith)
    calc
      shellInt d (-2 * (d : ℝ) + sh)
          ≤ ∫⁻ _ in energyShell d (-2 * (d : ℝ) + sh), ENNReal.ofReal (√(3 * s0))⁻¹ ∂μHE[d - 1] := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem (measurableSet_energyShell _)] with mom hmom
            have hlow := (shell_bounds hd (lt_of_lt_of_le hs0 hsh.1) hsh.2 hmom).2
            exact ENNReal.ofReal_le_ofReal
              (inv_anti₀ hc0_pos (Real.sqrt_le_sqrt (by linarith [hsh.1])))
      _ = ENNReal.ofReal (√(3 * s0))⁻¹ * shellArea d (-2 * (d : ℝ) + sh) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
            rfl
      _ ≤ ENNReal.ofReal (√(3 * s0))⁻¹ * ENNReal.ofReal areaBound :=
            mul_le_mul' le_rfl harea_le
      _ = ENNReal.ofReal intBound := by rw [← ENNReal.ofReal_mul (by positivity)]
  exact ⟨harea_le, hint_le⟩

private lemma rho0_lipschitzOn_Ioo (hd : 2 ≤ d) {s0 : ℝ} (hs0 : 0 < s0) (hs0' : s0 < 1 / 50) :
    ∃ lipK : NNReal,
      LipschitzOnWith lipK (rho0 d) (Set.Ioo (-2 * (d : ℝ) + s0) (-2 * (d : ℝ) + 1 / 50)) := by
  obtain ⟨constC, areaBound, intBound, hCpos, hareaB, hintB, hbound, hcmp⟩ :=
    shell_bounds_uniform hd hs0 hs0'
  set lipReal : ℝ := ((2 * Real.pi) ^ d)⁻¹ * (constC * (intBound + areaBound))
  have hlip_nonneg : 0 ≤ lipReal := by positivity
  refine ⟨⟨lipReal, hlip_nonneg⟩, lipschitzOnWith_iff_dist_le_mul.mpr fun ene1 hene1 ene2 hene2 => ?_⟩
  have hsh_sub : ∀ {ene : ℝ},
      ene ∈ Set.Ioo (-2 * (d : ℝ) + s0) (-2 * (d : ℝ) + 1 / 50) →
      ene ∈ bottom d ∧ ene + 2 * (d : ℝ) ∈ Set.Icc s0 (1 / 50 : ℝ) := fun hene =>
    ⟨⟨by linarith [hene.1], hene.2⟩, ⟨by linarith [hene.1], by linarith [hene.2]⟩⟩
  have hstep : ∀ {sh sh' : ℝ}, sh ∈ Set.Icc s0 (1 / 50 : ℝ) → sh' ∈ Set.Icc s0 (1 / 50 : ℝ) →
      (shellInt d (-2 * (d : ℝ) + sh')).toReal - (shellInt d (-2 * (d : ℝ) + sh)).toReal ≤
        constC * (intBound + areaBound) * |sh - sh'| := by
    intro sh sh' hsh hsh'
    have ha_le := (hbound sh hsh).1
    have hi_le := (hbound sh hsh).2
    have ha_ne : shellArea d (-2 * (d : ℝ) + sh) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha_le
    have hi_ne : shellInt d (-2 * (d : ℝ) + sh) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi_le
    have hrhs_ne :
        ENNReal.ofReal (1 + constC * |sh - sh'|) * shellInt d (-2 * (d : ℝ) + sh) +
          ENNReal.ofReal (constC * |sh - sh'|) * shellArea d (-2 * (d : ℝ) + sh) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi_ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha_ne⟩
    have hto := ENNReal.toReal_mono hrhs_ne (hcmp sh hsh sh' hsh')
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi_ne)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha_ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hto
    have ha_real : (shellArea d (-2 * (d : ℝ) + sh)).toReal ≤ areaBound :=
      ENNReal.toReal_le_of_le_ofReal hareaB ha_le
    have hi_real : (shellInt d (-2 * (d : ℝ) + sh)).toReal ≤ intBound :=
      ENNReal.toReal_le_of_le_ofReal hintB hi_le
    have hmul1 := mul_le_mul_of_nonneg_left hi_real (mul_nonneg hCpos.le (abs_nonneg (sh - sh')))
    have hmul2 := mul_le_mul_of_nonneg_left ha_real (mul_nonneg hCpos.le (abs_nonneg (sh - sh')))
    linarith
  set sh1 := ene1 + 2 * (d : ℝ)
  set sh2 := ene2 + 2 * (d : ℝ)
  have h1 := hsh_sub hene1
  have h2 := hsh_sub hene2
  have he1 : -2 * (d : ℝ) + sh1 = ene1 := by ring
  have he2 : -2 * (d : ℝ) + sh2 = ene2 := by ring
  have habs_int : |(shellInt d ene1).toReal - (shellInt d ene2).toReal| ≤
      constC * (intBound + areaBound) * |ene1 - ene2| := by
    have hsub1 := hstep h2.2 h1.2
    have hsub2 := hstep h1.2 h2.2
    rw [he1, he2] at hsub1 hsub2
    have hsh_eq1 : |sh2 - sh1| = |ene1 - ene2| := by
      rw [abs_sub_comm]
      congr 1
      ring
    have hsh_eq2 : |sh1 - sh2| = |ene1 - ene2| := by
      congr 1
      ring
    rw [hsh_eq1] at hsub1
    rw [hsh_eq2] at hsub2
    exact abs_sub_le_iff.mpr ⟨hsub1, hsub2⟩
  rw [Real.dist_eq, Real.dist_eq, rho0_eq_toReal h1.1, rho0_eq_toReal h2.1,
    ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 * Real.pi) ^ d)⁻¹)]
  change ((2 * Real.pi) ^ d)⁻¹ * |(shellInt d ene1).toReal - (shellInt d ene2).toReal| ≤
    lipReal * |ene1 - ene2|
  calc
    ((2 * Real.pi) ^ d)⁻¹ * |(shellInt d ene1).toReal - (shellInt d ene2).toReal|
        ≤ ((2 * Real.pi) ^ d)⁻¹ * (constC * (intBound + areaBound) * |ene1 - ene2|) :=
          mul_le_mul_of_nonneg_left habs_int (by positivity)
    _ = lipReal * |ene1 - ene2| := by ring

private lemma rho0_locallyLipschitzOn (hd : 2 ≤ d) :
    LocallyLipschitzOn (bottom d) (rho0 d) := by
  intro ene hene
  set s0 := (ene + 2 * (d : ℝ)) / 2
  have hs0 : 0 < s0 := by dsimp only [s0]; linarith [hene.1]
  have hs0' : s0 < 1 / 50 := by dsimp only [s0]; linarith [hene.2]
  obtain ⟨lipK, hlip⟩ := rho0_lipschitzOn_Ioo hd hs0 hs0'
  refine ⟨lipK, Set.Ioo (-2 * (d : ℝ) + s0) (-2 * (d : ℝ) + 1 / 50), ?_, hlip⟩
  exact mem_nhdsWithin_of_mem_nhds
    (isOpen_Ioo.mem_nhds ⟨by dsimp only [s0]; linarith [hene.1], hene.2⟩)

private lemma rho0_continuousOn (hd : 2 ≤ d) :
    ContinuousOn (rho0 d) (bottom d) := by
  intro ene hene
  set s0 := (ene + 2 * (d : ℝ)) / 2
  have hs0 : 0 < s0 := by dsimp only [s0]; linarith [hene.1]
  have hs0' : s0 < 1 / 50 := by dsimp only [s0]; linarith [hene.2]
  obtain ⟨_, hlip⟩ := rho0_lipschitzOn_Ioo hd hs0 hs0'
  exact (hlip.continuousOn.continuousAt
    (isOpen_Ioo.mem_nhds ⟨by dsimp only [s0]; linarith [hene.1], hene.2⟩)).continuousWithinAt

private lemma dispersion_eq_neg_two_sum (mom : Fin d → ℝ) :
    dispersion mom = -2 * ∑ idx : Fin d, Real.cos (mom idx) := rfl

private lemma momentum_preimage_Ioo_pos (hd : 2 ≤ d) {sh0 : ℝ} (hs0 : 0 < sh0)
    (hs0' : sh0 < 1 / 50) :
    0 < (momentum d) (dispersion ⁻¹' Set.Ioo (-2 * (d : ℝ) + sh0) (-2 * (d : ℝ) + 1 / 50)) := by
  set setA := Set.Ioo (-2 * (d : ℝ) + sh0) (-2 * (d : ℝ) + 1 / 50)
  set midSh := (sh0 + 1 / 50) / 2
  have hmid0 : sh0 < midSh := by dsimp only [midSh]; linarith
  have hmid1 : midSh < 1 / 50 := by dsimp only [midSh]; linarith
  have hmem_iv : (1 - midSh / 2 : ℝ) ∈ Set.Icc (Real.cos Real.pi) (Real.cos 0) := by
    rw [Real.cos_pi, Real.cos_zero]
    constructor <;> linarith
  obtain ⟨theta, htheta_mem, hcos_theta⟩ :=
    intermediate_value_Icc' Real.pi_pos.le Real.continuous_cos.continuousOn hmem_iv
  have htheta_Ioo : theta ∈ Set.Ioo (-Real.pi) Real.pi := by
    refine ⟨by linarith [Real.pi_pos, htheta_mem.1], lt_of_le_of_ne htheta_mem.2 ?_⟩
    intro heq
    rw [heq, Real.cos_pi] at hcos_theta
    linarith
  let idx0 : Fin d := ⟨0, by omega⟩
  let mom0 : Fin d → ℝ := fun idx => if idx = idx0 then theta else 0
  have hmom0_box : ∀ idx : Fin d, mom0 idx ∈ Set.Ioo (-Real.pi) Real.pi := by
    intro idx
    by_cases heq : idx = idx0
    · simp only [mom0, if_pos heq]
      exact htheta_Ioo
    · simp only [mom0, if_neg heq]
      exact ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have hmom0_disp : dispersion mom0 ∈ setA := by
    rw [dispersion_eq_neg_two_sum]
    have hsum : ∑ idx : Fin d, Real.cos (mom0 idx) = (d : ℝ) - midSh / 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)]
      have hhead : Real.cos (mom0 idx0) = 1 - midSh / 2 := by
        simp only [mom0, if_pos rfl]
        exact hcos_theta
      have htail : ∑ idx ∈ Finset.univ.erase idx0, Real.cos (mom0 idx) = (d : ℝ) - 1 := by
        have hconst : ∀ idx ∈ Finset.univ.erase idx0, Real.cos (mom0 idx) = 1 := by
          intro idx hidx
          have hne : idx ≠ idx0 := Finset.ne_of_mem_erase hidx
          simp only [mom0, if_neg hne, Real.cos_zero]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ idx0), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      rw [hhead, htail]
      ring
    rw [hsum]
    exact ⟨by linarith, by linarith⟩
  set openSet : Set (Fin d → ℝ) :=
    (dispersion ⁻¹' setA) ∩ Set.univ.pi (fun _ : Fin d => Set.Ioo (-Real.pi) Real.pi)
  have hpi_open : IsOpen (Set.univ.pi (fun _ : Fin d => Set.Ioo (-Real.pi) Real.pi)) := by
    have heq : Set.univ.pi (fun _ : Fin d => Set.Ioo (-Real.pi) Real.pi) =
        ⋂ idx : Fin d, (fun mom : Fin d → ℝ => mom idx) ⁻¹' Set.Ioo (-Real.pi) Real.pi := by
      ext mom
      simp only [Set.mem_univ_pi, Set.mem_iInter, Set.mem_preimage]
    rw [heq]
    exact isOpen_iInter_of_finite fun idx => isOpen_Ioo.preimage (continuous_apply idx)
  have hopen : IsOpen openSet :=
    (isOpen_Ioo.preimage filterbounds_continuous_dispersion).inter hpi_open
  have hmom0_open : mom0 ∈ openSet := ⟨hmom0_disp, fun idx _ => hmom0_box idx⟩
  obtain ⟨rad, hrad, hball⟩ := Metric.isOpen_iff.mp hopen mom0 hmom0_open
  set box : Set (Fin d → ℝ) :=
    Set.univ.pi (fun idx : Fin d => Set.Ioo (mom0 idx - rad) (mom0 idx + rad))
  have hbox_sub : box ⊆ openSet := by
    intro mom hmom
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hrad]
    intro idx
    rw [Real.dist_eq, abs_sub_lt_iff]
    have hmem := hmom idx (Set.mem_univ idx)
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  have hcell_pos : ∀ idx : Fin d,
      0 < filterboundsCell (Set.Ioo (mom0 idx - rad) (mom0 idx + rad)) := by
    intro idx
    have hsub_Ico : Set.Ioo (mom0 idx - rad) (mom0 idx + rad) ⊆ Set.Ico (-Real.pi) Real.pi := by
      intro val hval
      let mom1 : Fin d → ℝ := Function.update mom0 idx val
      have hmom1_box : mom1 ∈ box := by
        intro idx' _
        by_cases heq : idx' = idx
        · subst heq
          simpa [mom1] using hval
        · simp only [mom1, Function.update_of_ne heq]
          exact ⟨by linarith, by linarith⟩
      have hmom1_pi := (hbox_sub hmom1_box).2 idx (Set.mem_univ idx)
      simp only [mom1, Function.update_self] at hmom1_pi
      exact ⟨hmom1_pi.1.le, hmom1_pi.2⟩
    rw [filterboundsCell, Measure.smul_apply, Measure.restrict_apply isOpen_Ioo.measurableSet,
      Set.inter_eq_left.mpr hsub_Ico, Real.volume_Ioo, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hbox_pos : 0 < (momentum d) box := by
    rw [filterbounds_momentum_eq, Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun idx _ => (hcell_pos idx).ne')
  exact lt_of_lt_of_le hbox_pos (measure_mono (hbox_sub.trans Set.inter_subset_left))

private lemma rho0_pos (hd : 2 ≤ d) {ene : ℝ} (hene : ene ∈ bottom d) :
    0 < rho0 d ene := by
  set sh0 := ene + 2 * (d : ℝ)
  have hs0 : 0 < sh0 := by linarith [hene.1]
  have hs0' : sh0 < 1 / 50 := by linarith [hene.2]
  have hene_eq : -2 * (d : ℝ) + sh0 = ene := by ring
  obtain ⟨_, _, _, _, _, _, hbound, _⟩ := shell_bounds_uniform hd hs0 hs0'
  have hint_ne_top : shellInt d ene ≠ ⊤ := by
    rw [← hene_eq]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (hbound sh0 ⟨le_rfl, hs0'.le⟩).2
  have hint_ne_zero : shellInt d ene ≠ 0 := by
    intro hzero
    have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
      have hcast : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have harea_zero : shellArea d ene = 0 := by
      have hle : ENNReal.ofReal (2 * (d : ℝ))⁻¹ * shellArea d ene ≤ 0 := by
        calc
          ENNReal.ofReal (2 * (d : ℝ))⁻¹ * shellArea d ene
              = ∫⁻ _ in energyShell d ene, ENNReal.ofReal (2 * (d : ℝ))⁻¹ ∂μHE[d - 1] := by
                rw [lintegral_const, Measure.restrict_apply_univ]
                rfl
          _ ≤ shellInt d ene := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem (measurableSet_energyShell ene)] with mom hmom
                rw [← hene_eq] at hmom
                have hspd_pos : 0 < √(speedSq mom.ofLp) :=
                  Real.sqrt_pos.mpr (by linarith [(shell_bounds hd hs0 hs0'.le hmom).2])
                exact ENNReal.ofReal_le_ofReal
                  (inv_anti₀ hspd_pos (speedSq_props.2.1 mom))
          _ = 0 := hzero
      have hmul_zero := le_antisymm hle zero_le
      exact (mul_eq_zero.mp hmul_zero).resolve_left
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr hd_pos)).ne'
    obtain ⟨_, _, hcmp⟩ := shell_compare_pair hd hs0
    have harea_all : ∀ sh' ∈ Set.Icc sh0 (1 / 50 : ℝ),
        shellArea d (-2 * (d : ℝ) + sh') = 0 := by
      intro sh' hsh'
      have hle := (hcmp sh0 ⟨le_rfl, hs0'.le⟩ sh' hsh').1
      rw [hene_eq, harea_zero, mul_zero] at hle
      exact le_antisymm hle zero_le
    set setA := Set.Ioo (-2 * (d : ℝ) + sh0) (-2 * (d : ℝ) + 1 / 50)
    have hdis := shell_disintegration hd (fun _ => (1 : ℝ≥0∞)) measurable_const setA
      isOpen_Ioo.measurableSet
    have hrhs_zero :
        ∫⁻ ene' in setA, ∫⁻ mom in energyShell d ene',
          (1 : ℝ≥0∞) * ENNReal.ofReal (√(speedSq mom.ofLp))⁻¹ ∂μHE[d - 1] = 0 := by
      have heq0 :
          ∫⁻ ene' in setA, ∫⁻ mom in energyShell d ene',
            (1 : ℝ≥0∞) * ENNReal.ofReal (√(speedSq mom.ofLp))⁻¹ ∂μHE[d - 1] =
          ∫⁻ _ in setA, (0 : ℝ≥0∞) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with ene' hene'
        set sh' := ene' + 2 * (d : ℝ)
        have hsh'_mem : sh' ∈ Set.Icc sh0 (1 / 50 : ℝ) :=
          ⟨by linarith [hene'.1], by linarith [hene'.2]⟩
        have harea' : (μHE[d - 1] : Measure (Vec d)) (energyShell d ene') = 0 := by
          have heq' : -2 * (d : ℝ) + sh' = ene' := by ring
          simpa only [shellArea, heq'] using harea_all sh' hsh'_mem
        have hrestr : (μHE[d - 1] : Measure (Vec d)).restrict (energyShell d ene') = 0 :=
          Measure.restrict_eq_zero.mpr harea'
        simp [hrestr]
      rw [heq0, lintegral_zero]
    rw [hrhs_zero, mul_zero] at hdis
    have hlhs_eq :
        ∫⁻ mom, setA.indicator (fun _ => (1 : ℝ≥0∞)) (dispersion mom) ∂momentum d =
          (momentum d) (dispersion ⁻¹' setA) := by
      have hind :
          ∀ mom : Fin d → ℝ,
            setA.indicator (fun _ => (1 : ℝ≥0∞)) (dispersion mom) =
              (dispersion (d := d) ⁻¹' setA).indicator (1 : (Fin d → ℝ) → ℝ≥0∞) mom := by
        intro mom
        by_cases hmem : dispersion mom ∈ setA <;> simp [Set.indicator, hmem]
      rw [lintegral_congr hind]
      exact lintegral_indicator_one
        (isOpen_Ioo.preimage filterbounds_continuous_dispersion).measurableSet
    rw [hlhs_eq] at hdis
    exact (momentum_preimage_Ioo_pos hd hs0 hs0').ne' hdis
  rw [rho0_eq_toReal hene]
  exact mul_pos (by positivity) (ENNReal.toReal_pos hint_ne_zero hint_ne_top)

private lemma map_dispersion_restrict_eq (hd : 2 ≤ d) :
    ((momentum d).map dispersion).restrict (bottom d) =
      (volume.restrict (bottom d)).withDensity (fun ene => ENNReal.ofReal (rho0 d ene)) := by
  ext setS hS
  set setA := setS ∩ bottom d
  have hA : MeasurableSet setA := hS.inter isOpen_Ioo.measurableSet
  rw [Measure.restrict_apply hS,
    Measure.map_apply filterbounds_continuous_dispersion.measurable hA,
    withDensity_apply _ hS, Measure.restrict_restrict hS]
  have hdis := shell_disintegration hd (fun _ => (1 : ℝ≥0∞)) measurable_const setA hA
  have hlhs :
      ∫⁻ mom, setA.indicator (fun _ => (1 : ℝ≥0∞)) (dispersion mom) ∂momentum d =
        (momentum d) (dispersion ⁻¹' setA) := by
    have hind :
        ∀ mom : Fin d → ℝ,
          setA.indicator (fun _ => (1 : ℝ≥0∞)) (dispersion mom) =
            (dispersion (d := d) ⁻¹' setA).indicator (1 : (Fin d → ℝ) → ℝ≥0∞) mom := by
      intro mom
      by_cases hmem : dispersion mom ∈ setA <;> simp [Set.indicator, hmem]
    rw [lintegral_congr hind]
    exact lintegral_indicator_one (hA.preimage filterbounds_continuous_dispersion.measurable)
  rw [hlhs] at hdis
  rw [hdis]
  simp only [one_mul]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem hA] with ene hene
  have hene_b : ene ∈ bottom d := hene.2
  set sh0 := ene + 2 * (d : ℝ)
  have hs0 : 0 < sh0 := by linarith [hene_b.1]
  have hs0' : sh0 < 1 / 50 := by linarith [hene_b.2]
  obtain ⟨_, _, _, _, _, _, hbound, _⟩ := shell_bounds_uniform hd hs0 hs0'
  have hint_fin : shellInt d ene ≠ ⊤ := by
    have heq : -2 * (d : ℝ) + sh0 = ene := by ring
    rw [← heq]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound sh0 ⟨le_rfl, hs0'.le⟩).2
  change ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ * shellInt d ene = ENNReal.ofReal (rho0 d ene)
  rw [rho0_eq_toReal hene_b, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_toReal hint_fin]

private lemma isEnergyDensity_bottom (hd : 2 ≤ d) :
    Walk.IsEnergyDensity d (bottom d) (rho0 d) := by
  have hcont := rho0_continuousOn hd
  refine ⟨hcont, fun fn hfn _ htsupp => ?_⟩
  have hmeas_ind : Measurable ((bottom d).indicator (rho0 d)) := by
    classical
    have hgen : @Measurable ℝ ℝ _ (borel ℝ) ((bottom d).indicator (rho0 d)) :=
      measurable_generateFrom fun setU (hU : IsOpen setU) => by
        have hpre : ((bottom d).indicator (rho0 d)) ⁻¹' setU =
            (bottom d ∩ rho0 d ⁻¹' setU) ∪
              if (0 : ℝ) ∈ setU then (bottom d)ᶜ else ∅ := by
          ext ene
          by_cases h0 : (0 : ℝ) ∈ setU <;> by_cases hmem : ene ∈ bottom d <;>
            simp [Set.indicator, h0, hmem]
        rw [hpre]
        refine MeasurableSet.union ?_ ?_
        · refine (isOpen_iff_mem_nhds.mpr fun ene hene => ?_).measurableSet
          have hcont_at : ContinuousAt (rho0 d) ene :=
            (hcont ene hene.1).continuousAt (isOpen_Ioo.mem_nhds hene.1)
          exact Filter.inter_mem (isOpen_Ioo.mem_nhds hene.1)
            (hcont_at.preimage_mem_nhds (hU.mem_nhds hene.2))
        · split_ifs
          · exact isOpen_Ioo.measurableSet.compl
          · exact MeasurableSet.empty
    simpa only [← BorelSpace.measurable_eq] using hgen
  set rhoCut : ℝ → ℝ≥0∞ := fun ene => ENNReal.ofReal (((bottom d).indicator (rho0 d)) ene)
  have hmeas_cut : Measurable rhoCut := ENNReal.measurable_ofReal.comp hmeas_ind
  have hlt_top : ∀ᵐ ene ∂(volume.restrict (bottom d)), rhoCut ene < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hwith_eq :
      (volume.restrict (bottom d)).withDensity (fun ene => ENNReal.ofReal (rho0 d ene)) =
        (volume.restrict (bottom d)).withDensity rhoCut := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with ene hene
    simp only [rhoCut, Set.indicator, if_pos hene]
  have hcompl : ∀ ene ∉ bottom d, fn ene = 0 := by
    intro ene hene
    by_contra hne
    exact hene (htsupp (subset_tsupport fn hne))
  calc
    ∫ mom, fn (dispersion mom) ∂momentum d
        = ∫ ene, fn ene ∂((momentum d).map dispersion) :=
          (integral_map filterbounds_continuous_dispersion.measurable.aemeasurable
            hfn.aestronglyMeasurable).symm
    _ = ∫ ene in bottom d, fn ene ∂((momentum d).map dispersion) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm
    _ = ∫ ene, fn ene ∂((volume.restrict (bottom d)).withDensity rhoCut) := by
          rw [map_dispersion_restrict_eq hd, hwith_eq]
    _ = ∫ ene in bottom d, (rhoCut ene).toReal • fn ene :=
          integral_withDensity_eq_integral_toReal_smul hmeas_cut hlt_top fn
    _ = ∫ ene in bottom d, fn ene * rho0 d ene := by
          refine setIntegral_congr_fun isOpen_Ioo.measurableSet fun ene hene => ?_
          simp only [rhoCut, Set.indicator, if_pos hene, smul_eq_mul]
          rw [ENNReal.toReal_ofReal (rho0_pos hd hene).le, mul_comm]

/-- For `d ≥ 2`, `ρ₀` is positive and locally Lipschitz next to the bottom of the spectrum, and it is the
density of the law of the free energy there. -/
theorem energy_density (hd : 2 ≤ d) :
    LocallyLipschitzOn (bottom d) (rho0 d) ∧ (∀ E ∈ bottom d, 0 < rho0 d E) ∧
      ((momentum d).map dispersion).restrict (bottom d) =
        (volume.restrict (bottom d)).withDensity (fun E => ENNReal.ofReal (rho0 d E)) ∧
      Walk.IsEnergyDensity d (bottom d) (rho0 d) :=
  ⟨rho0_locallyLipschitzOn hd, fun _ hene => rho0_pos hd hene,
    map_dispersion_restrict_eq hd, isEnergyDensity_bottom hd⟩

end AndersonDiffusion.Shells
