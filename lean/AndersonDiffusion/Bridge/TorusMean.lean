-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Bridge.TorusLattice
public import AndersonDiffusion.Proofs.Random

/-!
# From the torus to the lattice in the mean

The laws of the disorder on the torus and on the lattice are coupled, so that the potentials agree
near the origin. Then the mean distance of the weighted column sum from a constant is almost the
same on the torus and on the lattice, uniformly for `Im z ≥ a / 4^m`. Propositions 3.4(2) and 5.4
use this.
-/

@[expose] public section

namespace AndersonDiffusion.Bridge

open MeasureTheory Filter Topology
open OAI.Anderson (Torus TorusConfiguration sideLength periodicHamiltonian torusLaw)

variable {d : ℕ}

private noncomputable def torusMeanError
    (dimension : ℕ) (constant rate scale : ℝ) (index : ℕ) : ℝ :=
  constant * (sideLength index : ℝ) ^ dimension *
    ((4 : ℝ) ^ index / scale) ^ 4 *
    Real.exp (-(rate * scale * (4 : ℝ) ^ (19 * index)))

private theorem torusMeanError_tendsto
    (dimension : ℕ) (constant rate scale : ℝ)
    (hrate : 0 < rate) (hscale : 0 < scale) :
    Tendsto (torusMeanError dimension constant rate scale) atTop (𝓝 0) := by
  have hproduct : 0 < rate * scale := mul_pos hrate hscale
  have hgeometric :
      Tendsto (fun index : ℕ => (4 : ℝ) ^ index) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlimit :
      Tendsto
        (fun index : ℕ =>
          (|constant| / scale ^ 4 / (rate * scale) ^ (20 * dimension + 4)) *
            ((rate * scale * (4 : ℝ) ^ index) ^ (20 * dimension + 4) *
              Real.exp (-(rate * scale * (4 : ℝ) ^ index))))
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (20 * dimension + 4)).comp
        (hgeometric.const_mul_atTop hproduct)).const_mul
          (|constant| / scale ^ 4 / (rate * scale) ^ (20 * dimension + 4)))
  have hnormalize (index : ℕ) :
      torusMeanError dimension constant rate scale index =
        (constant / scale ^ 4) *
          (((4 : ℝ) ^ index) ^ (20 * dimension + 4) *
            Real.exp (-(rate * scale * (4 : ℝ) ^ (19 * index)))) := by
    have hlength :
        (sideLength index : ℝ) = ((4 : ℝ) ^ index) ^ 20 := by
      simp only [sideLength, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_mul]
      congr 1 <;> omega
    simp only [torusMeanError, hlength, div_pow, pow_add, pow_mul]
    ring
  refine squeeze_zero_norm (fun index => ?_) hlimit
  have hpower : (4 : ℝ) ^ index ≤ (4 : ℝ) ^ (19 * index) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hexponential :
      Real.exp (-(rate * scale * (4 : ℝ) ^ (19 * index))) ≤
        Real.exp (-(rate * scale * (4 : ℝ) ^ index)) := by
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_left hpower hproduct.le)
  have hmajorant_eq :
      (|constant| / scale ^ 4 / (rate * scale) ^ (20 * dimension + 4)) *
          ((rate * scale * (4 : ℝ) ^ index) ^ (20 * dimension + 4) *
            Real.exp (-(rate * scale * (4 : ℝ) ^ index))) =
        (|constant| / scale ^ 4) *
          (((4 : ℝ) ^ index) ^ (20 * dimension + 4) *
            Real.exp (-(rate * scale * (4 : ℝ) ^ index))) := by
    field_simp [hrate.ne', hscale.ne', mul_pow] <;> ring
  calc
    ‖torusMeanError dimension constant rate scale index‖ =
        (|constant| / scale ^ 4) *
          (((4 : ℝ) ^ index) ^ (20 * dimension + 4) *
            Real.exp (-(rate * scale * (4 : ℝ) ^ (19 * index)))) := by
      rw [hnormalize index, norm_mul, norm_mul, Real.norm_eq_abs,
        abs_div, abs_of_pos (pow_pos hscale 4),
        Real.norm_of_nonneg
          (by positivity : 0 ≤ ((4 : ℝ) ^ index) ^ (20 * dimension + 4)),
        Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ (|constant| / scale ^ 4) *
          (((4 : ℝ) ^ index) ^ (20 * dimension + 4) *
            Real.exp (-(rate * scale * (4 : ℝ) ^ index))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexponential (by positivity))
        (by positivity)
    _ = (|constant| / scale ^ 4 / (rate * scale) ^ (20 * dimension + 4)) *
          ((rate * scale * (4 : ℝ) ^ index) ^ (20 * dimension + 4) *
            Real.exp (-(rate * scale * (4 : ℝ) ^ index))) :=
      hmajorant_eq.symm

private theorem torusMeanError_bound
    (dimension : ℕ) (constant rate scale : ℝ)
    (hconstant : 0 ≤ constant) (hrate : 0 ≤ rate) (hscale : 0 < scale)
    (index : ℕ) (spectral : ℂ)
    (hheight : scale / (4 : ℝ) ^ index ≤ spectral.im) :
    constant * (sideLength index : ℝ) ^ dimension * spectral.im⁻¹ ^ 4 *
        Real.exp (-(rate * spectral.im * sideLength index)) ≤
      torusMeanError dimension constant rate scale index := by
  have hbase : 0 < (4 : ℝ) ^ index := pow_pos (by norm_num) _
  have hheight_pos : 0 < spectral.im :=
    lt_of_lt_of_le (div_pos hscale hbase) hheight
  have hinverse : spectral.im⁻¹ ≤ (4 : ℝ) ^ index / scale := by
    simpa only [one_div, inv_div] using
      (one_div_le_one_div_of_le (div_pos hscale hbase) hheight)
  have hscaled : scale ≤ spectral.im * (4 : ℝ) ^ index :=
    (div_le_iff₀ hbase).mp hheight
  have hlength :
      (sideLength index : ℝ) =
        (4 : ℝ) ^ index * (4 : ℝ) ^ (19 * index) := by
    simp only [sideLength, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add]
    congr 1 <;> omega
  have hscale_length :
      scale * (4 : ℝ) ^ (19 * index) ≤
        spectral.im * (sideLength index : ℝ) := by
    rw [hlength, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hscaled (by positivity)
  have hexponential :
      Real.exp (-(rate * spectral.im * sideLength index)) ≤
        Real.exp (-(rate * scale * (4 : ℝ) ^ (19 * index))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left hscale_length hrate)
  have hfourth :
      spectral.im⁻¹ ^ 4 ≤ ((4 : ℝ) ^ index / scale) ^ 4 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hheight_pos.le) hinverse 4
  have hpolynomial :
      constant * (sideLength index : ℝ) ^ dimension * spectral.im⁻¹ ^ 4 ≤
        constant * (sideLength index : ℝ) ^ dimension *
          ((4 : ℝ) ^ index / scale) ^ 4 :=
    mul_le_mul_of_nonneg_left hfourth (by positivity)
  unfold torusMeanError
  exact mul_le_mul hpolynomial hexponential
    (Real.exp_pos _).le (by positivity)

private theorem torusMean_measurable_torusSum
    (index : ℕ) (coupling : ℝ) (spectral : ℂ) (weight : Site d → ℂ) :
    Measurable (torusSum (m := index) coupling spectral weight) := by
  classical
  have hshifted :
      Measurable (fun configuration : TorusConfiguration d index =>
        periodicHamiltonian coupling configuration - spectral • 1) := by
    refine measurable_pi_lambda fun rowIndex => ?_
    refine measurable_pi_lambda fun columnIndex => ?_
    exact
      (((measurable_pi_apply columnIndex).comp
        ((measurable_pi_apply rowIndex).comp
          (OAI.Anderson.continuous_periodicHamiltonian d index coupling).measurable)).sub
        measurable_const)
  have hinverse :
      Measurable (fun configuration : TorusConfiguration d index =>
        (periodicHamiltonian coupling configuration - spectral • 1)⁻¹) :=
    AndersonAC.SolS9.measurable_matrix_inverse.comp hshifted
  have hcolumn (site : Torus d index) :
      Measurable (fun configuration : TorusConfiguration d index =>
        torusColumn coupling spectral configuration site) := by
    exact (measurable_pi_apply (0 : Torus d index)).comp
      ((measurable_pi_apply site).comp hinverse)
  have hsum :
      Measurable (fun configuration : TorusConfiguration d index =>
        ∑ site : Torus d index,
          weight (AndersonAC.SolS9Inf.rootRepresentative site) *
            ((‖torusColumn coupling spectral configuration site‖ ^ 2 : ℝ) : ℂ)) := by
    apply Finset.measurable_sum
    intro site hsite
    exact measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp ((hcolumn site).norm.pow_const 2))
  exact hsum.const_mul (spectral.im : ℂ)

private theorem torusMean_integrable_latticeSum
    (coupling : ℝ) (spectral : ℂ) (hspectral : 0 < spectral.im)
    (weight : Site d → ℂ) (hweight : ∀ site, ‖weight site‖ ≤ 1) :
    Integrable (latticeSum coupling spectral weight) (disorder d) := by
  have hseries :
      Measurable (fun configuration : Disorder d =>
        ∑' site : Site d,
          weight site *
            ((‖green (hamiltonian coupling configuration) spectral site 0‖ ^ 2 : ℝ) :
              ℂ)) := by
    refine Measurable.tsum fun site => measurable_const.mul ?_
    exact Complex.continuous_ofReal.measurable.comp
      (((random_resolventOp d coupling hspectral.ne').1.1 site 0).norm.pow_const 2)
  have hmeasurable :
      Measurable (latticeSum coupling spectral weight) :=
    hseries.const_mul (spectral.im : ℂ)
  refine Integrable.of_bound hmeasurable.aestronglyMeasurable
    (spectral.im * spectral.im⁻¹ ^ 2) (.of_forall fun configuration => ?_)
  let state : State d :=
    resolventOp (hamiltonian coupling configuration) spectral (delta 0)
  have hstate : ‖state‖ ≤ spectral.im⁻¹ := by
    refine ((resolventOp (hamiltonian coupling configuration) spectral).le_opNorm
      (delta (0 : Site d))).trans ?_
    rw [norm_delta, mul_one]
    simpa only [abs_of_pos hspectral] using
      (norm_resolventOp_le (hamiltonian_isSelfAdjoint coupling configuration)
        hspectral.ne')
  have hsum := (summable_sq state).hasSum
  rw [← norm_sq_eq_tsum] at hsum
  have hseries_bound :
      ‖∑' site : Site d,
          weight site *
            ((‖green (hamiltonian coupling configuration) spectral site 0‖ ^ 2 : ℝ) :
              ℂ)‖ ≤ spectral.im⁻¹ ^ 2 := by
    refine le_trans (tsum_of_norm_bounded hsum fun site => ?_)
      (pow_le_pow_left₀ (norm_nonneg _) hstate 2)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_left (sq_nonneg _) (hweight site)
  rw [latticeSum, norm_mul, Complex.norm_real, Real.norm_of_nonneg hspectral.le]
  exact mul_le_mul_of_nonneg_left hseries_bound hspectral.le

private theorem torusMean_integrable_torusSum
    (index : ℕ) (coupling : ℝ) (spectral : ℂ)
    (hspectral : 0 < spectral.im)
    (weight : Site d → ℂ) (hweight : ∀ site, ‖weight site‖ ≤ 1) :
    Integrable (torusSum (m := index) coupling spectral weight)
      (torusLaw d index) := by
  classical
  refine Integrable.of_bound
    (torusMean_measurable_torusSum index coupling spectral weight).aestronglyMeasurable
    (spectral.im *
      ((Fintype.card (Torus d index) : ℝ) * spectral.im⁻¹ ^ 2))
    (.of_forall fun configuration => ?_)
  have hentry (site : Torus d index) :
      ‖torusColumn coupling spectral configuration site‖ ≤ spectral.im⁻¹ := by
    simpa only [AndersonAC.S9.matrixResolvent, Complex.re_add_im, torusColumn] using
      (AndersonAC.SolS9Inf.finite_column_entry_bound
        coupling spectral.re spectral.im hspectral configuration site)
  rw [torusSum, norm_mul, Complex.norm_real, Real.norm_of_nonneg hspectral.le]
  apply mul_le_mul_of_nonneg_left _ hspectral.le
  calc
    ‖∑ site : Torus d index,
        weight (AndersonAC.SolS9Inf.rootRepresentative site) *
          ((‖torusColumn coupling spectral configuration site‖ ^ 2 : ℝ) : ℂ)‖ ≤
        ∑ site : Torus d index,
          ‖weight (AndersonAC.SolS9Inf.rootRepresentative site) *
            ((‖torusColumn coupling spectral configuration site‖ ^ 2 : ℝ) : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ site : Torus d index, spectral.im⁻¹ ^ 2 := by
      apply Finset.sum_le_sum
      intro site hsite
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      calc
        ‖weight (AndersonAC.SolS9Inf.rootRepresentative site)‖ *
            ‖torusColumn coupling spectral configuration site‖ ^ 2 ≤
            ‖torusColumn coupling spectral configuration site‖ ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) (hweight _)
        _ ≤ spectral.im⁻¹ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hentry site) 2
    _ = (Fintype.card (Torus d index) : ℝ) * spectral.im⁻¹ ^ 2 := by
      simp

private theorem torusMean_integral_bound
    (index : ℕ) (coupling : ℝ) (spectral : ℂ)
    (hspectral : 0 < spectral.im)
    (weight : Site d → ℂ) (hweight : ∀ site, ‖weight site‖ ≤ 1)
    (bound : ℝ)
    (hbound :
      ∀ (finiteConfiguration : TorusConfiguration d index)
        (infiniteConfiguration : Disorder d),
        (∀ site : Site d,
          (∀ coordinate,
            |site coordinate| ≤ ((sideLength index / 4 : ℕ) : ℤ)) →
          (finiteConfiguration
            (fun coordinate => (site coordinate : ZMod (sideLength index))) : ℝ) =
              (infiniteConfiguration site : ℝ)) →
        ‖latticeSum coupling spectral weight infiniteConfiguration -
          torusSum coupling spectral weight finiteConfiguration‖ ≤ bound)
    (center : ℂ) :
    |(∫ configuration,
        ‖latticeSum coupling spectral weight configuration - center‖ ∂disorder d) -
      ∫ configuration,
        ‖torusSum coupling spectral weight configuration - center‖
          ∂torusLaw d index| ≤ bound := by
  obtain ⟨jointMeasure, hjointMeasure, hfinite, hinfinite, hmatching⟩ :=
    AndersonAC.SolS9Inf.rootCouplingLaw_proof d index
  letI : IsProbabilityMeasure jointMeasure := hjointMeasure
  have hinfinite_bridge :
      jointMeasure.map Prod.snd = disorder d :=
    hinfinite.trans (disorder_eq d).symm
  have hpointwise :
      ∀ᵐ configurations ∂jointMeasure,
        |‖latticeSum coupling spectral weight configurations.2 - center‖ -
          ‖torusSum coupling spectral weight configurations.1 - center‖| ≤ bound := by
    filter_upwards [hmatching] with configurations hconfigurations
    calc
      |‖latticeSum coupling spectral weight configurations.2 - center‖ -
          ‖torusSum coupling spectral weight configurations.1 - center‖| ≤
          ‖(latticeSum coupling spectral weight configurations.2 - center) -
            (torusSum coupling spectral weight configurations.1 - center)‖ :=
        abs_norm_sub_norm_le _ _
      _ = ‖latticeSum coupling spectral weight configurations.2 -
          torusSum coupling spectral weight configurations.1‖ := by
        congr 1
        abel
      _ ≤ bound := hbound configurations.1 configurations.2 (by
        intro site hsite
        simpa only [OAI.Anderson.potential] using hconfigurations site hsite)
  have hlattice_integrable :
      Integrable (fun configuration : Disorder d =>
        ‖latticeSum coupling spectral weight configuration - center‖) (disorder d) :=
    ((torusMean_integrable_latticeSum coupling spectral hspectral weight hweight).sub
      (integrable_const center)).norm
  have htorus_integrable :
      Integrable (fun configuration : TorusConfiguration d index =>
        ‖torusSum coupling spectral weight configuration - center‖)
        (torusLaw d index) :=
    ((torusMean_integrable_torusSum index coupling spectral hspectral weight hweight).sub
      (integrable_const center)).norm
  have hlattice_map :
      Integrable (fun configuration : Disorder d =>
        ‖latticeSum coupling spectral weight configuration - center‖)
        (jointMeasure.map Prod.snd) := by
    rw [hinfinite_bridge]
    exact hlattice_integrable
  have htorus_map :
      Integrable (fun configuration : TorusConfiguration d index =>
        ‖torusSum coupling spectral weight configuration - center‖)
        (jointMeasure.map Prod.fst) := by
    rw [hfinite]
    exact htorus_integrable
  have hlattice_joint :
      Integrable
        (fun configurations : TorusConfiguration d index × Disorder d =>
          ‖latticeSum coupling spectral weight configurations.2 - center‖)
        jointMeasure :=
    (integrable_map_measure hlattice_map.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hlattice_map
  have htorus_joint :
      Integrable
        (fun configurations : TorusConfiguration d index × Disorder d =>
          ‖torusSum coupling spectral weight configurations.1 - center‖)
        jointMeasure :=
    (integrable_map_measure htorus_map.aestronglyMeasurable
      measurable_fst.aemeasurable).mp htorus_map
  have hlattice_integral :
      (∫ configuration,
        ‖latticeSum coupling spectral weight configuration - center‖ ∂disorder d) =
      ∫ configurations : TorusConfiguration d index × Disorder d,
        ‖latticeSum coupling spectral weight configurations.2 - center‖
          ∂jointMeasure := by
    rw [← hinfinite_bridge]
    exact integral_map measurable_snd.aemeasurable hlattice_map.aestronglyMeasurable
  have htorus_integral :
      (∫ configuration,
        ‖torusSum coupling spectral weight configuration - center‖
          ∂torusLaw d index) =
      ∫ configurations : TorusConfiguration d index × Disorder d,
        ‖torusSum coupling spectral weight configurations.1 - center‖
          ∂jointMeasure := by
    rw [← hfinite]
    exact integral_map measurable_fst.aemeasurable htorus_map.aestronglyMeasurable
  rw [hlattice_integral, htorus_integral,
    ← integral_sub hlattice_joint htorus_joint]
  calc
    |∫ configurations : TorusConfiguration d index × Disorder d,
        (‖latticeSum coupling spectral weight configurations.2 - center‖ -
          ‖torusSum coupling spectral weight configurations.1 - center‖)
          ∂jointMeasure| ≤
        ∫ configurations : TorusConfiguration d index × Disorder d,
          |‖latticeSum coupling spectral weight configurations.2 - center‖ -
            ‖torusSum coupling spectral weight configurations.1 - center‖|
            ∂jointMeasure :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _configurations, bound ∂jointMeasure :=
      integral_mono_ae (hlattice_joint.sub htorus_joint).abs
        (integrable_const bound) hpointwise
    _ = bound := by simp

/-- For `d ≥ 1`, `a > 0`, `m ≥ 1`, `g ∈ [0,1]`, `a/4^m ≤ Im z ≤ 1` and weights of absolute value at most one:
the mean distances of the two weighted column sums from any constant `b` differ by at most `err m`, and `err m
→ 0`. -/
theorem torus_lattice_mean (hd : 1 ≤ d) (a : ℝ) (ha : 0 < a) : ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
    ∀ (m : ℕ), 1 ≤ m → ∀ g ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, a / 4 ^ m ≤ z.im → z.im ≤ 1 →
      ∀ w : Site d → ℂ, (∀ x, ‖w x‖ ≤ 1) → ∀ b : ℂ,
        |(∫ ω, ‖latticeSum g z w ω - b‖ ∂disorder d) - ∫ ωm, ‖torusSum g z w ωm - b‖ ∂torusLaw d m| ≤ err m := by
  obtain ⟨constant, rate, hconstant, hrate, hcomparison⟩ := torus_lattice hd
  refine ⟨torusMeanError d constant rate a,
    torusMeanError_tendsto d constant rate a hrate ha, ?_⟩
  intro index hindex coupling hcoupling spectral hheight hupper weight hweight center
  have hspectral : 0 < spectral.im :=
    lt_of_lt_of_le (div_pos ha (pow_pos (by norm_num : (0 : ℝ) < 4) index)) hheight
  refine torusMean_integral_bound index coupling spectral hspectral weight hweight
    (torusMeanError d constant rate a index) ?_ center
  intro finiteConfiguration infiniteConfiguration hmatching
  exact
    (hcomparison index hindex coupling hcoupling spectral hspectral hupper
      finiteConfiguration infiniteConfiguration hmatching weight hweight).trans
      (torusMeanError_bound d constant rate a hconstant.le hrate.le ha
        index spectral hheight)

end AndersonDiffusion.Bridge
