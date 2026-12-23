-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements
public import AndersonDiffusion.Shells.Coarea

/-!
# The momentum measure is an integral over the free energy shells

The coarea formula writes an integral over the momentum cell as an integral over the energies and
the shells `S_E`, with the surface measure divided by `|∇a|`. This is the formula behind the free
density of states `ρ₀` of Section 1.1.
-/

@[expose] public section

namespace AndersonDiffusion.Shells

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

private lemma dispersion_eq_sum {dim : ℕ} (mom : Fin dim → ℝ) :
    dispersion mom = ∑ idx : Fin dim, (-2 : ℝ) * Real.cos (mom idx) := by
  unfold dispersion
  rw [Finset.mul_sum]

private lemma speedSq_eq_sum {dim : ℕ} (mom : Fin dim → ℝ) :
    speedSq mom = ∑ idx : Fin dim, (2 * Real.sin (mom idx)) ^ 2 := rfl

private lemma energyShell_eq (dim : ℕ) (energy : ℝ) :
    energyShell dim energy =
      {vec : Vec dim | ∀ idx, vec.ofLp idx ∈ Set.Ico (-Real.pi) Real.pi} ∩
        (fun vec : Vec dim => dispersion vec.ofLp) ⁻¹' {energy} := by
  ext vec
  unfold energyShell
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]

private noncomputable def coordCLM {dim : ℕ} (idx : Fin dim) : Vec dim →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun vec => vec.ofLp idx
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    fun vec => by
      have hsq : ‖vec.ofLp idx‖ ^ 2 ≤ ∑ coord : Fin dim, ‖vec.ofLp coord‖ ^ 2 :=
        Finset.single_le_sum (f := fun coord : Fin dim => ‖vec.ofLp coord‖ ^ 2)
          (fun coord _ => sq_nonneg ‖vec.ofLp coord‖) (Finset.mem_univ idx)
      rw [one_mul, EuclideanSpace.norm_eq]
      calc ‖vec.ofLp idx‖ = √(‖vec.ofLp idx‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ √(∑ coord : Fin dim, ‖vec.ofLp coord‖ ^ 2) := Real.sqrt_le_sqrt hsq

private lemma contDiff_dispersion_vec (dim : ℕ) :
    ContDiff ℝ 1 (fun vec : Vec dim => dispersion vec.ofLp) := by
  have heq : (fun vec : Vec dim => dispersion vec.ofLp) =
      fun vec : Vec dim => ∑ idx : Fin dim, (-2 : ℝ) * Real.cos (coordCLM idx vec) := by
    ext vec
    exact dispersion_eq_sum vec.ofLp
  rw [heq]
  refine ContDiff.sum fun idx _ => ?_
  exact contDiff_const.mul (Real.contDiff_cos.comp (coordCLM idx).contDiff)

private lemma continuous_speedSq_vec (dim : ℕ) :
    Continuous (fun vec : Vec dim => speedSq vec.ofLp) := by
  have heq : (fun vec : Vec dim => speedSq vec.ofLp) =
      fun vec : Vec dim => ∑ idx : Fin dim, (2 * Real.sin (coordCLM idx vec)) ^ 2 := by
    ext vec
    exact speedSq_eq_sum vec.ofLp
  rw [heq]
  refine continuous_finset_sum _ fun idx _ => ?_
  exact (continuous_const.mul (Real.continuous_sin.comp (coordCLM idx).continuous)).pow 2

open scoped InnerProductSpace in
private lemma norm_fderiv_dispersion_vec (dim : ℕ) (vec : Vec dim) :
    ‖fderiv ℝ (fun pt : Vec dim => dispersion pt.ofLp) vec‖ = √(speedSq vec.ofLp) := by
  let gradMap : Vec dim →L[ℝ] ℝ :=
    ∑ idx : Fin dim, (2 * Real.sin (vec.ofLp idx)) • coordCLM idx
  have hterm : ∀ idx : Fin dim,
      HasFDerivAt (fun pt : Vec dim => (-2 : ℝ) * Real.cos (pt.ofLp idx))
        ((2 * Real.sin (vec.ofLp idx)) • coordCLM idx) vec := fun idx => by
    have hderivRaw := (Real.hasDerivAt_cos (vec.ofLp idx)).const_mul (-2 : ℝ)
    have hderivVal : (-2 : ℝ) * -Real.sin (vec.ofLp idx) = 2 * Real.sin (vec.ofLp idx) := by ring
    have hderiv : HasDerivAt (fun val : ℝ => (-2 : ℝ) * Real.cos val)
        (2 * Real.sin (vec.ofLp idx)) (coordCLM idx vec) := by
      rwa [hderivVal] at hderivRaw
    have hcomp := hderiv.comp_hasFDerivAt vec (coordCLM idx).hasFDerivAt
    exact hcomp
  have hfderiv : HasFDerivAt (fun pt : Vec dim => dispersion pt.ofLp) gradMap vec := by
    have hsum : HasFDerivAt (fun pt : Vec dim => ∑ idx : Fin dim, (-2 : ℝ) * Real.cos (pt.ofLp idx))
        gradMap vec := HasFDerivAt.fun_sum fun idx _ => hterm idx
    have heq : (fun pt : Vec dim => dispersion pt.ofLp) =
        fun pt : Vec dim => ∑ idx : Fin dim, (-2 : ℝ) * Real.cos (pt.ofLp idx) := by
      ext pt
      exact dispersion_eq_sum pt.ofLp
    rw [heq]
    exact hsum
  rw [hfderiv.fderiv]
  let gradVec : Vec dim := WithLp.toLp 2 fun idx => 2 * Real.sin (vec.ofLp idx)
  have hrealInner : ∀ lhs rhs : ℝ, ⟪lhs, rhs⟫_ℝ = lhs * rhs := fun lhs rhs => by
    have hunit : ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_one, one_pow]
    have hstep : ⟪lhs, rhs⟫_ℝ = ⟪lhs • (1 : ℝ), rhs • (1 : ℝ)⟫_ℝ := by simp
    rw [hstep, inner_smul_left, inner_smul_right, hunit]
    simp
  have hinner : ∀ dir : Vec dim, gradMap dir = ⟪gradVec, dir⟫_ℝ := fun dir => by
    simp only [gradMap, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, PiLp.inner_apply, hrealInner]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hcoord : coordCLM idx dir = dir.ofLp idx := rfl
    have hgradIdx : gradVec.ofLp idx = 2 * Real.sin (vec.ofLp idx) := rfl
    rw [hcoord, hgradIdx]
  have hgradNorm : ‖gradVec‖ = √(speedSq vec.ofLp) := by
    rw [EuclideanSpace.norm_eq, speedSq_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hgradIdx : gradVec.ofLp idx = 2 * Real.sin (vec.ofLp idx) := rfl
    rw [hgradIdx, Real.norm_eq_abs, sq_abs]
  rw [← hgradNorm]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound gradMap (norm_nonneg gradVec) fun dir => ?_
    rw [hinner dir]
    exact norm_inner_le_norm gradVec dir
  · by_cases hzero : gradVec = 0
    · simp [hzero]
    · have hle : ‖gradMap gradVec‖ ≤ ‖gradMap‖ * ‖gradVec‖ := gradMap.le_opNorm gradVec
      have hval : ‖gradMap gradVec‖ = ‖gradVec‖ * ‖gradVec‖ := by
        rw [hinner gradVec, real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _), sq]
      rw [hval] at hle
      exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hzero)

private lemma volume_sin_eq_zero : (volume : Measure ℝ) {val : ℝ | Real.sin val = 0} = 0 := by
  have hsub : {val : ℝ | Real.sin val = 0} = Set.range (fun idx : ℤ => (idx : ℝ) * Real.pi) := by
    ext val
    simp only [Set.mem_setOf_eq, Set.mem_range, Real.sin_eq_zero_iff]
  rw [hsub]
  exact (Set.countable_range _).measure_zero volume

private lemma volume_speedSq_eq_zero_pi (dimSub : ℕ) :
    (volume : Measure (Fin (1 + dimSub) → ℝ)) {mom | speedSq mom = 0} = 0 := by
  let zeroCoord : Fin (1 + dimSub) := ⟨0, by omega⟩
  refine measure_mono_null (t := Set.univ.pi fun idx : Fin (1 + dimSub) =>
      if idx = zeroCoord then {val : ℝ | Real.sin val = 0} else Set.univ) ?_ ?_
  · intro mom hmom idx _
    dsimp only
    split_ifs with hidx
    · rw [hidx]
      change speedSq mom = 0 at hmom
      rw [speedSq_eq_sum] at hmom
      have hnonneg : ∀ coord ∈ (Finset.univ : Finset (Fin (1 + dimSub))),
          (0 : ℝ) ≤ (2 * Real.sin (mom coord)) ^ 2 := fun coord _ => sq_nonneg _
      have hterm : (2 * Real.sin (mom zeroCoord)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hmom zeroCoord (Finset.mem_univ zeroCoord)
      have hmul : 2 * Real.sin (mom zeroCoord) = 0 := sq_eq_zero_iff.mp hterm
      exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
    · exact Set.mem_univ _
  · have hvol : (volume : Measure (Fin (1 + dimSub) → ℝ)) = Measure.pi fun _ => volume := rfl
    rw [hvol, Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ zeroCoord) ?_
    simp [volume_sin_eq_zero]

private lemma momentum_eq_smul_restrict (dim : ℕ) :
    momentum dim =
      ENNReal.ofReal ((2 * Real.pi) ^ dim)⁻¹ •
        (volume : Measure (Fin dim → ℝ)).restrict
          (Set.univ.pi fun _ : Fin dim => Set.Ico (-Real.pi) Real.pi) := by
  rw [filterbounds_momentum_eq]
  apply Measure.pi_eq
  intro sets hsets
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hsets)]
  have hinter : Set.univ.pi sets ∩ Set.univ.pi (fun _ : Fin dim => Set.Ico (-Real.pi) Real.pi) =
      Set.univ.pi fun idx => sets idx ∩ Set.Ico (-Real.pi) Real.pi := by
    ext mom
    exact ⟨fun ⟨hleft, hright⟩ idx hidx => ⟨hleft idx hidx, hright idx hidx⟩,
      fun hboth => ⟨fun idx hidx => (hboth idx hidx).1, fun idx hidx => (hboth idx hidx).2⟩⟩
  have hvol : (volume : Measure (Fin dim → ℝ)) = Measure.pi fun _ => volume := rfl
  rw [hinter, hvol, Measure.pi_pi]
  have hrhs : ∏ idx : Fin dim, filterboundsCell (sets idx) =
      (∏ _idx : Fin dim, ENNReal.ofReal (2 * Real.pi)⁻¹) *
        ∏ idx : Fin dim, volume (sets idx ∩ Set.Ico (-Real.pi) Real.pi) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun idx _ => ?_
    rw [filterboundsCell, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hsets idx)]
  rw [hrhs, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le)), inv_pow]

private lemma volume_preserving_toLp_fin (dim : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin dim → ℝ) → Vec dim) volume volume :=
  PiLp.volume_preserving_toLp (Fin dim)

/-- The coarea formula on the momentum cell, for the free dispersion relation and `d ≥ 2`. -/
theorem shell_disintegration (hd : 2 ≤ d) (W : Vec d → ℝ≥0∞) (hW : Measurable W) (A : Set ℝ)
    (hA : MeasurableSet A) :
    ∫⁻ q, A.indicator (fun _ => W (WithLp.toLp 2 q)) (dispersion q) ∂momentum d =
      ENNReal.ofReal ((2 * Real.pi) ^ d)⁻¹ * ∫⁻ E in A, ∫⁻ q in energyShell d E,
        W q * ENNReal.ofReal (√(speedSq q.ofLp))⁻¹ ∂μHE[d - 1] := by
  obtain ⟨dimSub, rfl⟩ : ∃ dimSub : ℕ, d = 1 + dimSub := ⟨d - 1, by omega⟩
  have hdimSub : 0 < dimSub := by omega
  rw [Nat.add_sub_cancel_left]
  let dispVec : Vec (1 + dimSub) → ℝ := fun vec => dispersion vec.ofLp
  let cellVec : Set (Vec (1 + dimSub)) :=
    {vec | ∀ idx, vec.ofLp idx ∈ Set.Ico (-Real.pi) Real.pi}
  let baseFn : Vec (1 + dimSub) → ℝ≥0∞ :=
    fun vec => W vec * ENNReal.ofReal (√(speedSq vec.ofLp))⁻¹
  let integrand : Vec (1 + dimSub) → ℝ≥0∞ := (cellVec ∩ dispVec ⁻¹' A).indicator baseFn
  have hdispSmooth : ContDiff ℝ 1 dispVec := contDiff_dispersion_vec (1 + dimSub)
  have hcellMeas : MeasurableSet cellVec := by
    have heq : cellVec = ⋂ idx : Fin (1 + dimSub),
        (fun vec : Vec (1 + dimSub) => coordCLM idx vec) ⁻¹' Set.Ico (-Real.pi) Real.pi := by
      ext vec
      simp only [cellVec, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
      rfl
    rw [heq]
    exact MeasurableSet.iInter fun idx =>
      measurableSet_Ico.preimage (coordCLM idx).continuous.measurable
  have hsetMeas : MeasurableSet (cellVec ∩ dispVec ⁻¹' A) :=
    hcellMeas.inter (hA.preimage hdispSmooth.continuous.measurable)
  have hbaseMeas : Measurable baseFn :=
    hW.mul (ENNReal.continuous_ofReal.measurable.comp
      (measurable_inv.comp
        (Real.continuous_sqrt.measurable.comp (continuous_speedSq_vec (1 + dimSub)).measurable)))
  have hintMeas : Measurable integrand := hbaseMeas.indicator hsetMeas
  have hcoarea := coarea_real hdimSub dispVec hdispSmooth integrand hintMeas
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin (1 + dimSub) → ℝ) → Vec (1 + dimSub))
      volume volume := volume_preserving_toLp_fin (1 + dimSub)
  have hpiMeas : MeasurableSet (Set.univ.pi fun _ : Fin (1 + dimSub) => Set.Ico (-Real.pi) Real.pi) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hlhs : ∫⁻ mom, A.indicator (fun _ => W (WithLp.toLp 2 mom)) (dispersion mom)
        ∂momentum (1 + dimSub) =
      ENNReal.ofReal ((2 * Real.pi) ^ (1 + dimSub))⁻¹ *
        ∫⁻ vec : Vec (1 + dimSub), (cellVec ∩ dispVec ⁻¹' A).indicator W vec := by
    rw [momentum_eq_smul_restrict, lintegral_smul_measure]
    congr 1
    rw [← lintegral_indicator hpiMeas]
    have hindEq : ∀ mom : Fin (1 + dimSub) → ℝ,
        (Set.univ.pi fun _ : Fin (1 + dimSub) => Set.Ico (-Real.pi) Real.pi).indicator
            (fun pt => A.indicator (fun _ => W (WithLp.toLp 2 pt)) (dispersion pt)) mom =
          (cellVec ∩ dispVec ⁻¹' A).indicator W (WithLp.toLp 2 mom) := fun mom => by
      by_cases hmemCell : mom ∈ Set.univ.pi fun _ : Fin (1 + dimSub) => Set.Ico (-Real.pi) Real.pi
      · by_cases hmemA : dispersion mom ∈ A
        · have hmemBoth : WithLp.toLp 2 mom ∈ cellVec ∩ dispVec ⁻¹' A :=
            ⟨fun idx => hmemCell idx (Set.mem_univ idx), hmemA⟩
          rw [Set.indicator_of_mem hmemCell, Set.indicator_of_mem hmemA,
            Set.indicator_of_mem hmemBoth]
        · have hnotBoth : WithLp.toLp 2 mom ∉ cellVec ∩ dispVec ⁻¹' A :=
            fun hmemBoth => hmemA hmemBoth.2
          rw [Set.indicator_of_mem hmemCell]
          dsimp only [Set.indicator]
          rw [if_neg hmemA, if_neg hnotBoth]
      · have hnotBoth : WithLp.toLp 2 mom ∉ cellVec ∩ dispVec ⁻¹' A :=
          fun hmemBoth => hmemCell fun idx _ => hmemBoth.1 idx
        dsimp only [Set.indicator]
        rw [if_neg hmemCell, if_neg hnotBoth]
    simp_rw [hindEq]
    calc ∫⁻ mom, (cellVec ∩ dispVec ⁻¹' A).indicator W (WithLp.toLp 2 mom)
        = ∫⁻ vec, (cellVec ∩ dispVec ⁻¹' A).indicator W vec
            ∂Measure.map (WithLp.toLp 2) volume :=
          (lintegral_map (hW.indicator hsetMeas) hmp.measurable).symm
      _ = ∫⁻ vec, (cellVec ∩ dispVec ⁻¹' A).indicator W vec := by rw [hmp.map_eq]
  have hzeroVec : (volume : Measure (Vec (1 + dimSub)))
      {vec : Vec (1 + dimSub) | speedSq vec.ofLp = 0} = 0 := by
    have hclosed : MeasurableSet {vec : Vec (1 + dimSub) | speedSq vec.ofLp = 0} :=
      (measurableSet_singleton 0).preimage (continuous_speedSq_vec (1 + dimSub)).measurable
    rw [← hmp.measure_preimage hclosed.nullMeasurableSet]
    exact volume_speedSq_eq_zero_pi dimSub
  have hmid : ∫⁻ vec : Vec (1 + dimSub), (cellVec ∩ dispVec ⁻¹' A).indicator W vec =
      ∫⁻ vec : Vec (1 + dimSub), integrand vec * ENNReal.ofReal ‖fderiv ℝ dispVec vec‖ := by
    refine lintegral_congr_ae ?_
    have hae : ∀ᵐ vec : Vec (1 + dimSub) ∂volume, speedSq vec.ofLp ≠ 0 := by
      rw [ae_iff]
      simpa using hzeroVec
    filter_upwards [hae] with vec hne
    rw [norm_fderiv_dispersion_vec (1 + dimSub) vec]
    have hnonneg : 0 ≤ speedSq vec.ofLp := by
      rw [speedSq_eq_sum]
      exact Finset.sum_nonneg fun idx _ => sq_nonneg _
    have hpos : 0 < speedSq vec.ofLp := lt_of_le_of_ne hnonneg (Ne.symm hne)
    have hsqrt : 0 < √(speedSq vec.ofLp) := Real.sqrt_pos.mpr hpos
    by_cases hmem : vec ∈ cellVec ∩ dispVec ⁻¹' A
    · simp only [integrand, baseFn, Set.indicator_of_mem hmem, mul_assoc]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt.le), inv_mul_cancel₀ hsqrt.ne',
        ENNReal.ofReal_one, mul_one]
    · dsimp only [integrand, Set.indicator]
      rw [if_neg hmem, if_neg hmem, zero_mul]
  have hrhs : ∫⁻ energy : ℝ, ∫⁻ vec in dispVec ⁻¹' {energy}, integrand vec ∂μHE[dimSub] =
      ∫⁻ energy in A, ∫⁻ vec in energyShell (1 + dimSub) energy,
        baseFn vec ∂μHE[dimSub] := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun energy => ?_
    rw [lintegral_indicator hsetMeas, Measure.restrict_restrict hsetMeas]
    by_cases henergy : energy ∈ A
    · simp only [Set.indicator_of_mem henergy]
      have hshell : (cellVec ∩ dispVec ⁻¹' A) ∩ dispVec ⁻¹' {energy} =
          energyShell (1 + dimSub) energy := by
        rw [energyShell_eq (1 + dimSub) energy]
        ext vec
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, cellVec, dispVec]
        exact ⟨fun ⟨⟨hcellMem, _⟩, heqEnergy⟩ => ⟨hcellMem, heqEnergy⟩,
          fun ⟨hcellMem, heqEnergy⟩ => ⟨⟨hcellMem, by rw [heqEnergy]; exact henergy⟩, heqEnergy⟩⟩
      rw [hshell]
    · dsimp only [Set.indicator]
      rw [if_neg henergy]
      have hempty : (cellVec ∩ dispVec ⁻¹' A) ∩ dispVec ⁻¹' {energy} = ∅ := by
        ext vec
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro ⟨_, hvecA⟩ hvece
        rw [hvece] at hvecA
        exact henergy hvecA
      rw [hempty, setLIntegral_empty]
  rw [hlhs, hmid, hcoarea, hrhs]

end AndersonDiffusion.Shells
