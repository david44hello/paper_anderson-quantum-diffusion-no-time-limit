-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.RiemannSum

/-!
# Lemma 3.1, second bound: the first damping tends to the free boundary value

For a small damping `t₀` and a fine momentum grid the average of the free propagator over the grid
is close to the boundary value of the free resolvent. With the equation for `r_init` this gives
`r_init → r_free(E)`, the second bound of (3.2) without a rate.
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open MeasureTheory Filter Topology

variable {d : ℕ}

private lemma unit_interval_power_bound (value : ℝ)
    (hNonnegative : 0 ≤ value) (hUpper : value ≤ 1) (powerIndex : ℕ) :
    value ^ (powerIndex + 1) ≤ value := by
  induction powerIndex with
  | zero =>
      simp
  | succ powerIndex inductionHypothesis =>
      calc
        value ^ (powerIndex + 1 + 1) =
            value ^ (powerIndex + 1) * value := pow_succ _ _
        _ ≤ value * value :=
          mul_le_mul_of_nonneg_right inductionHypothesis hNonnegative
        _ ≤ value * 1 :=
          mul_le_mul_of_nonneg_left hUpper hNonnegative
        _ = value := mul_one _

/-- For `t₀ > 0` the free propagator at the damping `t₀ r` is at most `1 / (t₀ c)` in absolute value if `Im r
≥ c > 0`. -/
private lemma damped_resolvent_norm_bound
    (energy damping lowerImaginaryPart : ℝ) (ratio : ℂ)
    (hDamping : 0 < damping) (hLower : 0 < lowerImaginaryPart)
    (hImaginary : lowerImaginaryPart ≤ ratio.im) (frequency : Fin d → ℝ) :
    ‖((dispersion frequency : ℂ) -
        ((energy : ℂ) + (damping : ℂ) * ratio))⁻¹‖ ≤
      (damping * lowerImaginaryPart)⁻¹ := by
  have hRatioPositive : 0 < ratio.im := lt_of_lt_of_le hLower hImaginary
  have hImaginaryIdentity :
      ((energy : ℂ) + (damping : ℂ) * ratio).im =
        damping * ratio.im := by
    simp [Complex.mul_im]
  have hSpectralPositive :
      0 < ((energy : ℂ) + (damping : ℂ) * ratio).im := by
    rw [hImaginaryIdentity]
    exact mul_pos hDamping hRatioPositive
  calc
    ‖((dispersion frequency : ℂ) -
        ((energy : ℂ) + (damping : ℂ) * ratio))⁻¹‖ ≤
        |((energy : ℂ) + (damping : ℂ) * ratio).im|⁻¹ :=
      propagatordecay_norm_inv_le hSpectralPositive.ne' (dispersion frequency)
    _ = (damping * ratio.im)⁻¹ := by
      rw [abs_of_pos hSpectralPositive, hImaginaryIdentity]
    _ ≤ (damping * lowerImaginaryPart)⁻¹ := by
      simpa only [one_div] using
        (one_div_le_one_div_of_le
          (mul_pos hDamping hLower)
          (mul_le_mul_of_nonneg_left hImaginary hDamping.le))

/-- If `|x - z|⁻¹ ≤ K` for all real `x`, then `x ↦ (x - z)⁻¹` is Lipschitz with the constant
`K²`. -/
private lemma real_resolvent_profile_lipschitz
    (spectral : ℂ) (hSpectral : spectral.im ≠ 0)
    (inverseBound : ℝ) (hInverseBound : 0 ≤ inverseBound)
    (hInverse : ∀ value : ℝ, ‖((value : ℂ) - spectral)⁻¹‖ ≤ inverseBound)
    (value otherValue : ℝ) :
    ‖((value : ℂ) - spectral)⁻¹ -
        ((otherValue : ℂ) - spectral)⁻¹‖ ≤
      inverseBound ^ 2 * |value - otherValue| := by
  have hFirstNonzero : (value : ℂ) - spectral ≠ 0 :=
    propagatordecay_sub_ne hSpectral value
  have hSecondNonzero : (otherValue : ℂ) - spectral ≠ 0 :=
    propagatordecay_sub_ne hSpectral otherValue
  have hDifference :
      ((value : ℂ) - spectral)⁻¹ -
          ((otherValue : ℂ) - spectral)⁻¹ =
        ((value : ℂ) - spectral)⁻¹ *
          ((otherValue : ℂ) - (value : ℂ)) *
          ((otherValue : ℂ) - spectral)⁻¹ := by
    field_simp [hFirstNonzero, hSecondNonzero] <;> ring
  have hMiddle :
      ‖(otherValue : ℂ) - (value : ℂ)‖ = |value - otherValue| := by
    calc
      ‖(otherValue : ℂ) - (value : ℂ)‖ =
          ‖((otherValue - value : ℝ) : ℂ)‖ := by
        rw [Complex.ofReal_sub]
      _ = |otherValue - value| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      _ = |value - otherValue| := abs_sub_comm _ _
  calc
    ‖((value : ℂ) - spectral)⁻¹ -
        ((otherValue : ℂ) - spectral)⁻¹‖ =
        ‖((value : ℂ) - spectral)⁻¹‖ *
          |value - otherValue| *
          ‖((otherValue : ℂ) - spectral)⁻¹‖ := by
      rw [hDifference, norm_mul, norm_mul, hMiddle]
    _ ≤ inverseBound * |value - otherValue| * inverseBound :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (hInverse value)
          (abs_nonneg (value - otherValue)))
        (hInverse otherValue)
        (norm_nonneg _)
        (mul_nonneg hInverseBound (abs_nonneg _))
    _ = inverseBound ^ 2 * |value - otherValue| := by ring

/-- If a function has a limit at every point of an open set of energies from the whole upper
half-plane, then it is close to these limits uniformly near a compact subset. -/
private lemma compact_boundary_estimate
    (transform : ℂ → ℂ)
    (openSet : Set ℝ) (hOpen : IsOpen openSet)
    (compactSet : Set ℝ) (hCompact : IsCompact compactSet)
    (hSubset : compactSet ⊆ openSet)
    (boundaryValue : ℝ → ℂ)
    (hBoundary : ∀ energy ∈ openSet,
      Tendsto transform
        (𝓝[{spectral : ℂ | 0 < spectral.im}] (energy : ℂ))
        (𝓝 (boundaryValue energy)))
    (tolerance : ℝ) (hTolerance : 0 < tolerance) :
    ∃ radius > 0, ∀ energy ∈ compactSet, ∀ spectral : ℂ,
      0 < spectral.im → ‖spectral - (energy : ℂ)‖ < radius →
      ‖transform spectral - boundaryValue energy‖ ≤ tolerance := by
  classical
  have hQuarterPositive : 0 < tolerance / 4 := by
    linarith
  have hPointwise : ∀ center : compactSet, ∃ localRadius : ℝ,
      0 < localRadius ∧ ∀ spectral : ℂ,
        0 < spectral.im →
        ‖spectral - (center.val : ℂ)‖ < localRadius →
        ‖transform spectral - boundaryValue center.val‖ < tolerance / 4 := by
    intro center
    obtain ⟨localRadius, hLocalRadius, hEstimate⟩ :=
      (Metric.tendsto_nhdsWithin_nhds.mp
        (hBoundary center.val (hSubset center.property)))
        (tolerance / 4) hQuarterPositive
    refine ⟨localRadius, hLocalRadius, ?_⟩
    intro spectral hSpectral hDistance
    simpa only [dist_eq_norm] using
      (@hEstimate spectral hSpectral
        (show dist spectral (center.val : ℂ) < localRadius by
          simpa only [dist_eq_norm] using hDistance))
  choose localRadius hLocalRadius hLocalEstimate using hPointwise
  let boundaryNeighborhood (center : compactSet) : Set ℝ :=
    {energy | ‖(energy : ℂ) - (center.val : ℂ)‖ < localRadius center / 2}
  have hNeighborhoodOpen :
      ∀ center : compactSet, IsOpen (boundaryNeighborhood center) := by
    intro center
    dsimp [boundaryNeighborhood]
    exact isOpen_lt (by fun_prop) continuous_const
  have hNeighborhoodCover :
      compactSet ⊆ ⋃ center : compactSet, boundaryNeighborhood center := by
    intro energy hEnergy
    refine Set.mem_iUnion.mpr ⟨⟨energy, hEnergy⟩, ?_⟩
    change ‖(energy : ℂ) - (energy : ℂ)‖ <
      localRadius ⟨energy, hEnergy⟩ / 2
    simpa only [sub_self, norm_zero] using
      (half_pos (hLocalRadius ⟨energy, hEnergy⟩))
  obtain ⟨centers, hCover⟩ :=
    hCompact.elim_finite_subcover boundaryNeighborhood
      hNeighborhoodOpen hNeighborhoodCover
  have hFiniteRadius : ∀ selectedCenters : Finset compactSet,
      ∃ radius : ℝ, 0 < radius ∧
        ∀ center ∈ selectedCenters, radius ≤ localRadius center / 2 := by
    intro selectedCenters
    induction selectedCenters using Finset.induction_on with
    | empty =>
        exact ⟨1, zero_lt_one, by simp⟩
    | @insert center remainingCenters hNotMem inductionHypothesis =>
        obtain ⟨remainingRadius, hRemainingRadius, hRemainingBound⟩ :=
          inductionHypothesis
        refine ⟨min (localRadius center / 2) remainingRadius,
          lt_min (half_pos (hLocalRadius center)) hRemainingRadius, ?_⟩
        intro otherCenter hOtherCenter
        rcases Finset.mem_insert.mp hOtherCenter with hEqual | hMember
        · subst otherCenter
          exact min_le_left _ _
        · exact (min_le_right _ _).trans
            (hRemainingBound otherCenter hMember)
  obtain ⟨radius, hRadius, hRadiusBound⟩ := hFiniteRadius centers
  refine ⟨radius, hRadius, ?_⟩
  intro energy hEnergy spectral hSpectral hDistance
  obtain ⟨center, hCenter⟩ := Set.mem_iUnion.mp (hCover hEnergy)
  obtain ⟨hCenterMem, hEnergyNear⟩ := Set.mem_iUnion.mp hCenter
  change ‖(energy : ℂ) - (center.val : ℂ)‖ <
    localRadius center / 2 at hEnergyNear
  have hSpectralNear :
      ‖spectral - (center.val : ℂ)‖ < localRadius center := by
    have hTriangle :
        ‖spectral - (center.val : ℂ)‖ ≤
          ‖spectral - (energy : ℂ)‖ +
            ‖(energy : ℂ) - (center.val : ℂ)‖ := by
      simpa only [dist_eq_norm] using
        (dist_triangle spectral (energy : ℂ) (center.val : ℂ))
    have hBound := hRadiusBound center hCenterMem
    linarith
  let energyPoint : compactSet := ⟨energy, hEnergy⟩
  let height : ℝ :=
    min (localRadius center / 4) (localRadius energyPoint / 2)
  have hHeight : 0 < height := by
    dsimp only [height]
    exact lt_min
      (div_pos (hLocalRadius center) (by norm_num))
      (half_pos (hLocalRadius energyPoint))
  have hHeightCenter : height ≤ localRadius center / 4 :=
    min_le_left _ _
  have hHeightEnergy : height < localRadius energyPoint := by
    have hHalf : height ≤ localRadius energyPoint / 2 :=
      min_le_right _ _
    linarith [hLocalRadius energyPoint]
  let probe : ℂ := (energy : ℂ) + (height : ℂ) * Complex.I
  have hProbeImaginary : 0 < probe.im := by
    simpa [probe, Complex.mul_im] using hHeight
  have hProbeDistance : ‖probe - (energy : ℂ)‖ = height := by
    simp [probe, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hHeight]
  have hProbeNear :
      ‖probe - (center.val : ℂ)‖ < localRadius center := by
    have hTriangle :
        ‖probe - (center.val : ℂ)‖ ≤
          ‖probe - (energy : ℂ)‖ +
            ‖(energy : ℂ) - (center.val : ℂ)‖ := by
      simpa only [dist_eq_norm] using
        (dist_triangle probe (energy : ℂ) (center.val : ℂ))
    rw [hProbeDistance] at hTriangle
    linarith [hLocalRadius center]
  have hProbeAtEnergy :
      ‖transform probe - boundaryValue energy‖ < tolerance / 4 := by
    apply hLocalEstimate energyPoint probe hProbeImaginary
    change ‖probe - (energy : ℂ)‖ < localRadius energyPoint
    rw [hProbeDistance]
    exact hHeightEnergy
  have hProbeAtCenter :
      ‖transform probe - boundaryValue center.val‖ < tolerance / 4 :=
    hLocalEstimate center probe hProbeImaginary hProbeNear
  have hProbeAtCenterReverse :
      ‖boundaryValue center.val - transform probe‖ < tolerance / 4 := by
    rw [norm_sub_rev]
    exact hProbeAtCenter
  have hSpectralAtCenter :
      ‖transform spectral - boundaryValue center.val‖ < tolerance / 4 :=
    hLocalEstimate center spectral hSpectral hSpectralNear
  have hBoundaryTriangle :
      ‖boundaryValue center.val - boundaryValue energy‖ ≤
        ‖boundaryValue center.val - transform probe‖ +
          ‖transform probe - boundaryValue energy‖ := by
    simpa only [dist_eq_norm] using
      (dist_triangle (boundaryValue center.val) (transform probe)
        (boundaryValue energy))
  have hFinalTriangle :
      ‖transform spectral - boundaryValue energy‖ ≤
        ‖transform spectral - boundaryValue center.val‖ +
          ‖boundaryValue center.val - boundaryValue energy‖ := by
    simpa only [dist_eq_norm] using
      (dist_triangle (transform spectral) (boundaryValue center.val)
        (boundaryValue energy))
  linarith

/-- For `t₀ > 0` and `Im r ≥ c > 0` the average of the propagator over a grid with `L ≥ t₀⁻¹⁰` differs from
the integral by at most a constant times `t₀⁸`, uniformly in the energy. The constant depends on `d` and `c`.
-/
private lemma grid_average_riemann_error
    (lowerImaginaryPart : ℝ) (hLower : 0 < lowerImaginaryPart)
    (gridSize : ℕ) [NeZero gridSize]
    (energy damping : ℝ) (ratio : ℂ)
    (hDamping : 0 < damping)
    (hImaginary : lowerImaginaryPart ≤ ratio.im)
    (hGrid : damping⁻¹ ^ 10 ≤ (gridSize : ℝ)) :
    ‖(∑ frequency : Fin d → ZMod gridSize,
          gridPropagator energy damping ratio frequency) /
        (gridSize : ℂ) ^ d -
      ∫ frequency,
        ((dispersion frequency : ℂ) -
          ((energy : ℂ) + (damping : ℂ) * ratio))⁻¹ ∂momentum d‖ ≤
      (4 * Real.pi * (d : ℝ) / lowerImaginaryPart ^ 2) * damping ^ 8 := by
  let spectral : ℂ := (energy : ℂ) + (damping : ℂ) * ratio
  let inverseBound : ℝ := (damping * lowerImaginaryPart)⁻¹
  have hRatioPositive : 0 < ratio.im :=
    lt_of_lt_of_le hLower hImaginary
  have hImaginaryIdentity : spectral.im = damping * ratio.im := by
    simp [spectral, Complex.mul_im]
  have hSpectralPositive : 0 < spectral.im := by
    rw [hImaginaryIdentity]
    exact mul_pos hDamping hRatioPositive
  have hInverseBound : 0 ≤ inverseBound := by
    dsimp only [inverseBound]
    positivity
  have hInverse (value : ℝ) :
      ‖((value : ℂ) - spectral)⁻¹‖ ≤ inverseBound := by
    calc
      ‖((value : ℂ) - spectral)⁻¹‖ ≤ |spectral.im|⁻¹ :=
        propagatordecay_norm_inv_le hSpectralPositive.ne' value
      _ = (damping * ratio.im)⁻¹ := by
        rw [abs_of_pos hSpectralPositive, hImaginaryIdentity]
      _ ≤ inverseBound := by
        dsimp only [inverseBound]
        simpa only [one_div] using
          (one_div_le_one_div_of_le
            (mul_pos hDamping hLower)
            (mul_le_mul_of_nonneg_left hImaginary hDamping.le))
  have hGridFunction (frequency : Fin d → ZMod gridSize) :
      ((gridDispersion frequency : ℂ) - spectral)⁻¹ =
        gridPropagator energy damping ratio frequency := by
    change
      ((gridDispersion frequency : ℂ) -
        ((energy : ℂ) + (damping : ℂ) * ratio))⁻¹ =
      ((gridDispersion frequency : ℂ) -
        (energy : ℂ) - (damping : ℂ) * ratio)⁻¹
    congr 1
    ring
  have hQuadrature :
      ‖(∑ frequency : Fin d → ZMod gridSize,
            gridPropagator energy damping ratio frequency) /
          (gridSize : ℂ) ^ d -
        ∫ frequency,
          ((dispersion frequency : ℂ) - spectral)⁻¹ ∂momentum d‖ ≤
        (4 * Real.pi * (d : ℝ) * inverseBound ^ 2) /
          (gridSize : ℝ) := by
    simpa only [hGridFunction] using
      (grid_average_profile (d := d)
        (fun value : ℝ => ((value : ℂ) - spectral)⁻¹)
        (inverseBound ^ 2) (sq_nonneg inverseBound)
        (real_resolvent_profile_lipschitz spectral hSpectralPositive.ne'
          inverseBound hInverseBound hInverse)
        gridSize)
  have hInversePowerPositive : 0 < damping⁻¹ ^ 10 :=
    pow_pos (inv_pos.mpr hDamping) _
  have hInverseGrid : (gridSize : ℝ)⁻¹ ≤ damping ^ 10 := by
    have hReciprocal :=
      one_div_le_one_div_of_le hInversePowerPositive hGrid
    simpa only [one_div, inv_pow, inv_inv] using hReciprocal
  have hCoefficient :
      0 ≤ 4 * Real.pi * (d : ℝ) * inverseBound ^ 2 := by
    positivity
  calc
    ‖(∑ frequency : Fin d → ZMod gridSize,
          gridPropagator energy damping ratio frequency) /
        (gridSize : ℂ) ^ d -
      ∫ frequency,
        ((dispersion frequency : ℂ) -
          ((energy : ℂ) + (damping : ℂ) * ratio))⁻¹ ∂momentum d‖ ≤
        (4 * Real.pi * (d : ℝ) * inverseBound ^ 2) /
          (gridSize : ℝ) := hQuadrature
    _ = (4 * Real.pi * (d : ℝ) * inverseBound ^ 2) *
        (gridSize : ℝ)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (4 * Real.pi * (d : ℝ) * inverseBound ^ 2) *
        damping ^ 10 :=
      mul_le_mul_of_nonneg_left hInverseGrid hCoefficient
    _ = (4 * Real.pi * (d : ℝ) / lowerImaginaryPart ^ 2) *
        damping ^ 8 := by
      dsimp only [inverseBound]
      field_simp [hDamping.ne', hLower.ne'] <;> ring

/-- If the free resolvent `∫ (a(q) - z)⁻¹ dq/(2π)ᵈ` has the boundary values `b E` on the open set `U`, then the
average of the propagator over a fine grid, at the damping `t₀ r` with `Im r ≥ c > 0` and `|r| ≤ C`, is close to `b E`
for small `t₀`. -/
theorem grid_average_limit (U : Set ℝ) (hU : IsOpen U) (K : Set ℝ) (hK : IsCompact K) (hKU : K ⊆ U)
    (b : ℝ → ℂ) (hb : ∀ E ∈ U, Tendsto (fun z : ℂ => ∫ q, ((dispersion q : ℂ) - z)⁻¹ ∂momentum d)
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (b E))) (c C : ℝ) (hc : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ > 0, ∀ (L : ℕ) [NeZero L] (E t₀ : ℝ) (r : ℂ), E ∈ K → 0 < t₀ → t₀ < κ → c ≤ r.im → ‖r‖ ≤ C →
      t₀⁻¹ ^ 10 ≤ L →
      ‖(∑ q : Fin d → ZMod L, gridPropagator E t₀ r q) / (L : ℂ) ^ d - b E‖ ≤ ε := by
  let freeTransform : ℂ → ℂ :=
    fun spectral => ∫ frequency,
      ((dispersion frequency : ℂ) - spectral)⁻¹ ∂momentum d
  let gridErrorConstant : ℝ := 4 * Real.pi * (d : ℝ) / c ^ 2
  have hGridErrorConstant : 0 ≤ gridErrorConstant := by
    dsimp [gridErrorConstant]
    positivity
  obtain ⟨boundaryRadius, hBoundaryRadius, hBoundaryEstimate⟩ :=
    compact_boundary_estimate freeTransform U hU K hK hKU b hb
      (ε / 2) (half_pos hε)
  have hRatioDenominator : 0 < |C| + 1 := by
    positivity
  have hErrorDenominator : 0 < 2 * (gridErrorConstant + 1) := by
    linarith
  refine ⟨min 1
      (min (boundaryRadius / (|C| + 1))
        (ε / (2 * (gridErrorConstant + 1)))),
    lt_min zero_lt_one
      (lt_min (div_pos hBoundaryRadius hRatioDenominator)
        (div_pos hε hErrorDenominator)), ?_⟩
  intro gridSize instGridSize energy damping ratio
    hEnergy hDamping hSmall hImaginary hNorm hGrid
  rcases lt_min_iff.mp hSmall with ⟨hSmallOne, hSmallRest⟩
  rcases lt_min_iff.mp hSmallRest with ⟨hSmallBoundary, hSmallError⟩
  let spectral : ℂ := (energy : ℂ) + (damping : ℂ) * ratio
  have hSpectralPositive : 0 < spectral.im := by
    dsimp [spectral]
    simpa [Complex.mul_im] using
      (mul_pos hDamping (lt_of_lt_of_le hc hImaginary))
  have hRatioBound : ‖ratio‖ ≤ |C| + 1 := by
    have hAbsolute : C ≤ |C| := le_abs_self C
    linarith
  have hBoundaryProduct : damping * (|C| + 1) < boundaryRadius :=
    (lt_div_iff₀ hRatioDenominator).mp hSmallBoundary
  have hSpectralDistance :
      ‖spectral - (energy : ℂ)‖ < boundaryRadius := by
    calc
      ‖spectral - (energy : ℂ)‖ = damping * ‖ratio‖ := by
        simp [spectral, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hDamping]
      _ ≤ damping * (|C| + 1) :=
        mul_le_mul_of_nonneg_left hRatioBound hDamping.le
      _ < boundaryRadius := hBoundaryProduct
  have hBoundaryError :
      ‖freeTransform spectral - b energy‖ ≤ ε / 2 :=
    hBoundaryEstimate energy hEnergy spectral hSpectralPositive hSpectralDistance
  have hGridError :
      ‖(∑ frequency : Fin d → ZMod gridSize,
            gridPropagator energy damping ratio frequency) /
          (gridSize : ℂ) ^ d - freeTransform spectral‖ ≤
        gridErrorConstant * damping ^ 8 := by
    exact grid_average_riemann_error c hc gridSize energy damping ratio
      hDamping hImaginary hGrid
  have hPower : damping ^ 8 ≤ damping :=
    unit_interval_power_bound damping hDamping.le hSmallOne.le 7
  have hErrorProduct :
      damping * (2 * (gridErrorConstant + 1)) < ε :=
    (lt_div_iff₀ hErrorDenominator).mp hSmallError
  have hErrorBudget : gridErrorConstant * damping ^ 8 ≤ ε / 2 := by
    calc
      gridErrorConstant * damping ^ 8 ≤ gridErrorConstant * damping :=
        mul_le_mul_of_nonneg_left hPower hGridErrorConstant
      _ ≤ ε / 2 := by
        nlinarith only [hErrorProduct, hDamping]
  calc
    ‖(∑ frequency : Fin d → ZMod gridSize,
          gridPropagator energy damping ratio frequency) /
        (gridSize : ℂ) ^ d - b energy‖ ≤
        ‖(∑ frequency : Fin d → ZMod gridSize,
            gridPropagator energy damping ratio frequency) /
          (gridSize : ℂ) ^ d - freeTransform spectral‖ +
        ‖freeTransform spectral - b energy‖ := by
      simpa only [dist_eq_norm] using
        (dist_triangle
          ((∑ frequency : Fin d → ZMod gridSize,
              gridPropagator energy damping ratio frequency) /
            (gridSize : ℂ) ^ d)
          (freeTransform spectral) (b energy))
    _ ≤ gridErrorConstant * damping ^ 8 + ε / 2 :=
      add_le_add hGridError hBoundaryError
    _ ≤ ε := by
      linarith only [hErrorBudget]

end AndersonDiffusion.Walk
