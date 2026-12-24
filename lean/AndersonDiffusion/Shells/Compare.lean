-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Neighbouring energy shells near the bottom of the free spectrum

The radial map between two shells `{a = -2d + s}` and `{a = -2d + s'}` has a Lipschitz constant
`1 + O(|s - s'|)`. So the surface integrals over the shells are Lipschitz functions of the energy.
This gives the continuity of `ρ₀` and of the mean squared velocity of Section 1.1 near the band.
-/

@[expose] public section

namespace AndersonDiffusion.Shells

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- The excess energy `2(1 - cos q)` of one coordinate is nonnegative. -/
private theorem coordinate_excess_nonnegative (coordinateValue : ℝ) :
    0 ≤ 2 * (1 - Real.cos coordinateValue) := by
  exact mul_nonneg (by norm_num)
    (sub_nonneg.mpr (Real.cos_le_one coordinateValue))

/-- The half-angle expression for a coordinate's excess energy. -/
private theorem coordinate_excess_eq_sin_sq (coordinateValue : ℝ) :
    2 * (1 - Real.cos coordinateValue) =
      4 * Real.sin (coordinateValue / 2) ^ 2 := by
  have hdoubleAngle :
      Real.cos coordinateValue =
        Real.cos (coordinateValue / 2) ^ 2 -
          Real.sin (coordinateValue / 2) ^ 2 := by
    calc
      Real.cos coordinateValue =
          Real.cos (coordinateValue / 2 + coordinateValue / 2) := by
            congr 1 <;> ring
      _ = Real.cos (coordinateValue / 2) ^ 2 -
          Real.sin (coordinateValue / 2) ^ 2 := by
            rw [Real.cos_add]
            ring
  nlinarith [Real.sin_sq_add_cos_sq (coordinateValue / 2)]

/-- The excess energy is bounded above by the squared coordinate. -/
private theorem coordinate_excess_le_sq (coordinateValue : ℝ) :
    2 * (1 - Real.cos coordinateValue) ≤ coordinateValue ^ 2 := by
  have hsineSquared :
      Real.sin (coordinateValue / 2) ^ 2 ≤ (coordinateValue / 2) ^ 2 :=
    Real.sin_sq_le_sq
  rw [coordinate_excess_eq_sin_sq]
  nlinarith

/-- A quantitative lower bound for the absolute value of sine near zero. -/
private theorem abs_sin_lower_small {angle : ℝ}
    (hangle : |angle| ≤ (1 / 6 : ℝ)) :
    (49 / 50 : ℝ) * |angle| ≤ |Real.sin angle| := by
  have habsoluteNonnegative : 0 ≤ |angle| := abs_nonneg angle
  have hsquare :
      |angle| ^ 2 ≤ (1 / 6 : ℝ) ^ 2 :=
    pow_le_pow_left₀ habsoluteNonnegative hangle 2
  have hcube : |angle| ^ 3 ≤ |angle| / 36 := by
    have hmultiplied :=
      mul_le_mul_of_nonneg_right hsquare habsoluteNonnegative
    nlinarith only [hmultiplied]
  have hsineError := Real.abs_sub_sin_le angle
  have htriangle :
      |angle| ≤ |angle - Real.sin angle| + |Real.sin angle| := by
    calc
      |angle| = |(angle - Real.sin angle) + Real.sin angle| := by
        congr 1
        ring
      _ ≤ |angle - Real.sin angle| + |Real.sin angle| :=
        abs_add_le _ _
  nlinarith only [htriangle, hsineError, hcube, habsoluteNonnegative]

/-- On a small coordinate interval, the excess energy controls the squared coordinate. -/
private theorem coordinate_excess_lower_of_abs_le_third
    (coordinateValue : ℝ)
    (hcoordinate : |coordinateValue| ≤ (1 / 3 : ℝ)) :
    (19 / 20 : ℝ) * coordinateValue ^ 2 ≤
      2 * (1 - Real.cos coordinateValue) := by
  have hhalf : |coordinateValue / 2| ≤ (1 / 6 : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsineLower := abs_sin_lower_small hhalf
  have hsineSquared :=
    pow_le_pow_left₀
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 49 / 50)
        (abs_nonneg (coordinateValue / 2)))
      hsineLower 2
  simp only [mul_pow, sq_abs] at hsineSquared
  rw [coordinate_excess_eq_sin_sq]
  nlinarith only [hsineSquared, sq_nonneg coordinateValue]

/-- The product of a small angle and its sine has a quadratic lower bound. -/
private theorem coordinate_mul_sin_lower
    (coordinateValue : ℝ)
    (hcoordinate : |coordinateValue| ≤ (1 / 4 : ℝ)) :
    (1 / 2 : ℝ) * coordinateValue ^ 2 ≤
      coordinateValue * Real.sin coordinateValue := by
  have hsquare :
      |coordinateValue| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg coordinateValue) hcoordinate 2
  have hfourth :
      |coordinateValue| ^ 4 ≤ |coordinateValue| ^ 2 / 16 := by
    have hmultiplied :=
      mul_le_mul_of_nonneg_right hsquare
        (sq_nonneg |coordinateValue|)
    nlinarith only [hmultiplied]
  have herrorProduct :
      |coordinateValue * (coordinateValue - Real.sin coordinateValue)| ≤
        coordinateValue ^ 2 / 96 := by
    rw [abs_mul]
    calc
      |coordinateValue| * |coordinateValue - Real.sin coordinateValue| ≤
          |coordinateValue| * (|coordinateValue| ^ 3 / 6) :=
        mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le coordinateValue)
          (abs_nonneg coordinateValue)
      _ ≤ coordinateValue ^ 2 / 96 := by
        nlinarith only [hfourth, sq_abs coordinateValue]
  have hproductUpper :=
    (le_abs_self
      (coordinateValue * (coordinateValue - Real.sin coordinateValue))).trans
      herrorProduct
  nlinarith only [hproductUpper, sq_nonneg coordinateValue]

/-- The shifted dispersion is the sum of its nonnegative coordinate contributions. -/
private theorem excess_eq_coordinate_sum (point : Vec d) :
    dispersion point.ofLp + 2 * (d : ℝ) =
      ∑ coordinate : Fin d, 2 * (1 - Real.cos (point coordinate)) := by
  classical
  have hexpansion :
      (∑ coordinate : Fin d, 2 * (1 - Real.cos (point coordinate))) =
        (d : ℝ) * 2 -
          2 * (∑ coordinate : Fin d, Real.cos (point coordinate)) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [hexpansion]
  change
    -2 * (∑ coordinate : Fin d, Real.cos (point coordinate)) +
        2 * (d : ℝ) =
      (d : ℝ) * 2 -
        2 * (∑ coordinate : Fin d, Real.cos (point coordinate))
  ring

/-- On the shell, the sum of coordinate excess energies is the shell parameter. -/
private theorem shell_excess_sum {energy : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy)) :
    (∑ coordinate : Fin d, 2 * (1 - Real.cos (point coordinate))) = energy := by
  calc
    (∑ coordinate : Fin d, 2 * (1 - Real.cos (point coordinate))) =
        dispersion point.ofLp + 2 * (d : ℝ) :=
      (excess_eq_coordinate_sum point).symm
    _ = energy := by
      rw [hpoint.2]
      ring

/-- The shell equation in half-angle coordinates. -/
private theorem shell_sin_sq_sum {energy : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy)) :
    (∑ coordinate : Fin d, 4 * Real.sin (point coordinate / 2) ^ 2) = energy := by
  simpa only [coordinate_excess_eq_sin_sq] using shell_excess_sum hpoint

/-- Each coordinate contributes at most the total excess energy. -/
private theorem shell_coordinate_excess_le {energy : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (coordinate : Fin d) :
    2 * (1 - Real.cos (point coordinate)) ≤ energy := by
  classical
  calc
    2 * (1 - Real.cos (point coordinate)) ≤
        ∑ otherCoordinate : Fin d,
          2 * (1 - Real.cos (point otherCoordinate)) := by
      exact Finset.single_le_sum
        (fun otherCoordinate _ =>
          coordinate_excess_nonnegative (point otherCoordinate))
        (Finset.mem_univ coordinate)
    _ = energy := shell_excess_sum hpoint

/-- The cosine of every shell coordinate is uniformly close to one. -/
private theorem shell_coordinate_cos_lower {energy : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (coordinate : Fin d) :
    (99 / 100 : ℝ) ≤ Real.cos (point coordinate) := by
  have hcoordinate := shell_coordinate_excess_le hpoint coordinate
  linarith

/-- Jordan's inequality first puts every shell coordinate in a fixed small interval. -/
private theorem shell_coordinate_abs_le_third {energy : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (coordinate : Fin d) :
    |point coordinate| ≤ (1 / 3 : ℝ) := by
  have hcellBound : |point coordinate| ≤ Real.pi := by
    exact abs_le.mpr
      ⟨(hpoint.1 coordinate).1, (hpoint.1 coordinate).2.le⟩
  have hcosUpper := Real.cos_le_one_sub_mul_cos_sq hcellBound
  have hcosLower :=
    shell_coordinate_cos_lower hpoint henergyUpper coordinate
  have hratio :
      2 * (point coordinate) ^ 2 / Real.pi ^ 2 ≤ (1 / 100 : ℝ) := by
    calc
      2 * (point coordinate) ^ 2 / Real.pi ^ 2 =
          2 / Real.pi ^ 2 * (point coordinate) ^ 2 := by ring
      _ ≤ (1 / 100 : ℝ) := by
        linarith
  have hpiSquaredPositive : 0 < Real.pi ^ 2 :=
    pow_pos Real.pi_pos 2
  have hcleared := (div_le_iff₀ hpiSquaredPositive).mp hratio
  have hpiSquaredUpper : Real.pi ^ 2 < (16 : ℝ) := by
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  apply
    (sq_le_sq₀ (abs_nonneg (point coordinate))
      (by norm_num : (0 : ℝ) ≤ 1 / 3)).mp
  rw [sq_abs]
  nlinarith only [hcleared, hpiSquaredUpper]

/-- Every coordinate of a low-energy shell has absolute value at most `1/6`. -/
private theorem shell_coordinate_abs_le_sixth {energy : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (coordinate : Fin d) :
    |point coordinate| ≤ (1 / 6 : ℝ) := by
  have hcoarse :=
    shell_coordinate_abs_le_third hpoint henergyUpper coordinate
  have hquadratic :=
    coordinate_excess_lower_of_abs_le_third (point coordinate) hcoarse
  have hexcess := shell_coordinate_excess_le hpoint coordinate
  apply
    (sq_le_sq₀ (abs_nonneg (point coordinate))
      (by norm_num : (0 : ℝ) ≤ 1 / 6)).mp
  rw [sq_abs]
  nlinarith only [hquadratic, hexcess, henergyUpper]

/-- The shell parameter is at most the sum of the squared coordinates. -/
private theorem shell_energy_le_coordinate_sq_sum {energy : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy)) :
    energy ≤ ∑ coordinate : Fin d, (point coordinate) ^ 2 := by
  calc
    energy =
        ∑ coordinate : Fin d, 2 * (1 - Real.cos (point coordinate)) :=
      (shell_excess_sum hpoint).symm
    _ ≤ ∑ coordinate : Fin d, (point coordinate) ^ 2 := by
      exact Finset.sum_le_sum
        (fun coordinate _ => coordinate_excess_le_sq (point coordinate))

/-- The squared Euclidean norm lies between the energy and `1.1` times the energy. -/
private theorem shell_norm_sq_bounds {energy : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyUpper : energy ≤ (1 / 50 : ℝ)) :
    energy ≤ ‖point‖ ^ 2 ∧ ‖point‖ ^ 2 ≤ (11 / 10 : ℝ) * energy := by
  have hsumLower :
      (19 / 20 : ℝ) *
          (∑ coordinate : Fin d, (point coordinate) ^ 2) ≤ energy := by
    calc
      (19 / 20 : ℝ) *
          (∑ coordinate : Fin d, (point coordinate) ^ 2) =
          ∑ coordinate : Fin d, (19 / 20 : ℝ) * (point coordinate) ^ 2 :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ coordinate : Fin d, 2 * (1 - Real.cos (point coordinate)) := by
        apply Finset.sum_le_sum
        intro coordinate _
        exact coordinate_excess_lower_of_abs_le_third (point coordinate)
          (shell_coordinate_abs_le_third hpoint henergyUpper coordinate)
      _ = energy := shell_excess_sum hpoint
  constructor
  · rw [EuclideanSpace.real_norm_sq_eq]
    exact shell_energy_le_coordinate_sq_sum hpoint
  · rw [EuclideanSpace.real_norm_sq_eq]
    have hsumNonnegative :
        0 ≤ ∑ coordinate : Fin d, (point coordinate) ^ 2 :=
      Finset.sum_nonneg fun coordinate _ => sq_nonneg (point coordinate)
    linarith

/-- Low-energy shells lie in the Euclidean ball of radius `1/6`. -/
private theorem shell_norm_le_sixth {energy : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyUpper : energy ≤ (1 / 50 : ℝ)) :
    ‖point‖ ≤ (1 / 6 : ℝ) := by
  have hnormSquared := (shell_norm_sq_bounds hpoint henergyUpper).2
  apply
    (sq_le_sq₀ (norm_nonneg point)
      (by norm_num : (0 : ℝ) ≤ 1 / 6)).mp
  nlinarith only [hnormSquared, henergyUpper]

/-- Scaling a shell point by a factor in `[0, 3/2]` stays in the coordinate box. -/
private theorem shell_scaled_coordinate_abs_le_quarter
    {energy radialScale : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (hscale : radialScale ∈ Set.Icc (0 : ℝ) (3 / 2)) :
    ∀ coordinate : Fin d,
      |radialScale * point coordinate| ≤ (1 / 4 : ℝ) := by
  intro coordinate
  rw [abs_mul, abs_of_nonneg hscale.1]
  calc
    radialScale * |point coordinate| ≤ radialScale * (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (shell_coordinate_abs_le_sixth hpoint henergyUpper coordinate)
        hscale.1
    _ ≤ (1 / 4 : ℝ) := by
      linarith [hscale.2]

/-- The expression for the radial derivative has a quadratic lower bound. -/
private theorem radial_energy_slope_lower
    (point : Vec d) (radialScale : ℝ)
    (hscaleNonnegative : 0 ≤ radialScale)
    (hscaledCoordinates : ∀ coordinate : Fin d,
      |radialScale * point coordinate| ≤ (1 / 4 : ℝ)) :
    radialScale * ‖point‖ ^ 2 ≤
      ∑ coordinate : Fin d,
        2 * point coordinate * Real.sin (radialScale * point coordinate) := by
  obtain hscaleZero | hscalePositive := hscaleNonnegative.eq_or_lt
  · rw [← hscaleZero]
    simp
  · rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro coordinate _
    have hcoordinate :=
      coordinate_mul_sin_lower (radialScale * point coordinate)
        (hscaledCoordinates coordinate)
    by_contra hfailure
    have hgapPositive :
        0 < radialScale * (point coordinate) ^ 2 -
          2 * point coordinate * Real.sin (radialScale * point coordinate) :=
      sub_pos.mpr (lt_of_not_ge hfailure)
    have hscaledGapPositive := mul_pos hscalePositive hgapPositive
    nlinarith only [hcoordinate, hscaledGapPositive]

/-- On a positive-energy window, the radial slope expression is uniformly bounded below. -/
private theorem shell_radial_energy_slope_lower
    {baseEnergy energy radialScale : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (hscale : radialScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    baseEnergy / 2 ≤
      ∑ coordinate : Fin d,
        2 * point coordinate * Real.sin (radialScale * point coordinate) := by
  have hscaleNonnegative : 0 ≤ radialScale := by
    linarith [hscale.1]
  have hscaledCoordinates :=
    shell_scaled_coordinate_abs_le_quarter hpoint henergyUpper
      ⟨hscaleNonnegative, hscale.2⟩
  have hgeneralSlope :=
    radial_energy_slope_lower point radialScale
      hscaleNonnegative hscaledCoordinates
  have hnormLower := (shell_norm_sq_bounds hpoint henergyUpper).1
  have hmultiplied :=
    mul_nonneg (sub_nonneg.mpr hscale.1) (sq_nonneg ‖point‖)
  nlinarith only [hgeneralSlope, hnormLower, hmultiplied, henergyLower]

/-- A shell at positive excess energy does not contain the origin. -/
private theorem shell_ne_zero {energy : ℝ} {point : Vec d}
    (henergyPositive : 0 < energy)
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy)) :
    point ≠ 0 := by
  intro hpointZero
  subst point
  have hsum := shell_excess_sum hpoint
  have henergyZero : energy = 0 := by
    simpa using hsum.symm
  exact (ne_of_gt henergyPositive) henergyZero

/-- The excess energy along a ray. -/
private noncomputable def radialExcess (point : Vec d) (radialScale : ℝ) : ℝ :=
  ∑ coordinate : Fin d,
    2 * (1 - Real.cos (radialScale * point coordinate))

/-- The radial excess is the shifted dispersion at the scaled point. -/
private theorem radialExcess_eq_shifted_dispersion
    (point : Vec d) (radialScale : ℝ) :
    radialExcess point radialScale =
      dispersion (radialScale • point).ofLp + 2 * (d : ℝ) := by
  exact (excess_eq_coordinate_sum (radialScale • point)).symm

/-- For a point of a shell the radial excess at the scale one is the parameter of the shell. -/
private theorem shell_radialExcess_one {energy : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy)) :
    radialExcess point 1 = energy := by
  simpa only [radialExcess, one_mul] using shell_excess_sum hpoint

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the excess energy along a ray. -/
private theorem radialExcess_hasDerivAt
    (point : Vec d) (radialScale : ℝ) :
    HasDerivAt (radialExcess point)
      (∑ coordinate : Fin d,
        2 * point coordinate * Real.sin (radialScale * point coordinate))
      radialScale := by
  have hcoordinateDerivative : ∀ coordinate : Fin d,
      HasDerivAt
        (fun currentScale : ℝ =>
          2 * (1 - Real.cos (currentScale * point coordinate)))
        (2 * point coordinate * Real.sin (radialScale * point coordinate))
        radialScale := by
    intro coordinate
    have hlinear :
        HasDerivAt (fun currentScale : ℝ => currentScale * point coordinate)
          (point coordinate) radialScale := by
      convert! (hasDerivAt_id radialScale).mul_const (point coordinate)
        using 1 <;> simp
    convert!
      ((hasDerivAt_const radialScale (1 : ℝ)).sub hlinear.cos).const_mul 2
      using 1 <;> ring
  convert!
    (HasDerivAt.fun_sum (u := Finset.univ)
      (fun coordinate _ => hcoordinateDerivative coordinate))
    using 1 <;> simp [radialExcess]

/-- The radial energy function is differentiable on the whole real line. -/
private theorem radialExcess_differentiable (point : Vec d) :
    Differentiable ℝ (radialExcess point) := by
  intro radialScale
  exact (radialExcess_hasDerivAt point radialScale).differentiableAt

/-- Along a ray the excess energy grows at least linearly for scales between `1/2` and `3/2`. -/
private theorem shell_radialExcess_growth
    {baseEnergy energy : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (lowerScale upperScale : ℝ)
    (hlowerScale : lowerScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hupperScale : upperScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hscales : lowerScale ≤ upperScale) :
    baseEnergy / 2 * (upperScale - lowerScale) ≤
      radialExcess point upperScale - radialExcess point lowerScale := by
  have hconvex : Convex ℝ (Set.Icc (1 / 2 : ℝ) (3 / 2)) :=
    convex_Icc _ _
  have hderivativeLower :
      ∀ currentScale ∈ interior (Set.Icc (1 / 2 : ℝ) (3 / 2)),
        baseEnergy / 2 ≤ deriv (radialExcess point) currentScale := by
    intro currentScale hcurrentScale
    rw [(radialExcess_hasDerivAt point currentScale).deriv]
    exact shell_radial_energy_slope_lower hpoint henergyLower henergyUpper
      (interior_subset hcurrentScale)
  exact hconvex.mul_sub_le_image_sub_of_le_deriv
    (radialExcess_differentiable point).continuous.continuousOn
    (radialExcess_differentiable point).differentiableOn
    hderivativeLower lowerScale hlowerScale upperScale hupperScale hscales

/-- Positive-energy rays have strictly increasing energy on the scale interval. -/
private theorem shell_radialExcess_strictMonoOn
    {baseEnergy energy : ℝ} {point : Vec d}
    (hbasePositive : 0 < baseEnergy)
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ)) :
    StrictMonoOn (radialExcess point) (Set.Icc (1 / 2 : ℝ) (3 / 2)) := by
  intro lowerScale hlowerScale upperScale hupperScale hscales
  have hgrowth :=
    shell_radialExcess_growth hpoint henergyLower henergyUpper
      lowerScale upperScale hlowerScale hupperScale hscales.le
  have hpositive :
      0 < baseEnergy / 2 * (upperScale - lowerScale) :=
    mul_pos (half_pos hbasePositive) (sub_pos.mpr hscales)
  linarith

/-- A target energy determines at most one radial scale in the allowed interval. -/
private theorem shell_radialScale_unique
    {baseEnergy energy targetEnergy firstScale secondScale : ℝ}
    {point : Vec d}
    (hbasePositive : 0 < baseEnergy)
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (hfirstScale : firstScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hsecondScale : secondScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hfirstEnergy : radialExcess point firstScale = targetEnergy)
    (hsecondEnergy : radialExcess point secondScale = targetEnergy) :
    firstScale = secondScale := by
  rcases lt_trichotomy firstScale secondScale with hless | hequal | hgreater
  · have hstrict :=
      shell_radialExcess_strictMonoOn hbasePositive hpoint
        henergyLower henergyUpper hfirstScale hsecondScale hless
    linarith only [hstrict, hfirstEnergy, hsecondEnergy]
  · exact hequal
  · have hstrict :=
      shell_radialExcess_strictMonoOn hbasePositive hpoint
        henergyLower henergyUpper hsecondScale hfirstScale hgreater
    linarith only [hstrict, hfirstEnergy, hsecondEnergy]

/-- The radial energy difference controls the distance of the scale from one. -/
private theorem shell_radialExcess_separation
    {baseEnergy energy radialScale : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (hscale : radialScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    baseEnergy / 2 * |radialScale - 1| ≤
      |radialExcess point radialScale - energy| := by
  have hone : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    constructor <;> norm_num
  by_cases hscaleLe : radialScale ≤ 1
  · have hgrowth :=
      shell_radialExcess_growth hpoint henergyLower henergyUpper
        radialScale 1 hscale hone hscaleLe
    rw [shell_radialExcess_one hpoint] at hgrowth
    rw [abs_of_nonpos (sub_nonpos.mpr hscaleLe)]
    have habsolute :=
      neg_le_abs (radialExcess point radialScale - energy)
    linarith only [hgrowth, habsolute]
  · have hscaleGe : (1 : ℝ) ≤ radialScale :=
      (lt_of_not_ge hscaleLe).le
    have hgrowth :=
      shell_radialExcess_growth hpoint henergyLower henergyUpper
        1 radialScale hone hscale hscaleGe
    rw [shell_radialExcess_one hpoint] at hgrowth
    rw [abs_of_nonneg (sub_nonneg.mpr hscaleGe)]
    exact hgrowth.trans (le_abs_self _)

/-- Nearby energies are attained on the same ray, with a quantitative scale bound. -/
private theorem shell_exists_radialScale
    {baseEnergy energy targetEnergy : ℝ} {point : Vec d}
    (hbasePositive : 0 < baseEnergy)
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (henergyGap : |targetEnergy - energy| ≤ baseEnergy / 4) :
    ∃ radialScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      radialExcess point radialScale = targetEnergy ∧
        |radialScale - 1| ≤
          (2 / baseEnergy) * |targetEnergy - energy| := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    constructor <;> norm_num
  have hone : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    constructor <;> norm_num
  have hthreeHalves : (3 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    constructor <;> norm_num
  have hlower :=
    shell_radialExcess_growth hpoint henergyLower henergyUpper
      (1 / 2) 1 hhalf hone (by norm_num)
  have hupper :=
    shell_radialExcess_growth hpoint henergyLower henergyUpper
      1 (3 / 2) hone hthreeHalves (by norm_num)
  rw [shell_radialExcess_one hpoint] at hlower hupper
  have hgapBounds := abs_le.mp henergyGap
  have htarget :
      targetEnergy ∈ Set.Icc
        (radialExcess point (1 / 2)) (radialExcess point (3 / 2)) := by
    constructor <;> linarith [hgapBounds.1, hgapBounds.2]
  have hcontinuous :
      ContinuousOn (radialExcess point) (Set.Icc (1 / 2 : ℝ) (3 / 2)) :=
    (radialExcess_differentiable point).continuous.continuousOn
  obtain ⟨radialScale, hscale, hscaleEnergy⟩ :=
    intermediate_value_Icc
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2) hcontinuous htarget
  refine ⟨radialScale, hscale, hscaleEnergy, ?_⟩
  have hseparation :=
    shell_radialExcess_separation hpoint henergyLower henergyUpper hscale
  rw [hscaleEnergy] at hseparation
  calc
    |radialScale - 1| ≤
        |targetEnergy - energy| / (baseEnergy / 2) :=
      (le_div_iff₀ (half_pos hbasePositive)).mpr
        (by nlinarith only [hseparation])
    _ = (2 / baseEnergy) * |targetEnergy - energy| := by
      field_simp [ne_of_gt hbasePositive] <;> ring

/-- A radial solution in the allowed scale interval belongs to the target shell. -/
private theorem shell_scaled_mem_of_radialExcess_eq
    {energy targetEnergy radialScale : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (hscale : radialScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hscaleEnergy : radialExcess point radialScale = targetEnergy) :
    radialScale • point ∈ energyShell d (-2 * (d : ℝ) + targetEnergy) := by
  constructor
  · intro coordinate
    have hcoordinate :=
      shell_scaled_coordinate_abs_le_quarter hpoint henergyUpper
        ⟨by linarith [hscale.1], hscale.2⟩ coordinate
    have hcoordinateBounds := abs_le.mp hcoordinate
    change -Real.pi ≤ radialScale * point coordinate ∧
      radialScale * point coordinate < Real.pi
    constructor <;>
      linarith [hcoordinateBounds.1, hcoordinateBounds.2, Real.pi_gt_three]
  · have hexcess := radialExcess_eq_shifted_dispersion point radialScale
    rw [hscaleEnergy] at hexcess
    change dispersion (radialScale • point).ofLp =
      -2 * (d : ℝ) + targetEnergy
    linarith only [hexcess]

/-- Every point of a shell at a height between `s₀ > 0` and `1/50` above the bottom can be moved along its ray
to a point of each shell whose height differs by at most `s₀/4`, and the distance is at most `2/s₀` times the
difference of the heights. -/
private theorem shell_exists_local_radial_transport
    {baseEnergy energy targetEnergy : ℝ} {point : Vec d}
    (hbasePositive : 0 < baseEnergy)
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (henergyGap : |targetEnergy - energy| ≤ baseEnergy / 4) :
    ∃ radialScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
      radialScale • point ∈ energyShell d (-2 * (d : ℝ) + targetEnergy) ∧
        |radialScale - 1| ≤ (2 / baseEnergy) * |targetEnergy - energy| ∧
        ‖radialScale • point - point‖ ≤
          (2 / baseEnergy) * |targetEnergy - energy| := by
  obtain ⟨radialScale, hscale, hscaleEnergy, hscaleGap⟩ :=
    shell_exists_radialScale hbasePositive hpoint henergyLower henergyUpper henergyGap
  refine ⟨radialScale, hscale,
    shell_scaled_mem_of_radialExcess_eq hpoint henergyUpper hscale hscaleEnergy,
    hscaleGap, ?_⟩
  have hdisplacement :
      radialScale • point - point = (radialScale - 1) • point := by
    rw [sub_smul, one_smul]
  rw [hdisplacement, norm_smul, Real.norm_eq_abs]
  calc
    |radialScale - 1| * ‖point‖ ≤
        |radialScale - 1| * (1 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_left
        (shell_norm_le_sixth hpoint henergyUpper)
        (abs_nonneg (radialScale - 1))
    _ ≤ |radialScale - 1| := by
      nlinarith only [abs_nonneg (radialScale - 1)]
    _ ≤ (2 / baseEnergy) * |targetEnergy - energy| := hscaleGap

/-- A bounded scalar derivative controls differences on a closed interval. -/
private theorem scalar_abs_sub_le_of_derivative_bound
    (functionValue derivativeValue : ℝ → ℝ)
    (derivativeBound lowerEndpoint upperEndpoint : ℝ)
    (hderivative : ∀ location,
      HasDerivAt functionValue (derivativeValue location) location)
    (hbound : ∀ location ∈ Set.Icc lowerEndpoint upperEndpoint,
      |derivativeValue location| ≤ derivativeBound)
    {firstPoint secondPoint : ℝ}
    (hfirstPoint : firstPoint ∈ Set.Icc lowerEndpoint upperEndpoint)
    (hsecondPoint : secondPoint ∈ Set.Icc lowerEndpoint upperEndpoint) :
    |functionValue secondPoint - functionValue firstPoint| ≤
      derivativeBound * |secondPoint - firstPoint| := by
  have hfunctionDifferentiable : Differentiable ℝ functionValue := by
    intro location
    exact (hderivative location).differentiableAt
  have hordered :
      ∀ leftPoint ∈ Set.Icc lowerEndpoint upperEndpoint,
      ∀ rightPoint ∈ Set.Icc lowerEndpoint upperEndpoint,
      leftPoint ≤ rightPoint →
        |functionValue rightPoint - functionValue leftPoint| ≤
          derivativeBound * |rightPoint - leftPoint| := by
    intro leftPoint hleftPoint rightPoint hrightPoint horder
    obtain hequal | hstrict := horder.eq_or_lt
    · subst rightPoint
      simp
    · obtain ⟨middlePoint, hmiddlePoint, hslope⟩ :=
        exists_hasDerivAt_eq_slope functionValue derivativeValue hstrict
          hfunctionDifferentiable.continuous.continuousOn
          (fun location _ => hderivative location)
      have hformula :
          functionValue rightPoint - functionValue leftPoint =
            derivativeValue middlePoint * (rightPoint - leftPoint) := by
        exact ((eq_div_iff (sub_ne_zero.mpr hstrict.ne')).mp hslope).symm
      have hmiddleBound :
          |derivativeValue middlePoint| ≤ derivativeBound :=
        hbound middlePoint
          ⟨hleftPoint.1.trans hmiddlePoint.1.le,
            hmiddlePoint.2.le.trans hrightPoint.2⟩
      rw [hformula, abs_mul, abs_of_pos (sub_pos.mpr hstrict)]
      exact mul_le_mul_of_nonneg_right hmiddleBound
        (sub_nonneg.mpr horder)
  by_cases horder : firstPoint ≤ secondPoint
  · exact hordered firstPoint hfirstPoint secondPoint hsecondPoint horder
  · calc
      |functionValue secondPoint - functionValue firstPoint| =
          |functionValue firstPoint - functionValue secondPoint| :=
        abs_sub_comm _ _
      _ ≤ derivativeBound * |firstPoint - secondPoint| :=
        hordered secondPoint hsecondPoint firstPoint hfirstPoint
          (le_of_not_ge horder)
      _ = derivativeBound * |secondPoint - firstPoint| := by
        rw [abs_sub_comm firstPoint secondPoint]

/-- The scalar sine function is Lipschitz with constant one. -/
private theorem scalar_sin_lipschitz (firstPoint secondPoint : ℝ) :
    |Real.sin firstPoint - Real.sin secondPoint| ≤ |firstPoint - secondPoint| := by
  have hestimate :=
    scalar_abs_sub_le_of_derivative_bound Real.sin Real.cos 1
      (min firstPoint secondPoint) (max firstPoint secondPoint)
      (fun location => Real.hasDerivAt_sin location)
      (fun location _ => Real.abs_cos_le_one location)
      (firstPoint := secondPoint) (secondPoint := firstPoint)
      ⟨min_le_right _ _, le_max_right _ _⟩
      ⟨min_le_left _ _, le_max_left _ _⟩
  simpa only [one_mul] using hestimate

/-- The spatial derivative of a radial increment is small when the scale is close to one. -/
private theorem coordinate_radial_slope_difference_bound
    (radialScale coordinateValue : ℝ)
    (hcoordinate : |coordinateValue| ≤ (1 / 6 : ℝ)) :
    |2 * radialScale * Real.sin (radialScale * coordinateValue) -
        2 * Real.sin coordinateValue| ≤
      3 * |radialScale - 1| := by
  have hsineDifference :=
    scalar_sin_lipschitz (radialScale * coordinateValue) coordinateValue
  have hargumentDifference :
      radialScale * coordinateValue - coordinateValue =
        (radialScale - 1) * coordinateValue := by
    ring
  rw [hargumentDifference, abs_mul] at hsineDifference
  have hsineProduct :
      |radialScale - 1| * |Real.sin (radialScale * coordinateValue)| ≤
        |radialScale - 1| := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left
        (Real.abs_sin_le_one (radialScale * coordinateValue))
        (abs_nonneg (radialScale - 1))
  have hcoordinateProduct :
      |radialScale - 1| * |coordinateValue| ≤
        |radialScale - 1| * (1 / 6 : ℝ) :=
    mul_le_mul_of_nonneg_left hcoordinate (abs_nonneg (radialScale - 1))
  calc
    |2 * radialScale * Real.sin (radialScale * coordinateValue) -
        2 * Real.sin coordinateValue| =
        |2 * ((radialScale - 1) * Real.sin (radialScale * coordinateValue) +
          (Real.sin (radialScale * coordinateValue) - Real.sin coordinateValue))| := by
      congr 1
      ring
    _ = 2 * |(radialScale - 1) * Real.sin (radialScale * coordinateValue) +
        (Real.sin (radialScale * coordinateValue) - Real.sin coordinateValue)| := by
      rw [abs_mul]
      norm_num
    _ ≤ 2 * (|(radialScale - 1) * Real.sin (radialScale * coordinateValue)| +
        |Real.sin (radialScale * coordinateValue) - Real.sin coordinateValue|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ = 2 * (|radialScale - 1| * |Real.sin (radialScale * coordinateValue)| +
        |Real.sin (radialScale * coordinateValue) - Real.sin coordinateValue|) := by
      rw [abs_mul]
    _ ≤ 2 * (|radialScale - 1| + |radialScale - 1| * |coordinateValue|) := by
      linarith only [hsineProduct, hsineDifference]
    _ ≤ 3 * |radialScale - 1| := by
      linarith only [hcoordinateProduct, abs_nonneg (radialScale - 1)]

set_option backward.isDefEq.respectTransparency false in
/-- The one-coordinate radial increment is spatially Lipschitz with a small constant. -/
private theorem coordinate_radial_increment_difference_bound
    (radialScale firstCoordinate secondCoordinate : ℝ)
    (hfirstCoordinate : |firstCoordinate| ≤ (1 / 6 : ℝ))
    (hsecondCoordinate : |secondCoordinate| ≤ (1 / 6 : ℝ)) :
    |(2 * (1 - Real.cos (radialScale * firstCoordinate)) -
        2 * (1 - Real.cos firstCoordinate)) -
      (2 * (1 - Real.cos (radialScale * secondCoordinate)) -
        2 * (1 - Real.cos secondCoordinate))| ≤
      (3 * |radialScale - 1|) * |firstCoordinate - secondCoordinate| := by
  have hderivative : ∀ location : ℝ,
      HasDerivAt
        (fun coordinateValue : ℝ =>
          2 * (1 - Real.cos (radialScale * coordinateValue)) -
            2 * (1 - Real.cos coordinateValue))
        (2 * radialScale * Real.sin (radialScale * location) -
          2 * Real.sin location)
        location := by
    intro location
    have hlinear :
        HasDerivAt (fun coordinateValue : ℝ => radialScale * coordinateValue)
          radialScale location := by
      convert! (hasDerivAt_id location).const_mul radialScale
        using 1 <;> simp
    convert!
      (((hasDerivAt_const location (1 : ℝ)).sub hlinear.cos).const_mul 2).sub
        (((hasDerivAt_const location (1 : ℝ)).sub
          (Real.hasDerivAt_cos location)).const_mul 2)
      using 1 <;> ring
  have hbound :
      ∀ location ∈ Set.Icc (-(1 / 6 : ℝ)) (1 / 6 : ℝ),
        |2 * radialScale * Real.sin (radialScale * location) -
            2 * Real.sin location| ≤
          3 * |radialScale - 1| := by
    intro location hlocation
    exact coordinate_radial_slope_difference_bound radialScale location
      (abs_le.mpr hlocation)
  exact scalar_abs_sub_le_of_derivative_bound
    (fun coordinateValue : ℝ =>
      2 * (1 - Real.cos (radialScale * coordinateValue)) -
        2 * (1 - Real.cos coordinateValue))
    (fun location : ℝ =>
      2 * radialScale * Real.sin (radialScale * location) -
        2 * Real.sin location)
    (3 * |radialScale - 1|) (-(1 / 6 : ℝ)) (1 / 6 : ℝ)
    hderivative hbound
    (firstPoint := secondCoordinate) (secondPoint := firstCoordinate)
    (abs_le.mp hsecondCoordinate) (abs_le.mp hfirstCoordinate)

/-- The increment of the excess energy along a ray, from the scale one to a scale `t`, is Lipschitz
in the point, with a constant proportional to `|t - 1|` and the sum of the coordinate distances. -/
private theorem radialExcess_increment_difference_le_coordinate_sum
    (point otherPoint : Vec d) (radialScale : ℝ)
    (hpoint : ∀ coordinate : Fin d, |point coordinate| ≤ (1 / 6 : ℝ))
    (hotherPoint : ∀ coordinate : Fin d,
      |otherPoint coordinate| ≤ (1 / 6 : ℝ)) :
    |(radialExcess point radialScale - radialExcess point 1) -
        (radialExcess otherPoint radialScale - radialExcess otherPoint 1)| ≤
      (3 * |radialScale - 1|) *
        ∑ coordinate : Fin d, |point coordinate - otherPoint coordinate| := by
  have hsumIdentity :
      (radialExcess point radialScale - radialExcess point 1) -
          (radialExcess otherPoint radialScale - radialExcess otherPoint 1) =
        ∑ coordinate : Fin d,
          ((2 * (1 - Real.cos (radialScale * point coordinate)) -
              2 * (1 - Real.cos (point coordinate))) -
            (2 * (1 - Real.cos (radialScale * otherPoint coordinate)) -
              2 * (1 - Real.cos (otherPoint coordinate)))) := by
    simp only [radialExcess, one_mul, Finset.sum_sub_distrib]
  rw [hsumIdentity, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro coordinate _
  exact coordinate_radial_increment_difference_bound radialScale
    (point coordinate) (otherPoint coordinate)
    (hpoint coordinate) (hotherPoint coordinate)

/-- Two radial scales are separated by the corresponding energy difference. -/
private theorem shell_radialExcess_pair_separation
    {baseEnergy energy firstScale secondScale : ℝ} {point : Vec d}
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (hfirstScale : firstScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hsecondScale : secondScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    baseEnergy / 2 * |firstScale - secondScale| ≤
      |radialExcess point firstScale - radialExcess point secondScale| := by
  by_cases horder : firstScale ≤ secondScale
  · have hgrowth :=
      shell_radialExcess_growth hpoint henergyLower henergyUpper
        firstScale secondScale hfirstScale hsecondScale horder
    rw [abs_of_nonpos (sub_nonpos.mpr horder)]
    have habsolute :=
      neg_le_abs (radialExcess point firstScale - radialExcess point secondScale)
    linarith only [hgrowth, habsolute]
  · have hreverseOrder : secondScale ≤ firstScale := le_of_not_ge horder
    have hgrowth :=
      shell_radialExcess_growth hpoint henergyLower henergyUpper
        secondScale firstScale hsecondScale hfirstScale hreverseOrder
    rw [abs_of_nonneg (sub_nonneg.mpr hreverseOrder)]
    exact hgrowth.trans (le_abs_self _)

/-- The coordinate `ℓ¹` distance is bounded by dimension times Euclidean distance. -/
private theorem coordinate_abs_sub_sum_le
    (point otherPoint : Vec d) :
    (∑ coordinate : Fin d, |point coordinate - otherPoint coordinate|) ≤
      (d : ℝ) * ‖point - otherPoint‖ := by
  calc
    (∑ coordinate : Fin d, |point coordinate - otherPoint coordinate|) ≤
        ∑ _coordinate : Fin d, ‖point - otherPoint‖ := by
      apply Finset.sum_le_sum
      intro coordinate _
      simpa [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (point - otherPoint) coordinate)
    _ = (d : ℝ) * ‖point - otherPoint‖ := by
      simp [nsmul_eq_mul]

/-- The increment of the excess energy along a ray is Lipschitz in the point for the Euclidean norm,
with a constant proportional to `|t - 1|`. -/
private theorem radialExcess_increment_difference_le_norm
    (point otherPoint : Vec d) (radialScale : ℝ)
    (hpoint : ∀ coordinate : Fin d, |point coordinate| ≤ (1 / 6 : ℝ))
    (hotherPoint : ∀ coordinate : Fin d,
      |otherPoint coordinate| ≤ (1 / 6 : ℝ)) :
    |(radialExcess point radialScale - radialExcess point 1) -
        (radialExcess otherPoint radialScale - radialExcess otherPoint 1)| ≤
      (3 * (d : ℝ) * |radialScale - 1|) * ‖point - otherPoint‖ := by
  calc
    |(radialExcess point radialScale - radialExcess point 1) -
        (radialExcess otherPoint radialScale - radialExcess otherPoint 1)| ≤
        (3 * |radialScale - 1|) *
          ∑ coordinate : Fin d, |point coordinate - otherPoint coordinate| :=
      radialExcess_increment_difference_le_coordinate_sum
        point otherPoint radialScale hpoint hotherPoint
    _ ≤ (3 * |radialScale - 1|) *
        ((d : ℝ) * ‖point - otherPoint‖) :=
      mul_le_mul_of_nonneg_left (coordinate_abs_sub_sum_le point otherPoint)
        (by positivity)
    _ = (3 * (d : ℝ) * |radialScale - 1|) * ‖point - otherPoint‖ := by
      ring

/-- Every radial solution in the scale interval satisfies the quantitative scale bound. -/
private theorem shell_radialScale_sub_one_le
    {baseEnergy energy targetEnergy radialScale : ℝ} {point : Vec d}
    (hbasePositive : 0 < baseEnergy)
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (hscale : radialScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hscaleEnergy : radialExcess point radialScale = targetEnergy) :
    |radialScale - 1| ≤
      (2 / baseEnergy) * |targetEnergy - energy| := by
  have hseparation :=
    shell_radialExcess_separation hpoint henergyLower henergyUpper hscale
  rw [hscaleEnergy] at hseparation
  calc
    |radialScale - 1| ≤
        |targetEnergy - energy| / (baseEnergy / 2) :=
      (le_div_iff₀ (half_pos hbasePositive)).mpr
        (by nlinarith only [hseparation])
    _ = (2 / baseEnergy) * |targetEnergy - energy| := by
      field_simp [ne_of_gt hbasePositive] <;> ring

/-- The scales transporting two points of the same shell have a small Lipschitz constant. -/
private theorem shell_radialScale_pair_lipschitz
    {baseEnergy energy targetEnergy firstScale secondScale : ℝ}
    {point otherPoint : Vec d}
    (hbasePositive : 0 < baseEnergy)
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (hotherPoint : otherPoint ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (hfirstScale : firstScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hsecondScale : secondScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hfirstEnergy : radialExcess point firstScale = targetEnergy)
    (hsecondEnergy : radialExcess otherPoint secondScale = targetEnergy) :
    |firstScale - secondScale| ≤
      (12 * (d : ℝ) / baseEnergy ^ 2) * |targetEnergy - energy| *
        ‖point - otherPoint‖ := by
  have hincrement :=
    radialExcess_increment_difference_le_norm point otherPoint firstScale
      (shell_coordinate_abs_le_sixth hpoint henergyUpper)
      (shell_coordinate_abs_le_sixth hotherPoint henergyUpper)
  have henergyCancellation :
      (radialExcess point firstScale - radialExcess point 1) -
          (radialExcess otherPoint firstScale - radialExcess otherPoint 1) =
        radialExcess otherPoint secondScale - radialExcess otherPoint firstScale := by
    rw [shell_radialExcess_one hpoint, shell_radialExcess_one hotherPoint,
      hfirstEnergy, hsecondEnergy]
    ring
  rw [henergyCancellation,
    abs_sub_comm (radialExcess otherPoint secondScale)
      (radialExcess otherPoint firstScale)] at hincrement
  have hseparation :=
    shell_radialExcess_pair_separation hotherPoint henergyLower henergyUpper
      hfirstScale hsecondScale
  have hfirstGap :=
    shell_radialScale_sub_one_le hbasePositive hpoint henergyLower henergyUpper
      hfirstScale hfirstEnergy
  calc
    |firstScale - secondScale| ≤
        ((3 * (d : ℝ) * |firstScale - 1|) * ‖point - otherPoint‖) /
          (baseEnergy / 2) :=
      (le_div_iff₀ (half_pos hbasePositive)).mpr
        (by nlinarith only [hseparation, hincrement])
    _ = (2 / baseEnergy) *
        ((3 * (d : ℝ) * |firstScale - 1|) * ‖point - otherPoint‖) := by
      field_simp [ne_of_gt hbasePositive] <;> ring
    _ ≤ (2 / baseEnergy) *
        ((3 * (d : ℝ) * ((2 / baseEnergy) * |targetEnergy - energy|)) *
          ‖point - otherPoint‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg (point - otherPoint))
      exact mul_le_mul_of_nonneg_left hfirstGap (by positivity)
    _ = (12 * (d : ℝ) / baseEnergy ^ 2) * |targetEnergy - energy| *
        ‖point - otherPoint‖ := by
      field_simp [ne_of_gt hbasePositive] <;> ring

/-- Radial transport distorts distances by at most `1 + O(|targetEnergy - energy|)`. -/
private theorem shell_radial_transport_distortion
    {baseEnergy energy targetEnergy firstScale secondScale : ℝ}
    {point otherPoint : Vec d}
    (hbasePositive : 0 < baseEnergy)
    (hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy))
    (hotherPoint : otherPoint ∈ energyShell d (-2 * (d : ℝ) + energy))
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (hfirstScale : firstScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hsecondScale : secondScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hfirstEnergy : radialExcess point firstScale = targetEnergy)
    (hsecondEnergy : radialExcess otherPoint secondScale = targetEnergy) :
    ‖firstScale • point - secondScale • otherPoint‖ ≤
      (1 + (2 / baseEnergy + 12 * (d : ℝ) / baseEnergy ^ 2) *
        |targetEnergy - energy|) * ‖point - otherPoint‖ := by
  have hfirstNonnegative : 0 ≤ firstScale := by
    linarith [hfirstScale.1]
  have hfirstGap :=
    shell_radialScale_sub_one_le hbasePositive hpoint henergyLower henergyUpper
      hfirstScale hfirstEnergy
  have hfirstUpper :
      firstScale ≤ 1 + (2 / baseEnergy) * |targetEnergy - energy| := by
    have habsolute := le_abs_self (firstScale - 1)
    linarith only [hfirstGap, habsolute]
  have hscaleDifference :=
    shell_radialScale_pair_lipschitz hbasePositive hpoint hotherPoint
      henergyLower henergyUpper hfirstScale hsecondScale
      hfirstEnergy hsecondEnergy
  have hotherNorm : ‖otherPoint‖ ≤ (1 : ℝ) :=
    (shell_norm_le_sixth hotherPoint henergyUpper).trans (by norm_num)
  have hdecomposition :
      firstScale • point - secondScale • otherPoint =
        firstScale • (point - otherPoint) +
          (firstScale - secondScale) • otherPoint := by
    rw [smul_sub, sub_smul]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [hdecomposition]
  calc
    ‖firstScale • (point - otherPoint) +
        (firstScale - secondScale) • otherPoint‖ ≤
        ‖firstScale • (point - otherPoint)‖ +
          ‖(firstScale - secondScale) • otherPoint‖ :=
      norm_add_le _ _
    _ = firstScale * ‖point - otherPoint‖ +
        |firstScale - secondScale| * ‖otherPoint‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hfirstNonnegative]
    _ ≤ firstScale * ‖point - otherPoint‖ + |firstScale - secondScale| := by
      apply add_le_add le_rfl
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hotherNorm
          (abs_nonneg (firstScale - secondScale))
    _ ≤ (1 + (2 / baseEnergy) * |targetEnergy - energy|) *
          ‖point - otherPoint‖ +
        (12 * (d : ℝ) / baseEnergy ^ 2) * |targetEnergy - energy| *
          ‖point - otherPoint‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_right hfirstUpper (norm_nonneg (point - otherPoint)))
        hscaleDifference
    _ = (1 + (2 / baseEnergy + 12 * (d : ℝ) / baseEnergy ^ 2) *
        |targetEnergy - energy|) * ‖point - otherPoint‖ := by
      ring

/-- Nearby shells have a transport map with small displacement and near-unit distortion. -/
private theorem shell_exists_local_transport_map
    {baseEnergy energy targetEnergy : ℝ}
    (hbasePositive : 0 < baseEnergy)
    (henergyLower : baseEnergy ≤ energy)
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (henergyGap : |targetEnergy - energy| ≤ baseEnergy / 4) :
    ∃ transport : Vec d → Vec d,
      Set.MapsTo transport
        (energyShell d (-2 * (d : ℝ) + energy))
        (energyShell d (-2 * (d : ℝ) + targetEnergy)) ∧
      (∀ point ∈ energyShell d (-2 * (d : ℝ) + energy),
        ‖transport point - point‖ ≤
          (2 / baseEnergy) * |targetEnergy - energy|) ∧
      ∀ point ∈ energyShell d (-2 * (d : ℝ) + energy),
      ∀ otherPoint ∈ energyShell d (-2 * (d : ℝ) + energy),
        ‖transport point - transport otherPoint‖ ≤
          (1 + (2 / baseEnergy + 12 * (d : ℝ) / baseEnergy ^ 2) *
            |targetEnergy - energy|) * ‖point - otherPoint‖ := by
  classical
  have hscales : ∀ point : Vec d, ∃ radialScale : ℝ,
      point ∈ energyShell d (-2 * (d : ℝ) + energy) →
        radialScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
        radialExcess point radialScale = targetEnergy ∧
        |radialScale - 1| ≤
          (2 / baseEnergy) * |targetEnergy - energy| := by
    intro point
    by_cases hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy)
    · obtain ⟨radialScale, hscale, hscaleEnergy, hscaleGap⟩ :=
        shell_exists_radialScale hbasePositive hpoint
          henergyLower henergyUpper henergyGap
      exact ⟨radialScale, fun _ => ⟨hscale, hscaleEnergy, hscaleGap⟩⟩
    · exact ⟨1, fun hmembership => (hpoint hmembership).elim⟩
  choose radialScale hradialScale using hscales
  refine ⟨fun point => radialScale point • point, ?_, ?_, ?_⟩
  · intro point hpoint
    exact shell_scaled_mem_of_radialExcess_eq hpoint henergyUpper
      (hradialScale point hpoint).1 (hradialScale point hpoint).2.1
  · intro point hpoint
    have hdisplacement :
        radialScale point • point - point = (radialScale point - 1) • point := by
      rw [sub_smul, one_smul]
    change ‖radialScale point • point - point‖ ≤
      (2 / baseEnergy) * |targetEnergy - energy|
    rw [hdisplacement, norm_smul, Real.norm_eq_abs]
    calc
      |radialScale point - 1| * ‖point‖ ≤ |radialScale point - 1| := by
        have hnorm : ‖point‖ ≤ (1 : ℝ) :=
          (shell_norm_le_sixth hpoint henergyUpper).trans (by norm_num)
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hnorm (abs_nonneg (radialScale point - 1))
      _ ≤ (2 / baseEnergy) * |targetEnergy - energy| :=
        (hradialScale point hpoint).2.2
  · intro point hpoint otherPoint hotherPoint
    exact shell_radial_transport_distortion hbasePositive hpoint hotherPoint
      henergyLower henergyUpper
      (hradialScale point hpoint).1 (hradialScale otherPoint hotherPoint).1
      (hradialScale point hpoint).2.1 (hradialScale otherPoint hotherPoint).2.1

/-- Scaling a nonzero radial factor back by its reciprocal restores the excess energy. -/
private theorem radialExcess_smul_inverse
    (point : Vec d) {radialScale : ℝ} (hscaleNonzero : radialScale ≠ 0) :
    radialExcess (radialScale • point) radialScale⁻¹ =
      radialExcess point 1 := by
  simp only [radialExcess_eq_shifted_dispersion, smul_smul,
    inv_mul_cancel₀ hscaleNonzero, one_smul]

/-- The radial map between two nearby shells is onto. -/
private theorem shell_local_radial_map_surjOn
    {baseEnergy energy targetEnergy : ℝ}
    (hbasePositive : 0 < baseEnergy)
    (henergyWindow : energy ∈ Set.Icc baseEnergy (1 / 50 : ℝ))
    (htargetWindow : targetEnergy ∈ Set.Icc baseEnergy (1 / 50 : ℝ))
    (henergyGap : |targetEnergy - energy| ≤ baseEnergy / 8)
    (radialScale : Vec d → ℝ)
    (hscale : ∀ point ∈ energyShell d (-2 * (d : ℝ) + energy),
      radialScale point ∈ Set.Icc (1 / 2 : ℝ) (3 / 2))
    (hscaleEnergy : ∀ point ∈ energyShell d (-2 * (d : ℝ) + energy),
      radialExcess point (radialScale point) = targetEnergy) :
    Set.SurjOn (fun point => radialScale point • point)
      (energyShell d (-2 * (d : ℝ) + energy))
      (energyShell d (-2 * (d : ℝ) + targetEnergy)) := by
  intro targetPoint htargetPoint
  have hreverseGap : |energy - targetEnergy| ≤ baseEnergy / 4 := by
    rw [abs_sub_comm]
    exact henergyGap.trans (by linarith)
  obtain ⟨inverseScale, hinverseScale, hinverseEnergy, hinverseGap⟩ :=
    shell_exists_radialScale hbasePositive htargetPoint
      htargetWindow.1 htargetWindow.2 hreverseGap
  have hinverseGapSmall : |inverseScale - 1| ≤ (1 / 4 : ℝ) := by
    calc
      |inverseScale - 1| ≤ (2 / baseEnergy) * |energy - targetEnergy| :=
        hinverseGap
      _ = (2 / baseEnergy) * |targetEnergy - energy| := by
        rw [abs_sub_comm energy targetEnergy]
      _ ≤ (2 / baseEnergy) * (baseEnergy / 8) :=
        mul_le_mul_of_nonneg_left henergyGap (by positivity)
      _ = (1 / 4 : ℝ) := by
        field_simp [ne_of_gt hbasePositive] <;> ring
  have hinverseBounds :
      (3 / 4 : ℝ) ≤ inverseScale ∧ inverseScale ≤ (5 / 4 : ℝ) := by
    have habsoluteBounds := abs_le.mp hinverseGapSmall
    constructor <;> linarith [habsoluteBounds.1, habsoluteBounds.2]
  have hinversePositive : 0 < inverseScale := by
    linarith [hinverseBounds.1]
  have hreciprocalScale :
      inverseScale⁻¹ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    constructor
    · rw [inv_eq_one_div, le_div_iff₀ hinversePositive]
      linarith only [hinverseBounds.2]
    · rw [inv_eq_one_div, div_le_iff₀ hinversePositive]
      linarith only [hinverseBounds.1]
  have hpreimage :
      inverseScale • targetPoint ∈
        energyShell d (-2 * (d : ℝ) + energy) :=
    shell_scaled_mem_of_radialExcess_eq htargetPoint htargetWindow.2
      hinverseScale hinverseEnergy
  have hreturnEnergy :
      radialExcess (inverseScale • targetPoint) inverseScale⁻¹ = targetEnergy := by
    rw [radialExcess_smul_inverse targetPoint (ne_of_gt hinversePositive)]
    exact shell_radialExcess_one htargetPoint
  have hscaleEqual :
      radialScale (inverseScale • targetPoint) = inverseScale⁻¹ :=
    shell_radialScale_unique hbasePositive hpreimage
      henergyWindow.1 henergyWindow.2
      (hscale (inverseScale • targetPoint) hpreimage) hreciprocalScale
      (hscaleEnergy (inverseScale • targetPoint) hpreimage) hreturnEnergy
  refine ⟨inverseScale • targetPoint, hpreimage, ?_⟩
  change radialScale (inverseScale • targetPoint) •
    (inverseScale • targetPoint) = targetPoint
  rw [hscaleEqual, smul_smul,
    inv_mul_cancel₀ (ne_of_gt hinversePositive), one_smul]

/-- The low-energy shells are closed sets, since they do not reach the boundary of the momentum
cell. -/
private theorem shell_isClosed_low_energy
    (energy : ℝ) (henergyUpper : energy ≤ (1 / 50 : ℝ)) :
    IsClosed (energyShell d (-2 * (d : ℝ) + energy)) := by
  have hshellSet :
      energyShell d (-2 * (d : ℝ) + energy) =
        {point : Vec d |
          (∀ coordinate : Fin d, |point coordinate| ≤ (1 / 6 : ℝ)) ∧
            radialExcess point 1 = energy} := by
    ext point
    constructor
    · intro hpoint
      exact ⟨shell_coordinate_abs_le_sixth hpoint henergyUpper,
        shell_radialExcess_one hpoint⟩
    · rintro ⟨hcoordinates, henergy⟩
      constructor
      · intro coordinate
        have hcoordinateBounds := abs_le.mp (hcoordinates coordinate)
        constructor <;>
          linarith [hcoordinateBounds.1, hcoordinateBounds.2, Real.pi_gt_three]
      · have hexcess := radialExcess_eq_shifted_dispersion point 1
        rw [one_smul, henergy] at hexcess
        change dispersion point.ofLp = -2 * (d : ℝ) + energy
        linarith only [hexcess]
  rw [hshellSet]
  have hboxClosed :
      IsClosed {point : Vec d |
        ∀ coordinate : Fin d, |point coordinate| ≤ (1 / 6 : ℝ)} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun coordinate =>
      isClosed_le (by fun_prop) continuous_const
  have hcontinuous : Continuous (fun point : Vec d => radialExcess point 1) := by
    unfold radialExcess
    fun_prop
  exact hboxClosed.inter (isClosed_eq hcontinuous continuous_const)

/-- Between two nearby shells there is a map that is onto, moves the points by little, and has a
Lipschitz constant close to one. -/
private theorem shell_exists_local_surjective_transport_map
    {baseEnergy energy targetEnergy : ℝ}
    (hbasePositive : 0 < baseEnergy)
    (henergyWindow : energy ∈ Set.Icc baseEnergy (1 / 50 : ℝ))
    (htargetWindow : targetEnergy ∈ Set.Icc baseEnergy (1 / 50 : ℝ))
    (henergyGap : |targetEnergy - energy| ≤ baseEnergy / 8) :
    ∃ transport : Vec d → Vec d,
      Set.MapsTo transport
        (energyShell d (-2 * (d : ℝ) + energy))
        (energyShell d (-2 * (d : ℝ) + targetEnergy)) ∧
      Set.SurjOn transport
        (energyShell d (-2 * (d : ℝ) + energy))
        (energyShell d (-2 * (d : ℝ) + targetEnergy)) ∧
      (∀ point ∈ energyShell d (-2 * (d : ℝ) + energy),
        ‖transport point - point‖ ≤
          (2 / baseEnergy) * |targetEnergy - energy|) ∧
      ∀ point ∈ energyShell d (-2 * (d : ℝ) + energy),
      ∀ otherPoint ∈ energyShell d (-2 * (d : ℝ) + energy),
        ‖transport point - transport otherPoint‖ ≤
          (1 + (2 / baseEnergy + 12 * (d : ℝ) / baseEnergy ^ 2) *
            |targetEnergy - energy|) * ‖point - otherPoint‖ := by
  classical
  have hgapQuarter : |targetEnergy - energy| ≤ baseEnergy / 4 :=
    henergyGap.trans (by linarith)
  have hscales : ∀ point : Vec d, ∃ radialScale : ℝ,
      point ∈ energyShell d (-2 * (d : ℝ) + energy) →
        radialScale ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
          radialExcess point radialScale = targetEnergy := by
    intro point
    by_cases hpoint : point ∈ energyShell d (-2 * (d : ℝ) + energy)
    · obtain ⟨radialScale, hscale, hscaleEnergy, _⟩ :=
        shell_exists_radialScale hbasePositive hpoint
          henergyWindow.1 henergyWindow.2 hgapQuarter
      exact ⟨radialScale, fun _ => ⟨hscale, hscaleEnergy⟩⟩
    · exact ⟨1, fun hmembership => (hpoint hmembership).elim⟩
  choose radialScale hradialScale using hscales
  refine ⟨fun point => radialScale point • point, ?_, ?_, ?_, ?_⟩
  · intro point hpoint
    exact shell_scaled_mem_of_radialExcess_eq hpoint henergyWindow.2
      (hradialScale point hpoint).1 (hradialScale point hpoint).2
  · exact shell_local_radial_map_surjOn hbasePositive
      henergyWindow htargetWindow henergyGap radialScale
      (fun point hpoint => (hradialScale point hpoint).1)
      (fun point hpoint => (hradialScale point hpoint).2)
  · intro point hpoint
    have hscaleGap :=
      shell_radialScale_sub_one_le hbasePositive hpoint
        henergyWindow.1 henergyWindow.2
        (hradialScale point hpoint).1 (hradialScale point hpoint).2
    have hdisplacement :
        radialScale point • point - point = (radialScale point - 1) • point := by
      rw [sub_smul, one_smul]
    change ‖radialScale point • point - point‖ ≤
      (2 / baseEnergy) * |targetEnergy - energy|
    rw [hdisplacement, norm_smul, Real.norm_eq_abs]
    calc
      |radialScale point - 1| * ‖point‖ ≤ |radialScale point - 1| := by
        have hnorm : ‖point‖ ≤ (1 : ℝ) :=
          (shell_norm_le_sixth hpoint henergyWindow.2).trans (by norm_num)
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hnorm (abs_nonneg (radialScale point - 1))
      _ ≤ (2 / baseEnergy) * |targetEnergy - energy| := hscaleGap
  · intro point hpoint otherPoint hotherPoint
    exact shell_radial_transport_distortion hbasePositive hpoint hotherPoint
      henergyWindow.1 henergyWindow.2
      (hradialScale point hpoint).1 (hradialScale otherPoint hotherPoint).1
      (hradialScale point hpoint).2 (hradialScale otherPoint hotherPoint).2

set_option backward.isDefEq.respectTransparency false in
/-- A Lipschitz map on a set scales the `(d - 1)`-dimensional Euclidean Hausdorff measure
of images by at most the `(d - 1)`-th power of its Lipschitz constant. -/
private theorem euclideanHausdorffMeasure_image_le_of_norm_sub_le
    {subset : Set (Vec d)} {transport : Vec d → Vec d} {lipschitzBound : ℝ}
    (hlipschitzNonneg : 0 ≤ lipschitzBound)
    (hlipschitz : ∀ point ∈ subset, ∀ otherPoint ∈ subset,
      ‖transport point - transport otherPoint‖ ≤
        lipschitzBound * ‖point - otherPoint‖) :
    (μHE[d - 1] : Measure (Vec d)) (transport '' subset) ≤
      ENNReal.ofReal (lipschitzBound ^ (d - 1)) *
        (μHE[d - 1] : Measure (Vec d)) subset := by
  have hlip : LipschitzOnWith (Real.toNNReal lipschitzBound) transport subset := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro point hpoint otherPoint hotherPoint
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal lipschitzBound hlipschitzNonneg]
    exact hlipschitz point hpoint otherPoint hotherPoint
  have hraw :=
    hlip.hausdorffMeasure_image_le (d := ((d - 1 : ℕ) : ℝ)) (Nat.cast_nonneg (d - 1))
  have hrpowNat : ∀ (baseValue : ℝ≥0∞) (exponent : ℕ),
      baseValue ^ (exponent : ℝ) = baseValue ^ exponent := by
    intro baseValue exponent
    simp
  have hcoeGeneral : ∀ nonnegValue : NNReal,
      (nonnegValue : ℝ≥0∞) = ENNReal.ofReal (nonnegValue : ℝ) := by
    intro nonnegValue
    simp
  have hcoeEq :
      (Real.toNNReal lipschitzBound : ℝ≥0∞) = ENNReal.ofReal lipschitzBound := by
    have hinst := hcoeGeneral (Real.toNNReal lipschitzBound)
    rw [Real.coe_toNNReal lipschitzBound hlipschitzNonneg] at hinst
    exact hinst
  have hofRealPow : ∀ exponent : ℕ,
      ENNReal.ofReal (lipschitzBound ^ exponent) =
        ENNReal.ofReal lipschitzBound ^ exponent := by
    intro exponent
    induction exponent with
    | zero =>
      rw [pow_zero, pow_zero, ENNReal.ofReal_one]
    | succ previous ih =>
      rw [pow_succ, pow_succ, ENNReal.ofReal_mul (pow_nonneg hlipschitzNonneg previous), ih]
  have hhausdorff :
      (μH[((d - 1 : ℕ) : ℝ)] : Measure (Vec d)) (transport '' subset) ≤
        ENNReal.ofReal (lipschitzBound ^ (d - 1)) *
          (μH[((d - 1 : ℕ) : ℝ)] : Measure (Vec d)) subset := by
    rw [hrpowNat, hcoeEq, ← hofRealPow (d - 1)] at hraw
    exact hraw
  rw [Measure.euclideanHausdorffMeasure_def, ENNReal.smul_def]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [mul_left_comm (ENNReal.ofReal (lipschitzBound ^ (d - 1)))]
  exact mul_le_mul_of_nonneg_left hhausdorff zero_le

/-- If a map with the Lipschitz constant `K` takes one set onto another, the measure of a part of the second
set is at most `K^(d-1)` times the measure of its preimage in the first set. -/
private theorem measure_inter_le_of_surjOn_lipschitz
    {sourceSet targetSet targetSlice : Set (Vec d)}
    {transport : Vec d → Vec d} {lipschitzBound : ℝ}
    (hsurj : Set.SurjOn transport sourceSet targetSet)
    (hlipschitzNonneg : 0 ≤ lipschitzBound)
    (hlipschitz : ∀ point ∈ sourceSet, ∀ otherPoint ∈ sourceSet,
      ‖transport point - transport otherPoint‖ ≤
        lipschitzBound * ‖point - otherPoint‖) :
    (μHE[d - 1] : Measure (Vec d)) (targetSet ∩ targetSlice) ≤
      ENNReal.ofReal (lipschitzBound ^ (d - 1)) *
        (μHE[d - 1] : Measure (Vec d)) (sourceSet ∩ transport ⁻¹' targetSlice) := by
  have hsubset :
      targetSet ∩ targetSlice ⊆
        transport '' (sourceSet ∩ transport ⁻¹' targetSlice) := by
    intro targetPoint htargetPoint
    obtain ⟨sourcePoint, hsourcePoint, himage⟩ := hsurj htargetPoint.1
    refine ⟨sourcePoint, ⟨hsourcePoint, ?_⟩, himage⟩
    show transport sourcePoint ∈ targetSlice
    rw [himage]
    exact htargetPoint.2
  calc
    (μHE[d - 1] : Measure (Vec d)) (targetSet ∩ targetSlice) ≤
        (μHE[d - 1] : Measure (Vec d))
          (transport '' (sourceSet ∩ transport ⁻¹' targetSlice)) :=
      measure_mono hsubset
    _ ≤ ENNReal.ofReal (lipschitzBound ^ (d - 1)) *
          (μHE[d - 1] : Measure (Vec d))
            (sourceSet ∩ transport ⁻¹' targetSlice) :=
      euclideanHausdorffMeasure_image_le_of_norm_sub_le hlipschitzNonneg
        fun point hpoint otherPoint hotherPoint =>
          hlipschitz point hpoint.1 otherPoint hotherPoint.1

/-- A map with a Euclidean Lipschitz bound on a set is continuous on that set. -/
private theorem continuousOn_of_norm_sub_le
    {domain : Set (Vec d)} {transport : Vec d → Vec d} {lipschitzBound : ℝ}
    (hlipschitzNonneg : 0 ≤ lipschitzBound)
    (hlipschitz : ∀ point ∈ domain, ∀ otherPoint ∈ domain,
      ‖transport point - transport otherPoint‖ ≤
        lipschitzBound * ‖point - otherPoint‖) :
    ContinuousOn transport domain := by
  rw [Metric.continuousOn_iff]
  intro point hpoint epsilon hepsilon
  refine ⟨epsilon / (lipschitzBound + 1), by positivity, ?_⟩
  intro otherPoint hotherPoint hdistance
  rw [dist_eq_norm] at hdistance ⊢
  calc
    ‖transport otherPoint - transport point‖ ≤
        lipschitzBound * ‖otherPoint - point‖ :=
      hlipschitz otherPoint hotherPoint point hpoint
    _ ≤ (lipschitzBound + 1) * ‖otherPoint - point‖ := by
      nlinarith only [norm_nonneg (otherPoint - point)]
    _ < (lipschitzBound + 1) * (epsilon / (lipschitzBound + 1)) :=
      mul_lt_mul_of_pos_left hdistance (by positivity)
    _ = epsilon := mul_div_cancel₀ epsilon (by positivity)

/-- A real-valued function with a Lipschitz bound on a set is continuous on that set. -/
private theorem continuousOn_real_of_abs_sub_le
    {domain : Set (Vec d)} {weight : Vec d → ℝ} {lipschitzBound : ℝ}
    (hlipschitzNonneg : 0 ≤ lipschitzBound)
    (hlipschitz : ∀ point ∈ domain, ∀ otherPoint ∈ domain,
      |weight point - weight otherPoint| ≤
        lipschitzBound * ‖point - otherPoint‖) :
    ContinuousOn weight domain := by
  rw [Metric.continuousOn_iff]
  intro point hpoint epsilon hepsilon
  refine ⟨epsilon / (lipschitzBound + 1), by positivity, ?_⟩
  intro otherPoint hotherPoint hdistance
  rw [dist_eq_norm] at hdistance
  rw [Real.dist_eq]
  calc
    |weight otherPoint - weight point| ≤
        lipschitzBound * ‖otherPoint - point‖ :=
      hlipschitz otherPoint hotherPoint point hpoint
    _ ≤ (lipschitzBound + 1) * ‖otherPoint - point‖ := by
      nlinarith only [norm_nonneg (otherPoint - point)]
    _ < (lipschitzBound + 1) * (epsilon / (lipschitzBound + 1)) :=
      mul_lt_mul_of_pos_left hdistance (by positivity)
    _ = epsilon := mul_div_cancel₀ epsilon (by positivity)

/-- Extending a function that is continuous on a closed set by zero gives a measurable map. -/
private theorem measurable_indicator_of_continuousOn_isClosed
    {domainType codomainType : Type*}
    [TopologicalSpace domainType] [MeasurableSpace domainType]
    [OpensMeasurableSpace domainType]
    [TopologicalSpace codomainType] [MeasurableSpace codomainType]
    [BorelSpace codomainType] [Zero codomainType]
    {closedSet : Set domainType} (hclosed : IsClosed closedSet)
    {func : domainType → codomainType} (hcont : ContinuousOn func closedSet) :
    Measurable (closedSet.indicator func) := by
  refine measurable_of_isClosed fun targetClosed htargetClosed => ?_
  have hrestrictCont : Continuous (closedSet.restrict func) :=
    continuousOn_iff_continuous_restrict.mp hcont
  have hsubClosed : IsClosed ((closedSet.restrict func) ⁻¹' targetClosed) :=
    htargetClosed.preimage hrestrictCont
  obtain ⟨ambientClosed, hambientClosed, hambientEq⟩ :=
    (isClosed_induced_iff (f := (Subtype.val : closedSet → domainType))).mp hsubClosed
  have hinterEq : closedSet ∩ func ⁻¹' targetClosed = closedSet ∩ ambientClosed := by
    ext point
    constructor
    · rintro ⟨hpointClosed, hpointTarget⟩
      have hmemSub : (⟨point, hpointClosed⟩ : closedSet) ∈
          (closedSet.restrict func) ⁻¹' targetClosed := hpointTarget
      rw [← hambientEq] at hmemSub
      exact ⟨hpointClosed, hmemSub⟩
    · rintro ⟨hpointClosed, hpointAmbient⟩
      have hmemSub : (⟨point, hpointClosed⟩ : closedSet) ∈
          Subtype.val ⁻¹' ambientClosed := hpointAmbient
      rw [hambientEq] at hmemSub
      exact ⟨hpointClosed, hmemSub⟩
  have hinterMeasurable : MeasurableSet (closedSet ∩ func ⁻¹' targetClosed) := by
    rw [hinterEq]
    exact (hclosed.inter hambientClosed).measurableSet
  by_cases hzero : (0 : codomainType) ∈ targetClosed
  · have hpreimage :
        (closedSet.indicator func) ⁻¹' targetClosed =
          (closedSet ∩ func ⁻¹' targetClosed) ∪ closedSetᶜ := by
      ext point
      by_cases hpoint : point ∈ closedSet
      · simp [Set.indicator, hpoint]
      · simp [Set.indicator, hpoint, hzero]
    rw [hpreimage]
    exact hinterMeasurable.union hclosed.measurableSet.compl
  · have hpreimage :
        (closedSet.indicator func) ⁻¹' targetClosed =
          closedSet ∩ func ⁻¹' targetClosed := by
      ext point
      by_cases hpoint : point ∈ closedSet
      · simp [Set.indicator, hpoint]
      · simp [Set.indicator, hpoint, hzero]
    rw [hpreimage]
    exact hinterMeasurable

/-- If a map with the Lipschitz constant `K` takes one shell onto another, the integral of a nonnegative
Lipschitz weight over the second shell is at most `K^(d-1)` times the integral over the first shell of the
weight at the moved points. -/
private theorem shell_lintegral_local_le
    {energy targetEnergy bound lipschitzBound : ℝ}
    {transport : Vec d → Vec d}
    (henergyUpper : energy ≤ (1 / 50 : ℝ))
    (htargetUpper : targetEnergy ≤ (1 / 50 : ℝ))
    (hboundNonnegative : 0 ≤ bound)
    (hlipschitzNonneg : 0 ≤ lipschitzBound)
    (hmaps : Set.MapsTo transport
      (energyShell d (-2 * (d : ℝ) + energy))
      (energyShell d (-2 * (d : ℝ) + targetEnergy)))
    (hsurj : Set.SurjOn transport
      (energyShell d (-2 * (d : ℝ) + energy))
      (energyShell d (-2 * (d : ℝ) + targetEnergy)))
    (hlipschitz : ∀ point ∈ energyShell d (-2 * (d : ℝ) + energy),
      ∀ otherPoint ∈ energyShell d (-2 * (d : ℝ) + energy),
        ‖transport point - transport otherPoint‖ ≤
          lipschitzBound * ‖point - otherPoint‖)
    {weight : Vec d → ℝ}
    (hweightLipschitz : ∀ point otherPoint : Vec d,
      (∀ coordinate, |point coordinate| ≤ 1 / 4) →
      (∀ coordinate, |otherPoint coordinate| ≤ 1 / 4) →
      |weight point - weight otherPoint| ≤ bound * ‖point - otherPoint‖) :
    ∫⁻ point in energyShell d (-2 * (d : ℝ) + targetEnergy),
        ENNReal.ofReal (weight point) ∂μHE[d - 1] ≤
      ENNReal.ofReal (lipschitzBound ^ (d - 1)) *
        ∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
          ENNReal.ofReal (weight (transport point)) ∂μHE[d - 1] := by
  let sourceShell : Set (Vec d) := energyShell d (-2 * (d : ℝ) + energy)
  let targetShell : Set (Vec d) := energyShell d (-2 * (d : ℝ) + targetEnergy)
  let coordinateBox : Set (Vec d) :=
    {point : Vec d | ∀ coordinate : Fin d, |point coordinate| ≤ (1 / 4 : ℝ)}
  have hsourceClosed : IsClosed sourceShell :=
    shell_isClosed_low_energy energy henergyUpper
  have htargetClosed : IsClosed targetShell :=
    shell_isClosed_low_energy targetEnergy htargetUpper
  have hboxClosed : IsClosed coordinateBox := by
    change IsClosed {point : Vec d |
      ∀ coordinate : Fin d, |point coordinate| ≤ (1 / 4 : ℝ)}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun coordinate =>
      isClosed_le (by fun_prop) continuous_const
  have hsourceInBox : ∀ point ∈ sourceShell, point ∈ coordinateBox := by
    intro point hpoint coordinate
    exact (shell_coordinate_abs_le_sixth hpoint henergyUpper coordinate).trans
      (by norm_num)
  have htargetInBox : ∀ point ∈ targetShell, point ∈ coordinateBox := by
    intro point hpoint coordinate
    exact (shell_coordinate_abs_le_sixth hpoint htargetUpper coordinate).trans
      (by norm_num)
  let measurableTransport : Vec d → Vec d := sourceShell.indicator transport
  have htransportCont : ContinuousOn transport sourceShell :=
    continuousOn_of_norm_sub_le hlipschitzNonneg hlipschitz
  have htransportMeasurable : Measurable measurableTransport :=
    measurable_indicator_of_continuousOn_isClosed hsourceClosed htransportCont
  let clippedWeight : Vec d → ℝ≥0∞ :=
    coordinateBox.indicator fun point => ENNReal.ofReal (weight point)
  have hweightCont : ContinuousOn weight coordinateBox :=
    continuousOn_real_of_abs_sub_le hboundNonnegative
      fun point hpoint otherPoint hotherPoint =>
        hweightLipschitz point otherPoint hpoint hotherPoint
  have hclippedMeasurable : Measurable clippedWeight :=
    measurable_indicator_of_continuousOn_isClosed hboxClosed
      (ENNReal.continuous_ofReal.comp_continuousOn hweightCont)
  have hmeasureLe :
      ((μHE[d - 1] : Measure (Vec d)).restrict targetShell) ≤
        ENNReal.ofReal (lipschitzBound ^ (d - 1)) •
          (((μHE[d - 1] : Measure (Vec d)).restrict sourceShell).map
            measurableTransport) := by
    rw [Measure.le_iff]
    intro targetSlice htargetSlice
    rw [Measure.restrict_apply htargetSlice, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply htransportMeasurable htargetSlice,
      Measure.restrict_apply (htransportMeasurable htargetSlice)]
    have hpreimageEq :
        measurableTransport ⁻¹' targetSlice ∩ sourceShell =
          sourceShell ∩ transport ⁻¹' targetSlice := by
      ext point
      constructor
      · rintro ⟨hmem, hpoint⟩
        refine ⟨hpoint, ?_⟩
        simpa [measurableTransport, Set.indicator_of_mem hpoint] using hmem
      · rintro ⟨hpoint, hmem⟩
        refine ⟨?_, hpoint⟩
        simpa [measurableTransport, Set.indicator_of_mem hpoint] using hmem
    rw [Set.inter_comm targetSlice targetShell, hpreimageEq]
    exact measure_inter_le_of_surjOn_lipschitz hsurj hlipschitzNonneg hlipschitz
  have htargetEq :
      ∫⁻ point in targetShell, ENNReal.ofReal (weight point) ∂μHE[d - 1] =
        ∫⁻ point in targetShell, clippedWeight point ∂μHE[d - 1] := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem htargetClosed.measurableSet] with point hpoint
    dsimp only [clippedWeight]
    exact (Set.indicator_of_mem (htargetInBox point hpoint)
      (fun currentPoint => ENNReal.ofReal (weight currentPoint))).symm
  have hsourceEq :
      ∫⁻ point in sourceShell, clippedWeight (measurableTransport point) ∂μHE[d - 1] =
        ∫⁻ point in sourceShell,
          ENNReal.ofReal (weight (transport point)) ∂μHE[d - 1] := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hsourceClosed.measurableSet] with point hpoint
    have hmEq : measurableTransport point = transport point :=
      Set.indicator_of_mem hpoint transport
    rw [hmEq]
    dsimp only [clippedWeight]
    exact Set.indicator_of_mem (htargetInBox (transport point) (hmaps hpoint))
      (fun currentPoint => ENNReal.ofReal (weight currentPoint))
  calc
    ∫⁻ point in targetShell, ENNReal.ofReal (weight point) ∂μHE[d - 1] =
        ∫⁻ point in targetShell, clippedWeight point ∂μHE[d - 1] := htargetEq
    _ ≤ ∫⁻ point, clippedWeight point ∂(ENNReal.ofReal (lipschitzBound ^ (d - 1)) •
          (((μHE[d - 1] : Measure (Vec d)).restrict sourceShell).map
            measurableTransport)) :=
      lintegral_mono' hmeasureLe le_rfl
    _ = ENNReal.ofReal (lipschitzBound ^ (d - 1)) *
          ∫⁻ point, clippedWeight point ∂(((μHE[d - 1] : Measure (Vec d)).restrict
            sourceShell).map measurableTransport) := by
      rw [lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal (lipschitzBound ^ (d - 1)) *
          ∫⁻ point in sourceShell,
            clippedWeight (measurableTransport point) ∂μHE[d - 1] := by
      rw [lintegral_map hclippedMeasurable htransportMeasurable]
    _ = ENNReal.ofReal (lipschitzBound ^ (d - 1)) *
          ∫⁻ point in sourceShell,
            ENNReal.ofReal (weight (transport point)) ∂μHE[d - 1] := by
      rw [hsourceEq]

/-- For `0 ≤ x ≤ x₀` there is a linear upper bound for `(1 + x)^n`. -/
private theorem one_add_pow_le_one_add_mul
    (increment maxIncrement : ℝ) (exponent : ℕ)
    (hincrementNonneg : 0 ≤ increment)
    (hincrementLe : increment ≤ maxIncrement) :
    (1 + increment) ^ exponent ≤
      1 + (exponent : ℝ) * (1 + maxIncrement) ^ exponent * increment := by
  have hmaxNonneg : 0 ≤ maxIncrement := hincrementNonneg.trans hincrementLe
  have honePlusMax : (1 : ℝ) ≤ 1 + maxIncrement := by linarith
  induction exponent with
  | zero =>
    simp
  | succ previous ih =>
    have hpowLe : (1 + increment) ^ previous ≤ (1 + maxIncrement) ^ previous :=
      pow_le_pow_left₀ (by linarith) (by linarith) previous
    have hpowMono :
        (1 + maxIncrement) ^ previous ≤ (1 + maxIncrement) ^ (previous + 1) := by
      rw [pow_succ]
      have hpowNonneg : 0 ≤ (1 + maxIncrement) ^ previous := by positivity
      nlinarith only [honePlusMax, hpowNonneg]
    have htermOne :
        (1 + increment) ^ previous * increment ≤
          (1 + maxIncrement) ^ previous * increment :=
      mul_le_mul_of_nonneg_right hpowLe hincrementNonneg
    have htermTwo :
        ((previous : ℝ) + 1) * (1 + maxIncrement) ^ previous * increment ≤
          ((previous : ℝ) + 1) * (1 + maxIncrement) ^ (previous + 1) * increment := by
      have hfactorNonneg : 0 ≤ ((previous : ℝ) + 1) * increment := by positivity
      nlinarith only [hpowMono, hfactorNonneg]
    calc
      (1 + increment) ^ (previous + 1) =
          (1 + increment) ^ previous + (1 + increment) ^ previous * increment := by
        rw [pow_succ]
        ring
      _ ≤ (1 + (previous : ℝ) * (1 + maxIncrement) ^ previous * increment) +
            (1 + maxIncrement) ^ previous * increment :=
        add_le_add ih htermOne
      _ = 1 + ((previous : ℝ) + 1) * (1 + maxIncrement) ^ previous * increment := by
        ring
      _ ≤ 1 + ((previous : ℝ) + 1) * (1 + maxIncrement) ^ (previous + 1) * increment :=
        add_le_add le_rfl htermTwo
      _ = 1 + ((previous + 1 : ℕ) : ℝ) * (1 + maxIncrement) ^ (previous + 1) *
            increment := by
        push_cast
        ring

/-- The comparison of the surface integrals of a Lipschitz weight over two shells whose energies
differ by at most `baseEnergy / 8`. -/
private theorem shell_compare_local
    (baseEnergy bound : ℝ)
    (hbasePositive : 0 < baseEnergy)
    (hboundNonnegative : 0 ≤ bound) :
    ∃ localConstant : ℝ, 0 < localConstant ∧
      ∀ energy ∈ Set.Icc baseEnergy (1 / 50 : ℝ),
      ∀ targetEnergy ∈ Set.Icc baseEnergy (1 / 50 : ℝ),
      |targetEnergy - energy| ≤ baseEnergy / 8 →
      ∀ weight : Vec d → ℝ,
        (∀ point, 0 ≤ weight point) →
        (∀ point otherPoint : Vec d,
          (∀ coordinate, |point coordinate| ≤ 1 / 4) →
          (∀ coordinate, |otherPoint coordinate| ≤ 1 / 4) →
          |weight point - weight otherPoint| ≤ bound * ‖point - otherPoint‖) →
        ∫⁻ point in energyShell d (-2 * (d : ℝ) + targetEnergy),
            ENNReal.ofReal (weight point) ∂μHE[d - 1] ≤
          ENNReal.ofReal (1 + localConstant * |energy - targetEnergy|) *
              ∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
                ENNReal.ofReal (weight point) ∂μHE[d - 1] +
            ENNReal.ofReal (localConstant * |energy - targetEnergy|) *
              (μHE[d - 1] : Measure (Vec d))
                (energyShell d (-2 * (d : ℝ) + energy)) := by
  let distortionRate : ℝ := 2 / baseEnergy + 12 * (d : ℝ) / baseEnergy ^ 2
  have hdistortionPositive : 0 < distortionRate := by
    dsimp only [distortionRate]
    positivity
  let maxIncrement : ℝ := distortionRate * (baseEnergy / 8)
  have hmaxIncrementNonneg : 0 ≤ maxIncrement := by
    dsimp only [maxIncrement]
    positivity
  let maxPower : ℝ := (1 + maxIncrement) ^ (d - 1)
  have hmaxPowerNonneg : 0 ≤ maxPower := by
    dsimp only [maxPower]
    positivity
  let powerSlope : ℝ := ((d - 1 : ℕ) : ℝ) * maxPower * distortionRate
  let shiftSlope : ℝ := maxPower * (bound * (2 / baseEnergy))
  let localConstant : ℝ := max 1 (max powerSlope shiftSlope)
  refine ⟨localConstant, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro energy henergy targetEnergy htargetEnergy hgap weight
    hweightNonnegative hweightLipschitz
  obtain ⟨transport, hmaps, hsurj, hdisplacement, hlipschitz⟩ :=
    shell_exists_local_surjective_transport_map hbasePositive
      henergy htargetEnergy hgap
  let lipschitzBound : ℝ := 1 + distortionRate * |targetEnergy - energy|
  have hlipschitzNonneg : 0 ≤ lipschitzBound := by
    dsimp only [lipschitzBound]
    positivity
  have hlintegral :=
    shell_lintegral_local_le henergy.2 htargetEnergy.2
      hboundNonnegative hlipschitzNonneg hmaps hsurj hlipschitz hweightLipschitz
  let shiftAmount : ℝ := bound * (2 / baseEnergy) * |targetEnergy - energy|
  have hshiftNonneg : 0 ≤ shiftAmount := by
    dsimp only [shiftAmount]
    positivity
  have hpointwise :
      ∀ point ∈ energyShell d (-2 * (d : ℝ) + energy),
        ENNReal.ofReal (weight (transport point)) ≤
          ENNReal.ofReal (weight point) + ENNReal.ofReal shiftAmount := by
    intro point hpoint
    have hpointBox : ∀ coordinate : Fin d, |point coordinate| ≤ (1 / 4 : ℝ) :=
      fun coordinate =>
        (shell_coordinate_abs_le_sixth hpoint henergy.2 coordinate).trans
          (by norm_num)
    have himageBox :
        ∀ coordinate : Fin d, |transport point coordinate| ≤ (1 / 4 : ℝ) :=
      fun coordinate =>
        (shell_coordinate_abs_le_sixth (hmaps hpoint) htargetEnergy.2 coordinate).trans
          (by norm_num)
    have hdiff :=
      hweightLipschitz (transport point) point himageBox hpointBox
    have hupperReal : weight (transport point) ≤ weight point + shiftAmount := by
      have habs := (le_abs_self (weight (transport point) - weight point)).trans hdiff
      have hmove :=
        mul_le_mul_of_nonneg_left (hdisplacement point hpoint) hboundNonnegative
      dsimp only [shiftAmount]
      linarith
    calc
      ENNReal.ofReal (weight (transport point)) ≤
          ENNReal.ofReal (weight point + shiftAmount) :=
        ENNReal.ofReal_le_ofReal hupperReal
      _ = ENNReal.ofReal (weight point) + ENNReal.ofReal shiftAmount :=
        ENNReal.ofReal_add (hweightNonnegative point) hshiftNonneg
  have hsourceMeasurable :
      MeasurableSet (energyShell d (-2 * (d : ℝ) + energy)) :=
    (shell_isClosed_low_energy energy henergy.2).measurableSet
  have hshiftedIntegral :
      ∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
          ENNReal.ofReal (weight (transport point)) ∂μHE[d - 1] ≤
        ∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
          ENNReal.ofReal (weight point) ∂μHE[d - 1] +
        ENNReal.ofReal shiftAmount *
          (μHE[d - 1] : Measure (Vec d))
            (energyShell d (-2 * (d : ℝ) + energy)) := by
    calc
      ∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
          ENNReal.ofReal (weight (transport point)) ∂μHE[d - 1] ≤
          ∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
            (ENNReal.ofReal (weight point) + ENNReal.ofReal shiftAmount) ∂μHE[d - 1] :=
        lintegral_mono_ae ((ae_restrict_mem hsourceMeasurable).mono hpointwise)
      _ = (∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
            ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
          ∫⁻ _point in energyShell d (-2 * (d : ℝ) + energy),
            ENNReal.ofReal shiftAmount ∂μHE[d - 1] :=
        lintegral_add_right _ measurable_const
      _ = (∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
            ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
          ENNReal.ofReal shiftAmount *
            (μHE[d - 1] : Measure (Vec d))
              (energyShell d (-2 * (d : ℝ) + energy)) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
  have hincrementLe :
      distortionRate * |targetEnergy - energy| ≤ maxIncrement :=
    mul_le_mul_of_nonneg_left hgap hdistortionPositive.le
  have hpowerUpper :
      lipschitzBound ^ (d - 1) ≤
        1 + localConstant * |energy - targetEnergy| := by
    have hbernoulli :=
      one_add_pow_le_one_add_mul (distortionRate * |targetEnergy - energy|)
        maxIncrement (d - 1) (by positivity) hincrementLe
    have hslopeLe : powerSlope ≤ localConstant :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hgapComm : |targetEnergy - energy| = |energy - targetEnergy| :=
      abs_sub_comm targetEnergy energy
    calc
      lipschitzBound ^ (d - 1) ≤
          1 + ((d - 1 : ℕ) : ℝ) * maxPower *
            (distortionRate * |targetEnergy - energy|) := hbernoulli
      _ = 1 + powerSlope * |energy - targetEnergy| := by
        rw [hgapComm]
        dsimp only [powerSlope]
        ring
      _ ≤ 1 + localConstant * |energy - targetEnergy| := by
        have hmul :=
          mul_le_mul_of_nonneg_right hslopeLe (abs_nonneg (energy - targetEnergy))
        linarith
  have hpowerBound : lipschitzBound ^ (d - 1) ≤ maxPower :=
    pow_le_pow_left₀ hlipschitzNonneg (by dsimp only [lipschitzBound]; linarith) (d - 1)
  have hareaUpper :
      lipschitzBound ^ (d - 1) * shiftAmount ≤
        localConstant * |energy - targetEnergy| := by
    have hshiftSlopeLe : shiftSlope ≤ localConstant :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hgapComm : |targetEnergy - energy| = |energy - targetEnergy| :=
      abs_sub_comm targetEnergy energy
    calc
      lipschitzBound ^ (d - 1) * shiftAmount ≤ maxPower * shiftAmount :=
        mul_le_mul_of_nonneg_right hpowerBound hshiftNonneg
      _ = shiftSlope * |energy - targetEnergy| := by
        dsimp only [shiftSlope, shiftAmount]
        rw [hgapComm]
        ring
      _ ≤ localConstant * |energy - targetEnergy| :=
        mul_le_mul_of_nonneg_right hshiftSlopeLe
          (abs_nonneg (energy - targetEnergy))
  calc
    ∫⁻ point in energyShell d (-2 * (d : ℝ) + targetEnergy),
        ENNReal.ofReal (weight point) ∂μHE[d - 1] ≤
        ENNReal.ofReal (lipschitzBound ^ (d - 1)) *
          ∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
            ENNReal.ofReal (weight (transport point)) ∂μHE[d - 1] := hlintegral
    _ ≤ ENNReal.ofReal (lipschitzBound ^ (d - 1)) *
          ((∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
              ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
            ENNReal.ofReal shiftAmount *
              (μHE[d - 1] : Measure (Vec d))
                (energyShell d (-2 * (d : ℝ) + energy))) :=
      mul_le_mul_of_nonneg_left hshiftedIntegral zero_le
    _ = ENNReal.ofReal (lipschitzBound ^ (d - 1)) *
          (∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
              ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
        ENNReal.ofReal (lipschitzBound ^ (d - 1) * shiftAmount) *
          (μHE[d - 1] : Measure (Vec d))
            (energyShell d (-2 * (d : ℝ) + energy)) := by
      rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hlipschitzNonneg _)]
    _ ≤ ENNReal.ofReal (1 + localConstant * |energy - targetEnergy|) *
          (∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
              ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
        ENNReal.ofReal (localConstant * |energy - targetEnergy|) *
          (μHE[d - 1] : Measure (Vec d))
            (energyShell d (-2 * (d : ℝ) + energy)) :=
      add_le_add
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpowerUpper) zero_le)
        (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hareaUpper) zero_le)

/-- The comparison of the surface integrals of a bounded Lipschitz weight over two different
shells. -/
private theorem shell_compare_off_diagonal
    (hd : 2 ≤ d) (baseEnergy bound : ℝ)
    (hbasePositive : 0 < baseEnergy) (hbaseUpper : baseEnergy < 1 / 50)
    (hboundNonnegative : 0 ≤ bound) :
    ∃ comparisonConstant : ℝ, 0 < comparisonConstant ∧
      ∀ energy ∈ Set.Icc baseEnergy (1 / 50 : ℝ),
      ∀ targetEnergy ∈ Set.Icc baseEnergy (1 / 50 : ℝ),
      energy ≠ targetEnergy →
      ∀ weight : Vec d → ℝ,
        (∀ point, 0 ≤ weight point) →
        (∀ point : Vec d, (∀ coordinate, |point coordinate| ≤ 1 / 4) →
          weight point ≤ bound) →
        (∀ point otherPoint : Vec d,
          (∀ coordinate, |point coordinate| ≤ 1 / 4) →
          (∀ coordinate, |otherPoint coordinate| ≤ 1 / 4) →
          |weight point - weight otherPoint| ≤ bound * ‖point - otherPoint‖) →
        ∫⁻ point in energyShell d (-2 * (d : ℝ) + targetEnergy),
            ENNReal.ofReal (weight point) ∂μHE[d - 1] ≤
          ENNReal.ofReal (1 + comparisonConstant * |energy - targetEnergy|) *
              ∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
                ENNReal.ofReal (weight point) ∂μHE[d - 1] +
            ENNReal.ofReal (comparisonConstant * |energy - targetEnergy|) *
              (μHE[d - 1] : Measure (Vec d))
                (energyShell d (-2 * (d : ℝ) + energy)) := by
  obtain ⟨localConstant, hlocalPositive, hlocalCompare⟩ :=
    shell_compare_local (d := d) baseEnergy bound hbasePositive hboundNonnegative
  let stepFactor : ℝ := 1 + localConstant * (baseEnergy / 8)
  have hstepFactorPos : 0 < stepFactor := by
    dsimp only [stepFactor]
    positivity
  let growthFactor : ℝ := 3 * stepFactor
  have hgrowthFactorNonneg : 0 ≤ growthFactor := by
    dsimp only [growthFactor]
    positivity
  have hstepCombined :
      ∀ firstEnergy ∈ Set.Icc baseEnergy (1 / 50 : ℝ),
      ∀ secondEnergy ∈ Set.Icc baseEnergy (1 / 50 : ℝ),
      |secondEnergy - firstEnergy| ≤ baseEnergy / 8 →
      ∀ weight : Vec d → ℝ,
        (∀ point, 0 ≤ weight point) →
        (∀ point otherPoint : Vec d,
          (∀ coordinate, |point coordinate| ≤ 1 / 4) →
          (∀ coordinate, |otherPoint coordinate| ≤ 1 / 4) →
          |weight point - weight otherPoint| ≤ bound * ‖point - otherPoint‖) →
        (∫⁻ point in energyShell d (-2 * (d : ℝ) + secondEnergy),
            ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
          (μHE[d - 1] : Measure (Vec d))
            (energyShell d (-2 * (d : ℝ) + secondEnergy)) ≤
        ENNReal.ofReal growthFactor *
          ((∫⁻ point in energyShell d (-2 * (d : ℝ) + firstEnergy),
              ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
            (μHE[d - 1] : Measure (Vec d))
              (energyShell d (-2 * (d : ℝ) + firstEnergy))) := by
    intro firstEnergy hfirst secondEnergy hsecond hstepGap weight
      hweightNonnegative hweightLipschitz
    have hweightStep :=
      hlocalCompare firstEnergy hfirst secondEnergy hsecond hstepGap weight
        hweightNonnegative hweightLipschitz
    have hareaStep :=
      hlocalCompare firstEnergy hfirst secondEnergy hsecond hstepGap
        (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
        (fun point otherPoint _ _ => by
          rw [sub_self, abs_zero]
          exact mul_nonneg hboundNonnegative (norm_nonneg (point - otherPoint)))
    simp only [ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply_univ] at hareaStep
    have hfirstGapLe : |firstEnergy - secondEnergy| ≤ baseEnergy / 8 := by
      rw [abs_sub_comm]
      exact hstepGap
    have hfactorOne :
        1 + localConstant * |firstEnergy - secondEnergy| ≤ stepFactor := by
      have hmul := mul_le_mul_of_nonneg_left hfirstGapLe hlocalPositive.le
      dsimp only [stepFactor]
      linarith
    have hfactorTwo :
        localConstant * |firstEnergy - secondEnergy| ≤ stepFactor := by
      linarith only [hfactorOne]
    have hweightBoundStep :
        ∫⁻ point in energyShell d (-2 * (d : ℝ) + secondEnergy),
            ENNReal.ofReal (weight point) ∂μHE[d - 1] ≤
          ENNReal.ofReal stepFactor *
            ((∫⁻ point in energyShell d (-2 * (d : ℝ) + firstEnergy),
                ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
              (μHE[d - 1] : Measure (Vec d))
                (energyShell d (-2 * (d : ℝ) + firstEnergy))) := by
      calc
        ∫⁻ point in energyShell d (-2 * (d : ℝ) + secondEnergy),
            ENNReal.ofReal (weight point) ∂μHE[d - 1] ≤
            ENNReal.ofReal stepFactor *
                ∫⁻ point in energyShell d (-2 * (d : ℝ) + firstEnergy),
                  ENNReal.ofReal (weight point) ∂μHE[d - 1] +
              ENNReal.ofReal stepFactor *
                (μHE[d - 1] : Measure (Vec d))
                  (energyShell d (-2 * (d : ℝ) + firstEnergy)) :=
          hweightStep.trans
            (add_le_add
              (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfactorOne) zero_le)
              (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfactorTwo) zero_le))
        _ = ENNReal.ofReal stepFactor *
              ((∫⁻ point in energyShell d (-2 * (d : ℝ) + firstEnergy),
                  ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
                (μHE[d - 1] : Measure (Vec d))
                  (energyShell d (-2 * (d : ℝ) + firstEnergy))) :=
          (mul_add _ _ _).symm
    have hareaBoundStep :
        (μHE[d - 1] : Measure (Vec d)) (energyShell d (-2 * (d : ℝ) + secondEnergy)) ≤
          ENNReal.ofReal (2 * stepFactor) *
            ((∫⁻ point in energyShell d (-2 * (d : ℝ) + firstEnergy),
                ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
              (μHE[d - 1] : Measure (Vec d))
                (energyShell d (-2 * (d : ℝ) + firstEnergy))) := by
      calc
        (μHE[d - 1] : Measure (Vec d)) (energyShell d (-2 * (d : ℝ) + secondEnergy)) ≤
            ENNReal.ofReal stepFactor *
                (μHE[d - 1] : Measure (Vec d))
                  (energyShell d (-2 * (d : ℝ) + firstEnergy)) +
              ENNReal.ofReal stepFactor *
                (μHE[d - 1] : Measure (Vec d))
                  (energyShell d (-2 * (d : ℝ) + firstEnergy)) :=
          hareaStep.trans
            (add_le_add
              (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfactorOne) zero_le)
              (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfactorTwo) zero_le))
        _ = (ENNReal.ofReal stepFactor + ENNReal.ofReal stepFactor) *
              (μHE[d - 1] : Measure (Vec d))
                (energyShell d (-2 * (d : ℝ) + firstEnergy)) :=
          (add_mul _ _ _).symm
        _ = ENNReal.ofReal (2 * stepFactor) *
              (μHE[d - 1] : Measure (Vec d))
                (energyShell d (-2 * (d : ℝ) + firstEnergy)) := by
          rw [← ENNReal.ofReal_add hstepFactorPos.le hstepFactorPos.le, two_mul]
        _ ≤ ENNReal.ofReal (2 * stepFactor) *
              ((∫⁻ point in energyShell d (-2 * (d : ℝ) + firstEnergy),
                  ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
                (μHE[d - 1] : Measure (Vec d))
                  (energyShell d (-2 * (d : ℝ) + firstEnergy))) :=
          mul_le_mul_of_nonneg_left le_add_self zero_le
    calc
      (∫⁻ point in energyShell d (-2 * (d : ℝ) + secondEnergy),
          ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
        (μHE[d - 1] : Measure (Vec d))
          (energyShell d (-2 * (d : ℝ) + secondEnergy)) ≤
          ENNReal.ofReal stepFactor *
              ((∫⁻ point in energyShell d (-2 * (d : ℝ) + firstEnergy),
                  ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
                (μHE[d - 1] : Measure (Vec d))
                  (energyShell d (-2 * (d : ℝ) + firstEnergy))) +
            ENNReal.ofReal (2 * stepFactor) *
              ((∫⁻ point in energyShell d (-2 * (d : ℝ) + firstEnergy),
                  ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
                (μHE[d - 1] : Measure (Vec d))
                  (energyShell d (-2 * (d : ℝ) + firstEnergy))) :=
        add_le_add hweightBoundStep hareaBoundStep
      _ = (ENNReal.ofReal stepFactor + ENNReal.ofReal (2 * stepFactor)) *
            ((∫⁻ point in energyShell d (-2 * (d : ℝ) + firstEnergy),
                ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
              (μHE[d - 1] : Measure (Vec d))
                (energyShell d (-2 * (d : ℝ) + firstEnergy))) :=
        (add_mul _ _ _).symm
      _ = ENNReal.ofReal growthFactor *
            ((∫⁻ point in energyShell d (-2 * (d : ℝ) + firstEnergy),
                ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
              (μHE[d - 1] : Measure (Vec d))
                (energyShell d (-2 * (d : ℝ) + firstEnergy))) := by
        rw [← ENNReal.ofReal_add hstepFactorPos.le (by positivity : 0 ≤ 2 * stepFactor)]
        congr 2
        dsimp only [growthFactor]
        ring
  obtain ⟨rawSteps, hrawSteps⟩ := exists_nat_gt (8 / (50 * baseEnergy))
  let totalSteps : ℕ := rawSteps + 1
  have htotalStepsPos : (0 : ℝ) < (totalSteps : ℝ) := by
    dsimp only [totalSteps]
    positivity
  have hstepsLower : 8 / (50 * baseEnergy) ≤ (totalSteps : ℝ) := by
    dsimp only [totalSteps]
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  let comparisonConstant : ℝ :=
    max localConstant (growthFactor ^ totalSteps * (8 / baseEnergy))
  have hcomparisonPositive : 0 < comparisonConstant :=
    lt_of_lt_of_le hlocalPositive (le_max_left _ _)
  refine ⟨comparisonConstant, hcomparisonPositive, ?_⟩
  intro energy henergy targetEnergy htargetEnergy _hdistinct weight
    hweightNonnegative _hweightBound hweightLipschitz
  by_cases hsmallGap : |targetEnergy - energy| ≤ baseEnergy / 8
  · have hlocal :=
      hlocalCompare energy henergy targetEnergy htargetEnergy hsmallGap weight
        hweightNonnegative hweightLipschitz
    have hconstLe : localConstant ≤ comparisonConstant := le_max_left _ _
    have hmulLe :
        localConstant * |energy - targetEnergy| ≤
          comparisonConstant * |energy - targetEnergy| :=
      mul_le_mul_of_nonneg_right hconstLe (abs_nonneg (energy - targetEnergy))
    exact hlocal.trans
      (add_le_add
        (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (by linarith only [hmulLe])) zero_le)
        (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal hmulLe) zero_le))
  · let stepEnergy : ℕ → ℝ := fun stepIndex =>
      energy + ((stepIndex : ℝ) / (totalSteps : ℝ)) * (targetEnergy - energy)
    have hstepMem : ∀ stepIndex : ℕ, stepIndex ≤ totalSteps →
        stepEnergy stepIndex ∈ Set.Icc baseEnergy (1 / 50 : ℝ) := by
      intro stepIndex hstepLe
      let ratio : ℝ := (stepIndex : ℝ) / (totalSteps : ℝ)
      have hratioNonneg : 0 ≤ ratio := by
        dsimp only [ratio]
        positivity
      have hratioLe : ratio ≤ 1 := by
        dsimp only [ratio]
        exact (div_le_one htotalStepsPos).mpr (Nat.cast_le.mpr hstepLe)
      have hconvex :
          stepEnergy stepIndex = (1 - ratio) * energy + ratio * targetEnergy := by
        dsimp only [stepEnergy, ratio]
        ring
      rw [hconvex]
      constructor <;>
        nlinarith only [henergy.1, henergy.2, htargetEnergy.1, htargetEnergy.2,
          hratioNonneg, hratioLe]
    have hstepSmall : ∀ stepIndex : ℕ,
        |stepEnergy (stepIndex + 1) - stepEnergy stepIndex| ≤ baseEnergy / 8 := by
      intro stepIndex
      have hstepDiff :
          stepEnergy (stepIndex + 1) - stepEnergy stepIndex =
            (targetEnergy - energy) / (totalSteps : ℝ) := by
        dsimp only [stepEnergy]
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have hgapBound : |targetEnergy - energy| ≤ (1 / 50 : ℝ) :=
        abs_le.mpr
          ⟨by linarith [henergy.1, henergy.2, htargetEnergy.1, htargetEnergy.2, hbasePositive],
           by linarith [henergy.1, henergy.2, htargetEnergy.1, htargetEnergy.2, hbasePositive]⟩
      have hclearedSteps : (8 : ℝ) ≤ 50 * (baseEnergy * (totalSteps : ℝ)) := by
        have hraw :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < 50 * baseEnergy)).mp hstepsLower
        linarith [show (totalSteps : ℝ) * (50 * baseEnergy) =
          50 * (baseEnergy * (totalSteps : ℝ)) by ring]
      rw [hstepDiff, abs_div, abs_of_pos htotalStepsPos]
      calc
        |targetEnergy - energy| / (totalSteps : ℝ) ≤
            (1 / 50 : ℝ) / (totalSteps : ℝ) :=
          div_le_div_of_nonneg_right hgapBound htotalStepsPos.le
        _ ≤ baseEnergy / 8 := by
          rw [div_le_iff₀ htotalStepsPos]
          have hrearrange : baseEnergy / 8 * (totalSteps : ℝ) =
              (baseEnergy * (totalSteps : ℝ)) / 8 := by ring
          rw [hrearrange]
          linarith only [hclearedSteps]
    have hchain : ∀ stepIndex : ℕ, stepIndex ≤ totalSteps →
        (∫⁻ point in energyShell d (-2 * (d : ℝ) + stepEnergy stepIndex),
            ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
          (μHE[d - 1] : Measure (Vec d))
            (energyShell d (-2 * (d : ℝ) + stepEnergy stepIndex)) ≤
        ENNReal.ofReal (growthFactor ^ stepIndex) *
          ((∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
              ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
            (μHE[d - 1] : Measure (Vec d))
              (energyShell d (-2 * (d : ℝ) + energy))) := by
      intro stepIndex
      induction stepIndex with
      | zero =>
        intro _
        have hzeroEnergy : stepEnergy 0 = energy := by
          simp [stepEnergy]
        rw [hzeroEnergy, pow_zero, ENNReal.ofReal_one, one_mul]
      | succ previous ih =>
        intro hprevSucc
        have hprev : previous ≤ totalSteps := Nat.le_of_succ_le hprevSucc
        calc
          (∫⁻ point in energyShell d (-2 * (d : ℝ) + stepEnergy (previous + 1)),
              ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
            (μHE[d - 1] : Measure (Vec d))
              (energyShell d (-2 * (d : ℝ) + stepEnergy (previous + 1))) ≤
            ENNReal.ofReal growthFactor *
              ((∫⁻ point in energyShell d (-2 * (d : ℝ) + stepEnergy previous),
                  ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
                (μHE[d - 1] : Measure (Vec d))
                  (energyShell d (-2 * (d : ℝ) + stepEnergy previous))) :=
            hstepCombined (stepEnergy previous) (hstepMem previous hprev)
              (stepEnergy (previous + 1)) (hstepMem (previous + 1) hprevSucc)
              (hstepSmall previous) weight hweightNonnegative hweightLipschitz
          _ ≤ ENNReal.ofReal growthFactor *
                (ENNReal.ofReal (growthFactor ^ previous) *
                  ((∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
                      ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
                    (μHE[d - 1] : Measure (Vec d))
                      (energyShell d (-2 * (d : ℝ) + energy)))) :=
            mul_le_mul_of_nonneg_left (ih hprev) zero_le
          _ = ENNReal.ofReal (growthFactor ^ (previous + 1)) *
                ((∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
                    ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
                  (μHE[d - 1] : Measure (Vec d))
                    (energyShell d (-2 * (d : ℝ) + energy))) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hgrowthFactorNonneg,
              mul_comm growthFactor (growthFactor ^ previous), ← pow_succ]
    have hendpoint : stepEnergy totalSteps = targetEnergy := by
      dsimp only [stepEnergy]
      rw [div_self (ne_of_gt htotalStepsPos)]
      ring
    have hfinal := hchain totalSteps le_rfl
    rw [hendpoint] at hfinal
    have hgapLarge : baseEnergy / 8 ≤ |energy - targetEnergy| := by
      rw [abs_sub_comm]
      exact (lt_of_not_ge hsmallGap).le
    have hgrowthBound :
        growthFactor ^ totalSteps ≤
          comparisonConstant * |energy - targetEnergy| := by
      calc
        growthFactor ^ totalSteps =
            (growthFactor ^ totalSteps * (8 / baseEnergy)) * (baseEnergy / 8) := by
          field_simp [ne_of_gt hbasePositive] <;> ring
        _ ≤ comparisonConstant * (baseEnergy / 8) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ comparisonConstant * |energy - targetEnergy| :=
          mul_le_mul_of_nonneg_left hgapLarge hcomparisonPositive.le
    have hgrowthBoundPlusOne :
        growthFactor ^ totalSteps ≤
          1 + comparisonConstant * |energy - targetEnergy| := by
      linarith only [hgrowthBound]
    calc
      ∫⁻ point in energyShell d (-2 * (d : ℝ) + targetEnergy),
          ENNReal.ofReal (weight point) ∂μHE[d - 1] ≤
          (∫⁻ point in energyShell d (-2 * (d : ℝ) + targetEnergy),
              ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
            (μHE[d - 1] : Measure (Vec d))
              (energyShell d (-2 * (d : ℝ) + targetEnergy)) :=
        le_self_add
      _ ≤ ENNReal.ofReal (growthFactor ^ totalSteps) *
            ((∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
                ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
              (μHE[d - 1] : Measure (Vec d))
                (energyShell d (-2 * (d : ℝ) + energy))) := hfinal
      _ = ENNReal.ofReal (growthFactor ^ totalSteps) *
            (∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
                ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
          ENNReal.ofReal (growthFactor ^ totalSteps) *
            (μHE[d - 1] : Measure (Vec d))
              (energyShell d (-2 * (d : ℝ) + energy)) :=
        mul_add _ _ _
      _ ≤ ENNReal.ofReal (1 + comparisonConstant * |energy - targetEnergy|) *
            (∫⁻ point in energyShell d (-2 * (d : ℝ) + energy),
                ENNReal.ofReal (weight point) ∂μHE[d - 1]) +
          ENNReal.ofReal (comparisonConstant * |energy - targetEnergy|) *
            (μHE[d - 1] : Measure (Vec d))
              (energyShell d (-2 * (d : ℝ) + energy)) :=
        add_le_add
          (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal hgrowthBoundPlusOne) zero_le)
          (mul_le_mul_of_nonneg_right
            (ENNReal.ofReal_le_ofReal hgrowthBound) zero_le)

/-- For `d ≥ 2` and `s`, `s'` in `[s₀, 1/50]`, `s₀ > 0`: the surface integral of a nonnegative bounded
Lipschitz weight over the shell `s'` is at most `1 + C|s - s'|` times the integral over the shell `s`, plus
`C|s - s'|` times the area of the shell `s`. The number `C` depends on `d`, on `s₀` and on the bound `B` for
the weight and its Lipschitz constant. -/
theorem shell_compare (hd : 2 ≤ d) (s₀ B : ℝ) (hs₀ : 0 < s₀) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Icc s₀ (1 / 50 : ℝ), ∀ s' ∈ Set.Icc s₀ (1 / 50 : ℝ), ∀ W : Vec d → ℝ,
      (∀ q, 0 ≤ W q) → (∀ q : Vec d, (∀ j, |q j| ≤ 1 / 4) → W q ≤ B) →
      (∀ q q' : Vec d, (∀ j, |q j| ≤ 1 / 4) → (∀ j, |q' j| ≤ 1 / 4) → |W q - W q'| ≤ B * ‖q - q'‖) →
      ∫⁻ q in energyShell d (-2 * (d : ℝ) + s'), ENNReal.ofReal (W q) ∂μHE[d - 1] ≤
        ENNReal.ofReal (1 + C * |s - s'|) *
            ∫⁻ q in energyShell d (-2 * (d : ℝ) + s), ENNReal.ofReal (W q) ∂μHE[d - 1] +
          ENNReal.ofReal (C * |s - s'|) *
            (μHE[d - 1] : Measure (Vec d)) (energyShell d (-2 * (d : ℝ) + s)) := by
  by_cases hwindow : s₀ < (1 / 50 : ℝ)
  · obtain ⟨comparisonConstant, hconstantPositive, hcompare⟩ :=
      shell_compare_off_diagonal hd s₀ B hs₀ hwindow hB
    refine ⟨comparisonConstant, hconstantPositive, ?_⟩
    intro energy henergy targetEnergy htargetEnergy weight
      hweightNonnegative hweightBound hweightLipschitz
    by_cases hequal : energy = targetEnergy
    · subst targetEnergy
      simp
    · exact hcompare energy henergy targetEnergy htargetEnergy hequal weight
        hweightNonnegative hweightBound hweightLipschitz
  · refine ⟨1, zero_lt_one, ?_⟩
    intro energy henergy targetEnergy htargetEnergy weight
      hweightNonnegative hweightBound hweightLipschitz
    have hequal : energy = targetEnergy := by
      apply le_antisymm
      · exact henergy.2.trans ((le_of_not_gt hwindow).trans htargetEnergy.1)
      · exact htargetEnergy.2.trans ((le_of_not_gt hwindow).trans henergy.1)
    subst targetEnergy
    simp

end AndersonDiffusion.Shells
