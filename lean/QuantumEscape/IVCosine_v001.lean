-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section
/- The fourth-order upper bound for the cosine, which Mathlib v4.35.0 does not have yet. -/
set_option autoImplicit false

namespace Real

private theorem sub_cube_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => sin t - (t - t ^ 3 / 6)) (cos y - (1 - y ^ 2 / 2)) y := by
    have h := (hasDerivAt_sin y).sub ((hasDerivAt_id' y).sub ((hasDerivAt_pow 3 y).div_const 6))
    convert h using 1
    push_cast
    ring
  have hm : Monotone fun t : ℝ => sin t - (t - t ^ 3 / 6) :=
    monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by
      rw [(hd y).deriv]
      linarith [one_sub_sq_div_two_le_cos (x := y)]
  have h := hm hx
  simp only [sin_zero] at h
  norm_num at h
  linarith

theorem cos_le_one_sub_sq_div_two_add_pow_four (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  wlog hx : 0 ≤ x generalizing x
  · have h := this (-x) (by linarith)
    rw [cos_neg] at h
    calc cos x ≤ _ := h
      _ = _ := by ring
  have hd (y : ℝ) : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
      (sin y - (y - y ^ 3 / 6)) y := by
    have h := ((((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 4 y).div_const 24)).sub (hasDerivAt_cos y))
    convert h using 1
    push_cast
    ring
  have hm : MonotoneOn (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
      rw [(hd y).deriv]
      rw [interior_Ici] at hy
      linarith [sub_cube_le_sin (le_of_lt hy)]
  have h := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [cos_zero] at h
  norm_num at h
  linarith

end Real
