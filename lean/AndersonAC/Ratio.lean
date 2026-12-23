-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import Mathlib
@[expose] public section

/-!
# The ratio of the damping to the last digit variance

The construction runs at the damping `eta = kappa * u / 4^m`, with `kappa` in `[1/3, 4/3]`.
These intervals cover every damping. The digit variances `u / 4^j` do not change.
`AndersonAC.S78.unitRatio` is the old case `kappa = 1`.
-/

namespace AndersonAC.S78

/-- The ratio `eta / s_m`. -/
class Ratio where
  kappa : ℝ
  lo : 1 / 3 ≤ kappa
  hi : kappa ≤ 4 / 3

theorem Ratio.pos [Ratio] : 0 < Ratio.kappa := lt_of_lt_of_le (by norm_num) Ratio.lo

/-- The damping of the last stage. -/
noncomputable def dampHeight [Ratio] (m : ℕ) (u : ℝ) : ℝ := Ratio.kappa * (u / (4 : ℝ) ^ m)

/-- The first scale `t_{n0} = s_{n0} + eta`. -/
noncomputable def startT [Ratio] (n₀ m : ℕ) (u : ℝ) : ℝ :=
  u / (4 : ℝ) ^ n₀ + Ratio.kappa * (u / (4 : ℝ) ^ m)

/-- The old case `eta = s_m`. This is not an instance. -/
@[reducible] noncomputable def unitRatio : Ratio := ⟨1, by norm_num, by norm_num⟩

end AndersonAC.S78

namespace Mathlib.Meta.Positivity
open Lean Meta Qq

/-- Extension for `Ratio.kappa`. -/
@[positivity AndersonAC.S78.Ratio.kappa]
meta def evalRatioKappa : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _pα => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@AndersonAC.S78.Ratio.kappa $inst) =>
    assertInstancesCommute
    pure (.positive q(@AndersonAC.S78.Ratio.pos $inst))
  | _, _, _ => throwError "not Ratio.kappa"

end Mathlib.Meta.Positivity

namespace AndersonAC.S78
variable [Ratio]

theorem dampHeight_pos {u : ℝ} (hu : 0 < u) (m : ℕ) : 0 < dampHeight m u := by
  unfold dampHeight; positivity

theorem kappa_mul_le {x : ℝ} (hx : 0 ≤ x) : Ratio.kappa * x ≤ 4 / 3 * x :=
  mul_le_mul_of_nonneg_right Ratio.hi hx

theorem le_kappa_mul {x : ℝ} (hx : 0 ≤ x) : 1 / 3 * x ≤ Ratio.kappa * x :=
  mul_le_mul_of_nonneg_right Ratio.lo hx

/-- The damping against the digit variance of an earlier stage, with a gap of `k` stages. -/
theorem kappa_term_le_gap {u : ℝ} (hu : 0 < u) {n m : ℕ} (k : ℕ) (h : n + k ≤ m) :
    Ratio.kappa * (u / (4 : ℝ) ^ m) ≤ 4 / 3 / (4 : ℝ) ^ k * (u / (4 : ℝ) ^ n) := by
  have h1 : u / (4 : ℝ) ^ m ≤ u / (4 : ℝ) ^ (n + k) :=
    div_le_div_of_nonneg_left hu.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have h2 : u / (4 : ℝ) ^ (n + k) = 1 / (4 : ℝ) ^ k * (u / (4 : ℝ) ^ n) := by
    rw [pow_add]; field_simp
  calc Ratio.kappa * (u / (4 : ℝ) ^ m) ≤ 4 / 3 * (u / (4 : ℝ) ^ m) := kappa_mul_le (by positivity)
    _ ≤ 4 / 3 * (u / (4 : ℝ) ^ (n + k)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = 4 / 3 / (4 : ℝ) ^ k * (u / (4 : ℝ) ^ n) := by rw [h2]; ring

theorem kappa_term_le {u : ℝ} (hu : 0 < u) {n m : ℕ} (h : n ≤ m) :
    Ratio.kappa * (u / (4 : ℝ) ^ m) ≤ 4 / 3 * (u / (4 : ℝ) ^ n) := by
  simpa using kappa_term_le_gap hu 0 (by simpa using h)

theorem kappa_term_le_next {u : ℝ} (hu : 0 < u) {n m : ℕ} (h : n + 1 ≤ m) :
    Ratio.kappa * (u / (4 : ℝ) ^ m) ≤ 1 / 3 * (u / (4 : ℝ) ^ n) :=
  (kappa_term_le_gap hu 1 h).trans_eq (by ring)

theorem kappa_term_le_two {u : ℝ} (hu : 0 < u) {n m : ℕ} (h : n + 2 ≤ m) :
    Ratio.kappa * (u / (4 : ℝ) ^ m) ≤ 1 / 12 * (u / (4 : ℝ) ^ n) :=
  (kappa_term_le_gap hu 2 h).trans_eq (by ring)

theorem kappa_term_pos {u : ℝ} (hu : 0 < u) (m : ℕ) : 0 < Ratio.kappa * (u / (4 : ℝ) ^ m) := by
  positivity

example : (0 : ℝ) < Ratio.kappa := by positivity
example (u : ℝ) (hu : 0 < u) (m : ℕ) : (0 : ℝ) < u / 4 ^ m + Ratio.kappa * (u / 4 ^ m) := by positivity

end AndersonAC.S78
