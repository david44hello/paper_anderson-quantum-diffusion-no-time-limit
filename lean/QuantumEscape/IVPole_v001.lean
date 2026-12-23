-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVUniform_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter OAI.Anderson
open scoped ENNReal Topology Matrix.Norms.L2Operator Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace IV.Time.Limit
open Pairs
variable {d m : ℕ}
def den (η x E : ℝ) := η^2 + (x-E)^2
def pole (η x E : ℝ) := η / den η x E
def ker (η x y E : ℝ) := η * (x-y)^2 / (den η x E * den η y E)
def weight (η x y : ℝ) := h (1/(2*η)*(x-y))
def pair (g : ℝ → ℝ) (η x y : ℝ) := (g x-g y)^2 + 2*g x*g y*weight η x y
variable {η : ℝ}

theorem den_pos (hη : 0 < η) (x E : ℝ) : 0 < den η x E := by unfold den;positivity
theorem kernel_nonneg (hη : 0 < η) (x y E : ℝ) : 0 ≤ ker η x y E := by unfold ker den; positivity
theorem ker_cont (hη : 0 < η) (x y : ℝ) : Continuous (ker η x y) := by
  unfold ker den
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)
theorem pole_cont (hη : 0 < η) (x : ℝ) : Continuous (pole η x) := by
  unfold pole den
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)
theorem weight_eq (hη : 0 < η) (x y : ℝ) :
    weight η x y = (x-y)^2/(4*η^2+(x-y)^2) := by
  unfold weight h
  field_simp
  ring

theorem ker_upper (hη : 0 < η) (x y E : ℝ) :
    ker η x y E ≤ 2*weight η x y*(pole η x E + pole η y E) := by
  have hd := den_pos hη x E
  have he := den_pos hη y E
  rw [ker,weight_eq hη,pole,pole,div_add_div _ _ hd.ne' he.ne',← mul_div_assoc,
    ← mul_div_assoc]
  field_simp
  have hle : 4*η^2+(x-y)^2 ≤ 2*(den η x E + den η y E) := by
    unfold den;nlinarith [sq_nonneg (x+y-2*E)]
  nlinarith only [mul_le_mul_of_nonneg_left hle (sq_nonneg (x-y))]

theorem ker_lower (hη : 0 < η) (x y E : ℝ) (hE : |x-E| ≤ η) :
    weight η x y ≤ 4*η*ker η x y E := by
  have h1 := den_pos hη x E
  have h2 := den_pos hη y E
  have he : (x-E)^2 ≤ η^2 := by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hE _
  have hx : den η x E ≤ 2*η^2 := by unfold den;linarith
  have hy : den η y E ≤ 2*(4*η^2+(x-y)^2) := by
    unfold den;nlinarith [sq_nonneg ((x-y)+(x-E))]
  have hh := mul_le_mul hx hy h2.le (by positivity)
  rw [ker,weight_eq hη,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (x-y))]

theorem ker_symm (η x y E : ℝ) : ker η x y E = ker η y x E := by
  unfold ker;rw [sub_sq_comm x y,mul_comm (den η x E)]
end IV.Time.Limit
