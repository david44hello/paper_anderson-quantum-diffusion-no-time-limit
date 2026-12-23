-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVMass_v001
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
def tick (m : ℕ) (v : ℝ) : ℤ := ⌊v * sideLength m / (2*Real.pi)⌋
def axis (i : Fin d) (v : ℝ) (m : ℕ) : Torus d m :=
  Pi.single i ((tick m v : ℤ) : ZMod (sideLength m))
def freq (m : ℕ) (v : ℝ) := 2*Real.pi*(tick m v:ℝ)/(sideLength m:ℝ)
def score (k b y : Torus d m) := 1 - (wave k (y-b)).re

theorem freq_error (m : ℕ) (v : ℝ) : |freq m v - v| ≤ 2*Real.pi/(sideLength m:ℝ) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hq : 0 < (sideLength m:ℝ) := by unfold sideLength; positivity
  have h := (le_div_iff₀ hp).mp (Int.floor_le (v * sideLength m / (2*Real.pi)))
  have h' := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (v * sideLength m / (2*Real.pi)))
  unfold freq tick
  generalize (⌊v * sideLength m / (2*Real.pi)⌋:ℤ) = z at *
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

theorem freq_limit (v : ℝ) : Tendsto (fun m => freq m v) atTop (𝓝 v) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun m => freq_error m v)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp side_top))

theorem wave_axis (i : Fin d) (v : ℝ) (m : ℕ) (x : Site d) :
    wave (axis i v m) (red m x) =
      Complex.exp (((freq m v * coord i x:ℝ):ℂ)*Complex.I) := by
  rw [wave,AndersonAC.S3.character_eq_prod_stdAddChar]
  rw [Finset.prod_eq_single i]
  · simp only [axis,Pi.single_eq_same,red,← Int.cast_mul,ZMod.stdAddChar_coe]
    congr 1
    unfold freq coord
    push_cast
    ring
  · intro j _ hj
    simp [axis,hj]
  · simp

theorem wave_norm (k x : Torus d m) : ‖wave k x‖ = 1 :=
  AndersonAC.S3.character_norm_eq (d:=d) (L:=sideLength m) k x

theorem score_bounds (k b y : Torus d m) : score k b y ∈ Set.Icc (0:ℝ) 2 := by
  have h := (Complex.abs_re_le_norm (wave k (y-b))).trans_eq (wave_norm _ _)
  unfold score
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

theorem score_limit (i : Fin d) (v : ℝ) (x : Site d) (b : ∀ m, Torus d m) :
    Tendsto (fun m => score (axis i v m) (b m) (red m x+b m)) atTop (𝓝 (loss v (coord i x))) := by
  simp only [score,add_sub_cancel_right,wave_axis,Complex.exp_ofReal_mul_I_re,loss]
  exact tendsto_const_nhds.sub (Real.continuous_cos.continuousAt.tendsto.comp ((freq_limit v).mul_const _))

theorem phase_dist (k b y : Torus d m) : ‖wave k y - wave k b‖^2 = 2*score k b y := by
  have h : wave k (y-b) * wave k b = wave k y := by
    unfold wave
    rw [← AndersonAC.S3.character_add_right,sub_add_cancel]
  rw [← h,← sub_one_mul,norm_mul,wave_norm,mul_one,
    Complex.norm_sub_one_sq_eq_of_norm_eq_one (wave_norm _ _)]
  rfl
end IV.Time.Limit
