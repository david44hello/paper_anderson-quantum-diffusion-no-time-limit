-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVPointwise_v001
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
/- Centred coupling adapted from Yao Xu, AndersonAC/S9Inf/RootCouplingLaw,
27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. -/
def red (m : ℕ) (x : Site d) : Torus d m := fun j => (x j : ZMod (sideLength m))
def liftT (q : Torus d m) : Site d := fun j => (q j).valMinAbs
theorem inject : Function.Injective (@liftT d m) := by
  intro q q' h
  funext j
  exact ZMod.valMinAbs_inj.mp (congrFun h j)

theorem lift_red (x : Site d) (hx : ∀ j : Fin d, |x j| ≤ ((sideLength m / 4 : ℕ) : ℤ)) :
    liftT (red m x) = x := by
  funext j
  apply (ZMod.valMinAbs_spec _ _).2
  constructor
  · rfl
  · have habs := abs_le.mp (hx j)
    have hfour := Nat.div_mul_le_self (sideLength m) 4
    have hside : 0 < sideLength m := Nat.pos_of_ne_zero (sideLength_neZero m).out
    have hhalfNat : 2 * (sideLength m / 4) < sideLength m := by omega
    have hhalf : 2 * ((sideLength m / 4 : ℕ) : ℤ) < (sideLength m : ℤ) := by
      exact_mod_cast hhalfNat
    constructor
    · have hlow : -(sideLength m : ℤ) < 2 * x j := by nlinarith
      simpa only [mul_comm] using hlow
    · have hupp : 2 * x j < (sideLength m : ℤ) := by nlinarith
      simpa only [mul_comm] using hupp.le

def draw (b : Torus d m) (ω : Configuration d) : TorusConfiguration d m :=
  fun x => ω (liftT (x-b))

theorem draw_meas (b : Torus d m) : Measurable (draw b) := by unfold draw; fun_prop
theorem draw_law (b : Torus d m) : (disorderLaw d).map (draw b) = torusLaw d m := by
  have hi : Function.Injective (fun x => liftT (x-b)) :=
    fun x y h => sub_left_inj.mp (inject h)
  unfold disorderLaw draw
  rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Site d => uniformSite) hi]
  rw [Measure.infinitePi_eq_pi]
  rfl

theorem side_top : Tendsto sideLength atTop atTop := by
  apply tendsto_atTop_mono (f:=fun m : ℕ => m) _ tendsto_id
  intro m
  exact le_trans (by omega : m ≤ 20*m)
    (Nat.lt_pow_self (by norm_num : 1 < 4) (n:=20*m)).le
end IV.Time.Limit
