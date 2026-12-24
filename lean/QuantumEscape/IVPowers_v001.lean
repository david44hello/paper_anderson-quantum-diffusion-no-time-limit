-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVCenter_v001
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
def source (d : ℕ) : StateSpace d := lp.single 2 0 (1:ℂ)
theorem row (l : ℝ) (ω : TorusConfiguration d m) (x : Torus d m) (v : Torus d m → ℂ) :
    ∑ y, periodicHamiltonian l ω x y * v y =
    -(∑ j : Fin d, (v (x + torusBasisVector j) + v (x - torusBasisVector j))) +
      (l * (ω x : ℝ) : ℂ) * v x := by
  simp only [periodicHamiltonian, add_mul, neg_mul, Finset.sum_mul,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,ite_mul,zero_mul,one_mul]
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun y j => if y = x - torusBasisVector j then v y else 0)]
  simp
theorem plus (x : Site d) (j : Fin d) :
    red m (x + basisVector j) = red m x + torusBasisVector j := by
  funext i
  by_cases h : i = j <;> simp [red,basisVector,torusBasisVector,h]
theorem minus (x : Site d) (j : Fin d) :
    red m (x - basisVector j) = red m x - torusBasisVector j := by
  funext i
  by_cases h : i = j <;> simp [red,basisVector,torusBasisVector,h]

theorem powers (l : ℝ) (ω : Configuration d) (b : Torus d m) (n : ℕ) (x : Site d)
    (hx : ∀ j, |x j| + n ≤ ((sideLength m / 4 : ℕ) : ℤ)) :
    (periodicHamiltonian l (draw b ω) ^ n) (red m x + b) b =
    (hamiltonian l ω ^ n) (source d) x := by
  induction n generalizing x with
  | zero =>
    have he : red m x = 0 ↔ x = 0 := by
      constructor
      · intro h
        rw [← lift_red (m:=m) x (by intro j;simpa using hx j),h]
        funext j
        simp [liftT]
      · intro h; funext i; simp [red,h]
    simp [Matrix.one_apply,source,lp.single_apply,Pi.single_apply,he]
  | succ n ih =>
    have h0 (j : Fin d) : |x j| + n ≤ ((sideLength m / 4 : ℕ) : ℤ) := by
      have := hx j;omega
    have hs (j i : Fin d) : |(x + basisVector j) i| + n ≤ ((sideLength m / 4 : ℕ) : ℤ) ∧
        |(x - basisVector j) i| + n ≤ ((sideLength m / 4 : ℕ) : ℤ) := by
      have := hx i
      have hp := abs_add_le (x i) 1
      have hm := abs_sub (x i) 1
      by_cases h : i = j <;> simp [basisVector,h] at * <;> omega
    rw [pow_succ', Matrix.mul_apply,row l (draw b ω) _ (fun y =>
      (periodicHamiltonian l (draw b ω) ^ n) y b),pow_succ']
    change _ = hamiltonian l ω ((hamiltonian l ω ^ n) (source d)) x
    rw [hamiltonian_apply]
    have ha : draw b ω (red m x + b) = ω x := by
      unfold draw; rw [add_sub_cancel_right,lift_red x (by intro j;have := h0 j;omega)]
    rw [ih x h0,ha]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    rw [← ih _ (fun i => (hs j i).1),← ih _ (fun i => (hs j i).2),plus,minus]
    congr 2 <;> abel
end IV.Time.Limit
