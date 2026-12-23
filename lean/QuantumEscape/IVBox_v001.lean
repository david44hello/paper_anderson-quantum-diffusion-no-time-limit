-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVColError_v001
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
def box (d N : ℕ) : Finset (Site d) := Finset.Icc (fun _ => -(N:ℤ)) (fun _ => (N:ℤ))

theorem box_mem {x : Site d} {N : ℕ} : x ∈ box d N ↔ ∀ i, |x i| ≤ (N:ℤ) := by
  simp only [box,Finset.mem_Icc,Pi.le_def,abs_le,forall_and]

theorem zero_far (l : ℝ) (ω : TorusConfiguration d m) (n : ℕ) (b y : Torus d m)
    (hf : ∀ x ∈ box d n, red m x + b ≠ y) :
    (periodicHamiltonian l ω ^ n) y b = 0 := by
  induction n generalizing y with
  | zero =>
    have hz : red m (0:Site d) = 0 := by funext j;simp [red]
    have hn := hf 0 (box_mem.mpr (by simp))
    rw [hz,zero_add] at hn
    simp [Matrix.one_apply,Ne.symm hn]
  | succ n ih =>
    have off (x : Site d) (hx : x ∈ box d n) (j : Fin d) :
        x + basisVector j ∈ box d (n+1) ∧ x - basisVector j ∈ box d (n+1) := by
      simp only [box_mem] at *
      constructor <;> intro i <;> have hp := abs_add_le (x i) 1 <;>
        have hn := abs_sub (x i) 1 <;> have hi := hx i <;>
        by_cases h : i = j <;> simp [basisVector,h] at * <;> omega
    have h0 := ih y (fun x hx => hf x (box_mem.mpr (fun i => by have := box_mem.mp hx i;omega)))
    have hp (j) := ih (y + torusBasisVector j) (fun x hx he =>
      hf (x - basisVector j) (off x hx j).2 (by rw [minus,sub_add_eq_add_sub,he,add_sub_cancel_right]))
    have hm (j) := ih (y - torusBasisVector j) (fun x hx he =>
      hf (x + basisVector j) (off x hx j).1 (by rw [plus,add_right_comm,he,sub_add_cancel]))
    rw [pow_succ',Matrix.mul_apply,row l ω _ (fun z => (periodicHamiltonian l ω ^ n) z b)]
    simp only [hp,hm,h0,zero_add,Finset.sum_const_zero,neg_zero,mul_zero]

theorem poly_zero (l : ℝ) (ω : TorusConfiguration d m) (p : Polynomial ℂ) (b y : Torus d m)
    (hf : ∀ x ∈ box d p.natDegree, red m x + b ≠ y) : polyMat p l ω y b = 0 := by
  rw [polyMat,Polynomial.aeval_eq_sum_range,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Matrix.smul_apply, zero_far l ω i b y (fun x hx => hf x (box_mem.mpr (fun j => by
    have := box_mem.mp hx j;omega))),smul_zero]

def polyRoot (p : Polynomial ℂ) (l : ℝ) (ω : Configuration d) (x : Site d) :=
  Polynomial.aeval (hamiltonian l ω) p (source d) x

theorem poly_match {p : Polynomial ℂ} (l : ℝ) (ω : Configuration d) (b : Torus d m)
    (h : 2*p.natDegree ≤ sideLength m/4) {x : Site d} (hx : x ∈ box d p.natDegree) :
    polyMat p l (draw b ω) (red m x+b) b = polyRoot p l ω x := by
  rw [polyMat,polyRoot,Polynomial.aeval_eq_sum_range,Polynomial.aeval_eq_sum_range]
  let ev := (lp.evalCLM ℂ (fun _ : Site d => ℂ) 2 x).comp
    (ContinuousLinearMap.apply ℂ (StateSpace d) (source d))
  change _ = ev _
  rw [map_sum,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  change p.coeff i • ((periodicHamiltonian l (draw b ω))^i) (red m x+b) b =
    p.coeff i • ((hamiltonian l ω ^ i) (source d) x)
  rw [powers l ω b i x (fun j => by have := box_mem.mp hx j;omega)]
end IV.Time.Limit
