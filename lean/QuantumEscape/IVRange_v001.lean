-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVPsi_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time
open OAI.Anderson
variable {d : ℕ}

def close (n : ℕ) (x y : Site d) : Prop := ∀ i, |coord i x - coord i y| ≤ n

theorem close_step (n : ℕ) {x y z : Site d} (h : close 1 x y) (h' : close n y z) :
    close (n+1) x z := by
  intro i
  have h1 := h i
  have h2 := h' i
  rw [abs_le] at h1 h2
  rw [abs_le]
  push_cast at *
  constructor <;> linarith

theorem hop_local (l : ℝ) (ω : Configuration d) (x : Site d) (v w : StateSpace d)
    (he : ∀ y, close 1 x y → v y = w y) :
    hamiltonian l ω v x = hamiltonian l ω w x := by
  have h0 := he x (by intro i;simp)
  have hp (j : Fin d) := he (x + basisVector j) (by
    intro i
    by_cases h : i = j <;> simp [coord,basisVector,Pi.single_apply,h])
  have hm (j : Fin d) := he (x - basisVector j) (by
    intro i
    by_cases h : i = j <;> simp [coord,basisVector,Pi.single_apply,h])
  simp_rw [hamiltonian_apply,h0,hp,hm]

theorem pow_local (l : ℝ) (ω : Configuration d) (n : ℕ) (x : Site d) (v w : StateSpace d)
    (he : ∀ y, close n x y → v y = w y) :
    (hamiltonian l ω ^ n) v x = (hamiltonian l ω ^ n) w x := by
  induction n generalizing x with
  | zero => exact he x (by intro i;simp)
  | succ n ih =>
    rw [pow_succ']
    exact hop_local l ω x _ _ fun y hy => ih y fun z hz => he z (close_step n hy hz)

theorem poly_local (l : ℝ) (ω : Configuration d) (p : Polynomial ℝ) (x : Site d)
    (v w : StateSpace d) (he : ∀ y, close p.natDegree x y → v y = w y) :
    (Polynomial.aeval (hamiltonian l ω) p) v x = (Polynomial.aeval (hamiltonian l ω) p) w x := by
  rw [Polynomial.aeval_eq_sum_range]
  let ev (u : StateSpace d) := (lp.evalCLM ℂ (fun _ : Site d => ℂ) 2 x).comp
    (ContinuousLinearMap.apply ℂ (StateSpace d) u)
  change ev v _ = ev w _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h := pow_local l ω i x v w (fun y hy => he y fun j =>
    (hy j).trans (by exact_mod_cast hle))
  change (p.coeff i) • ((hamiltonian l ω ^ i) v x) = (p.coeff i) • ((hamiltonian l ω ^ i) w x)
  rw [h]

end IV.Time
