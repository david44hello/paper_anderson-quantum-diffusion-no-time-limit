-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Random
public import AndersonDiffusion.Defs.Laws
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.Ring

/-!
# Lemma 4.4(1): shift invariance

`𝔼‖[W_k, U_s] U_t F(H) e₀‖² = ψ_k(s)²` for every time `t`. The proof uses the cyclicity of the trace
for operators that are covariant up to a phase, since `U_t` is unitary and commutes with `F(H)`.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}



namespace Fields

theorem right_unitary {A U : Disorder d → Op d} {k : Vec d}
    (ha : Covariant transport (character k) A) (hu : Covariant transport 1 U)
    (hU : ∀ ω, U ω ∈ unitary (Op d)) :
    (∫ ω, ‖A ω (U ω (delta 0))‖ ^ 2 ∂disorder d) =
    ∫ ω, ‖A ω (delta 0)‖ ^ 2 ∂disorder d := by
  have hc := ha.mul hu
  rw [mul_one] at hc
  change (∫ ω, ‖(A ω * U ω) (Covariant.point 0)‖ ^ 2 ∂disorder d) =
      ∫ ω, ‖A ω (Covariant.point 0)‖ ^ 2 ∂disorder d
  rw [hc.trace_swap _ transport_measure (character_norm k),
    ha.trace_swap _ transport_measure (character_norm k)]
  congr 1
  funext ω
  change ‖star (A ω * U ω) (delta 0)‖ ^ 2 = ‖star (A ω) (delta 0)‖ ^ 2
  rw [star_mul]
  exact congrArg (fun r : ℝ => r ^ 2)
    (ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem (hU ω)) (star (A ω) (delta 0)))

theorem shift_norm {F : ℝ → ℂ} (hF : Continuous F) (g : ℝ) (k : Vec d) (s t : ℝ) :
    (∫ ω, ‖comm (phaseOp k) (evol (hamiltonian g ω) s) (wave g F t ω)‖ ^ 2 ∂disorder d) =
      phaseSeminorm g F k s ^ 2 := by
  have hc := (phase_comm g s k).mul (filtered d g hF)
  rw [mul_one] at hc
  have h := right_unitary hc (evolution d g t) (fun ω => evol_mem_unitary (hamiltonian_isSelfAdjoint g ω) t)
  unfold phaseSeminorm
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  refine Eq.trans ?_ h
  congr 1
  funext ω
  have he := congrArg (fun B : Op d => B (delta 0)) (evol_filterOp_comm (hamiltonian_isSelfAdjoint g ω) t F).eq
  unfold wave
  change evol (hamiltonian g ω) t (filterOp F (hamiltonian g ω) (delta 0)) =
    filterOp F (hamiltonian g ω) (evol (hamiltonian g ω) t (delta 0)) at he
  rw [he]
  rfl
end Fields

theorem lemma_4_4_1_proof (F : ℝ → ℂ) (hF : IsTestFunction F)
    (g : ℝ) (k : Vec d) (s t : ℝ) :
    ∫ ω, ‖comm (phaseOp k) (evol (hamiltonian g ω) s) (wave g F t ω)‖ ^ 2 ∂disorder d =
      phaseSeminorm g F k s ^ 2 :=
  Fields.shift_norm hF.smooth.continuous g k s t

end AndersonDiffusion
