-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import OAI.MathematicalPhysics.Anderson.Certificates
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix
@[expose] public section
/- Instances for the bounded operators on the lattice space which Lean 4.35.0 does not find by itself. -/
open OAI.Anderson
namespace IV.Time

instance stateNontrivial (d : ℕ) : Nontrivial (StateSpace d) :=
  ⟨⟨lp.single 2 0 (1:ℂ), 0, fun h => by
    have hh := congrArg (fun v : StateSpace d => v 0) h
    simp at hh⟩⟩

instance realCalculus (d : ℕ) :
    ContinuousFunctionalCalculus ℝ (StateSpace d →L[ℂ] StateSpace d) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := StateSpace d →L[ℂ] StateSpace d)

instance realIsometric (d : ℕ) :
    IsometricContinuousFunctionalCalculus ℝ (StateSpace d →L[ℂ] StateSpace d) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := StateSpace d →L[ℂ] StateSpace d)

end IV.Time

open scoped Matrix.Norms.L2Operator Matrix in
/-- An entry of a matrix is at most its operator norm. -/
theorem Matrix.norm_apply_le_l2_opNorm {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ 𝕜) (i : ι) (k : κ) : ‖A i k‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single k (1 : 𝕜))
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le
    ((EuclideanSpace.equiv ι 𝕜).symm (A *ᵥ (EuclideanSpace.single k (1 : 𝕜)))) i
  convert this using 2
  simp
