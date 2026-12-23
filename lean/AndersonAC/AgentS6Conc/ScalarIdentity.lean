-- This file was changed from its original, see THIRD_PARTY.md.
module
public import AndersonAC.AgentS6Conc.Support
@[expose] public section


noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators ComplexOrder

namespace AndersonAC.AgentS6Conc

def scalarIdentityLinear (n : Type*) [Fintype n] [DecidableEq n] :
    ℝ →ₗ[ℝ] Matrix n n ℂ where
  toFun a := (a : ℂ) • 1
  map_add' a b := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_smul' a b := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, mul_assoc]

noncomputable def scalarIdentityCLM (n : Type*) [Fintype n] [DecidableEq n] :
    ℝ →L[ℝ] Matrix n n ℂ where
  toLinearMap := scalarIdentityLinear n
  cont := (scalarIdentityLinear n).continuous_of_finiteDimensional

theorem scalarIdentityCLM_apply {n : Type*} [Fintype n] [DecidableEq n] (a : ℝ) :
    scalarIdentityCLM n a = (a : ℂ) • (1 : Matrix n n ℂ) := rfl

end AndersonAC.AgentS6Conc

end
