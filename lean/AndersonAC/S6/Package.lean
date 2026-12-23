-- This file was changed from its original, see THIRD_PARTY.md.
module

public import AndersonAC.S6.Scattering

@[expose] public section

/-! Proof of the scattering package interface. -/
namespace AndersonAC.Blueprint.Packages

theorem scattering : ScatteringInput := by
  intro N M G hM hreal t ht r hp hInv
  have h := AndersonAC.SolS6.scattering_from_inverse M G t r hM hreal
    (fun i => le_of_lt (hp i)) hInv
  exact h

end AndersonAC.Blueprint.Packages

