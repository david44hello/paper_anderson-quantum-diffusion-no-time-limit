-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Basic
public import AndersonDiffusion.Defs.Shell
public import OAI.MathematicalPhysics.Anderson.Certificates

/-!
# The model of Section 1.1 in the notation of the libraries

The libraries `AndersonAC` and `QuantumEscape` use the definitions of the Anderson model in the
folder `OAI`. The Hamiltonian (1.1), the law of the disorder and the energy band (1.2) of
`Defs.Main` are the same objects.
-/

@[expose] public section

namespace AndersonDiffusion.Bridge

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

theorem hamiltonian_eq (g : ℝ) (ω : Disorder d) :
    hamiltonian g ω = OAI.Anderson.hamiltonian g ω := by
  apply ContinuousLinearMap.ext
  intro ψ
  apply lp.ext
  funext x
  rw [hamiltonian_apply, OAI.Anderson.hamiltonian_apply]
  rfl

theorem uniformSite_eq : uniformSite = OAI.Anderson.uniformSite := rfl

theorem disorder_eq (d : ℕ) : disorder d = OAI.Anderson.disorderLaw d := rfl

theorem band_eq (d : ℕ) (e₂ : ℝ) : band d e₂ = OAI.Anderson.energyWindow d e₂ := rfl

end AndersonDiffusion.Bridge
