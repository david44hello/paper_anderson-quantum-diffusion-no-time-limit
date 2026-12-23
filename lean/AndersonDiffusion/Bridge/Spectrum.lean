-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Bridge.Model
public import AndersonAC.Blueprint.Main

/-!
# Absolutely continuous spectrum in the band, for every constant `e₂`

At small disorder the spectrum in the band `I_d` is almost surely purely absolutely continuous. This
is Theorem 1.1 of the preprint that the paper cites for it in Section 5. Yao Xu's library states it
for one constant `e₂`, and the same proof works for each `e₂` in `(0, 1/100)`.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Bridge

open MeasureTheory
open AndersonAC.Blueprint OAI.Anderson

/-- For small disorder the spectrum of `H` in the band `I_d` is almost surely purely absolutely continuous. -/
theorem band_ac {d : ℕ} (hd : 3 ≤ d) {e₂ : ℝ} (he : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) :
    ∃ gd : ℝ, 0 < gd ∧ ∀ g : ℝ, 0 < g → g < gd →
      ∀ᵐ ω ∂disorderLaw d, ACRegion (OAI.Anderson.hamiltonian g ω) (energyWindow d e₂) := by
  have hcert := Packages.certificates he Packages.ward Packages.binary
    (AndersonAC.S3.initializationInput_proof he) Packages.concentration Packages.deletion
    Packages.scattering Packages.reset
  obtain ⟨bound, hb, -, hc⟩ := dimensionThreshold (hcert d hd)
  refine ⟨bound, hb, fun g hg hsmall => ?_⟩
  have hopen := energyWindow_open d e₂
  have hnonempty := energyWindow_nonempty (d := d) he.1
  have hbounded := energyWindow_bounded d e₂
  have hpositive := Packages.readout Packages.spectral Packages.boundary Packages.averaging d hd g hg
    (energyWindow d e₂) hopen hnonempty hbounded (hc g hg hsmall)
  exact Packages.purity Packages.spectral Packages.boundary Packages.averaging d hd g hg
    (energyWindow d e₂) hopen hnonempty hbounded hpositive

end AndersonDiffusion.Bridge
