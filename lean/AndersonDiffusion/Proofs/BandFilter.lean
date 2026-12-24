-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.PositiveMass
public import AndersonDiffusion.Proofs.Spreading

/-!
# Theorem 1.2(2) for nonzero band filters

The averaged mass of a nonzero band filter is positive. So the theorem of `Proofs.Spreading`, which
has the positive mass as a hypothesis, holds for every nonzero filter in the band.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology Matrix
open scoped ENNReal InnerProductSpace ComplexOrder

variable {d : ℕ}

/-- Tightness and the positive diffusive fraction at deterministic times, from the limit (1.8). -/
theorem thm_1_2_2_proof (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (g : ℝ)
    (F : ℝ → ℂ) (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) (habel : AbelQuantiles d g F) :
    (∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ᶠ T in atTop,
        siteMass (avgLaw (d := d) g F T) {x | R * √T < ‖x‖} ≤ ε) ∧
      ∃ c₁ C₁ c₀ : ℝ, 0 < c₁ ∧ c₁ < C₁ ∧ 0 < c₀ ∧ ∀ᶠ T in atTop,
        c₀ ≤ siteMass (avgLaw (d := d) g F T) {x | c₁ * √T ≤ ‖x‖ ∧ ‖x‖ ≤ C₁ * √T} ∧
          ENNReal.ofReal (c₀ * c₁ ^ 2 * T) ≤
            ∑' x : Site d, ENNReal.ofReal (‖sitePoint x‖ ^ 2 * avgLaw g F T x) :=
  thm_1_2_2_of_mass (by omega) g F hF.toIsTestFunction (mass_positive_proof hd e₂ he₂ g F hF hF0)
    habel

end AndersonDiffusion
