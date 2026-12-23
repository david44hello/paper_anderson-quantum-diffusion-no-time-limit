-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.Point
public import AndersonDiffusion.Fixed.Tails
public import AndersonDiffusion.Bridge.Model

/-!
# The output of the multiscale construction for every damping

`DampedWalk d e₂` states what Section 3 uses of Proposition 2.1 and of Lemmas 2.2, 3.1 and 3.2(1),
in the notation of this library. It is proved in `Bridge.damped_walk`.
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open MeasureTheory
open OAI.Anderson (Torus TorusConfiguration sideLength torusLaw)

/-- The diagonal of `H - E` on the torus for the configuration `V`. -/
def shiftedPotential {d m : ℕ} (g E : ℝ) (V : TorusConfiguration d m) (x : Torus d m) : ℝ := g * (V x : ℝ) - E

/-- For every small `ε` there is a threshold `κ` such that for `0 < g < κ`, `0 < η < κ g²` and every
energy of the band there are a torus, a realization of its random potential, a good event of
probability at least `1 - ε η`, and active sites and dampings which satisfy `DampedPoint` almost
surely on the good event. The mean over the good event of the number of the sites that are not
active, with their spectral weight at any height `t`, is at most `ε` per site. -/
def DampedWalk (d : ℕ) (e₂ : ℝ) : Prop :=
  ∃ p P a : ℝ, 0 < p ∧ p ≤ P ∧ 0 < a ∧ ∀ ε > 0, ∃ κ > 0, ∀ g η E : ℝ, 0 < g → g < κ → 0 < η → η < κ * g ^ 2 →
    E ∈ band d e₂ → ∃ m : ℕ, 1 ≤ m ∧ a / 4 ^ m ≤ η ∧ η⁻¹ ^ 10 ≤ (sideLength m : ℝ) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (V : Ω → TorusConfiguration d m)
        (A : Ω → Finset (Torus d m)) (r : Ω → Torus d m → ℂ) (Good : Set Ω) (r₀ : ℂ),
        IsProbabilityMeasure μ ∧ Measurable V ∧ μ.map V = torusLaw d m ∧
        MeasurableSet Good ∧ μ.real Goodᶜ ≤ ε * η ∧ (∀ i, MeasurableSet {ω | ω ∈ Good ∧ i ∈ A ω}) ∧
        r₀ = (∑ q : Fin d → ZMod (sideLength m), gridPropagator E (g ^ 2 / 3 + η) r₀ q) / (sideLength m : ℂ) ^ d ∧
        p ≤ r₀.im ∧ ‖r₀‖ ≤ P ∧
        (∀ t : ℝ, 0 < t → ∫ ω in Good, (((A ω)ᶜ.card : ℝ) + Fixed.lossSum (shiftedPotential g E (V ω)) t (A ω)) ∂μ ≤
          ε * (sideLength m : ℝ) ^ d) ∧
        ∀ᵐ ω ∂μ, ω ∈ Good → DampedPoint p P ε η E (g ^ 2 / 3 + η) r₀ (shiftedPotential g E (V ω)) (A ω) (r ω)

end AndersonDiffusion.Walk
