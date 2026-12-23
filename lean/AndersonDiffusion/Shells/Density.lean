-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements
public import AndersonDiffusion.Walk.Symbol

/-!
# The energies near the bottom of the spectrum, and the velocity density

`bottom d` is an open interval of energies that contains the closed band `I_d`. `velocityDensity` is
the density of `v_l²` with respect to the free energy, which gives the constant `D₀(E)` of (1.3).
-/

@[expose] public section

namespace AndersonDiffusion.Shells

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

/-- The energies next to the bottom `-2d` of the free spectrum. The bands `I_d` are inside. -/
def bottom (d : ℕ) : Set ℝ := Ioo (-2 * (d : ℝ)) (-2 * (d : ℝ) + 1 / 50)

/-- The density of `v_l²` with respect to the free energy, written without the direction `l`. -/
noncomputable def velocityDensity (d : ℕ) (E : ℝ) : ℝ := rho0 d E * meanSqVelocity d E / d

end AndersonDiffusion.Shells
