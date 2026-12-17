-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Model
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The free dispersion relation, its energy shells and the Boltzmann--Drude constant

`dispersion q = -2 ∑ⱼ cos qⱼ` on the momentum cell `[-π,π)ᵈ`, with the normalized measure
`momentum d`. The free density of states `rho0 d E` and the shell average `meanSqVelocity d E`
of `|v|²`, `v = ∇a`, are the surface integrals over the energy shell `{a = E}`, taken with the
`(d-1)`-dimensional Euclidean surface measure `μHE[d-1]`. `drude d E` is the rescaled diffusion
constant `D₀(E) = 3⟨|v|²⟩ / (2π d ρ₀(E))`, `rFree d E` is the boundary value
`⟨e₀, (H₀ - E - i0)⁻¹ e₀⟩`, and `band d e₂` is the energy band `I_d`.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-- The dispersion relation `a(q) = -2 ∑ⱼ cos qⱼ`. -/
noncomputable def dispersion (q : Fin d → ℝ) : ℝ := -2 * ∑ j, Real.cos (q j)

/-- The squared speed `|v(q)|² = ∑ⱼ (2 sin qⱼ)²`, where `v = ∇a`. -/
noncomputable def speedSq (q : Fin d → ℝ) : ℝ := ∑ j, (2 * Real.sin (q j)) ^ 2

/-- The normalized measure `dq/(2π)ᵈ` on the momentum cell `[-π,π)ᵈ`. -/
noncomputable def momentum (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ico (-Real.pi) Real.pi)

/-- The energy shell `S_E = {q ∈ [-π,π)ᵈ : a(q) = E}`. -/
def energyShell (d : ℕ) (E : ℝ) : Set (Vec d) :=
  {q | (∀ j, q j ∈ Set.Ico (-Real.pi) Real.pi) ∧ dispersion q.ofLp = E}

/-- The free density of states `ρ₀(E) = (2π)⁻ᵈ ∫_{S_E} |∇a|⁻¹ dσ`. -/
noncomputable def rho0 (d : ℕ) (E : ℝ) : ℝ :=
  ((2 * Real.pi) ^ d)⁻¹ * ∫ q in energyShell d E, (√(speedSq q.ofLp))⁻¹ ∂μHE[d - 1]

/-- The shell average `⟨|v|²⟩_{S_E} = ((2π)ᵈ ρ₀(E))⁻¹ ∫_{S_E} |v|² |∇a|⁻¹ dσ`. -/
noncomputable def meanSqVelocity (d : ℕ) (E : ℝ) : ℝ :=
  ((2 * Real.pi) ^ d * rho0 d E)⁻¹ *
    ∫ q in energyShell d E, speedSq q.ofLp * (√(speedSq q.ofLp))⁻¹ ∂μHE[d - 1]

/-- The rescaled Boltzmann--Drude diffusion constant `D₀(E) = 3⟨|v|²⟩ / (2π d ρ₀(E))`. -/
noncomputable def drude (d : ℕ) (E : ℝ) : ℝ :=
  3 * meanSqVelocity d E / (2 * Real.pi * d * rho0 d E)

/-- The free boundary resolvent `r_free(E) = ⟨e₀, (H₀ - E - i0)⁻¹ e₀⟩`. -/
noncomputable def rFree (d : ℕ) (E : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ => green (freeH d) (E + ε * Complex.I) 0 0

/-- The energy band `I_d`, with the constant `e₂ ∈ (0, 1/100)` used in dimension three. -/
def band (d : ℕ) (e₂ : ℝ) : Set ℝ :=
  if d = 3 then Set.Ioo (-6 + e₂ / 2) (-6 + e₂)
  else Set.Ioo (-2 * (d : ℝ) + 1 / 200) (-2 * (d : ℝ) + 1 / 100)

open scoped ContDiff in
/-- A test function `F ∈ C_c^∞(ℝ)`: smooth, with compact support. -/
structure IsTestFunction (F : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ F
  compact : HasCompactSupport F

/-- A smooth energy filter `F ∈ C_c^∞(I_d)`. -/
structure IsFilter (d : ℕ) (e₂ : ℝ) (F : ℝ → ℂ) : Prop extends IsTestFunction F where
  support : tsupport F ⊆ band d e₂

end AndersonDiffusion
