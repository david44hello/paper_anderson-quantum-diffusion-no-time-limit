-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Model

/-!
# The momentum measure and the free boundary resolvent

`momentum d` is the normalized Haar measure `dq/(2π)ᵈ` of Section 1.1, and `rFree d E` is the number
`r_free(E)`.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-- The normalized measure `dq/(2π)ᵈ` on the momentum cell `[-π,π)ᵈ`. -/
noncomputable def momentum (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ico (-Real.pi) Real.pi)

/-- The free boundary resolvent `r_free(E) = ⟨e₀, (H₀ - E - i0)⁻¹ e₀⟩`, the limit of
`⟨e₀, (H₀ - E - iε)⁻¹ e₀⟩` as `ε ↓ 0`, if this limit exists. -/
noncomputable def rFree (d : ℕ) (E : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ => green (freeH d) (E + ε * Complex.I) 0 0

end AndersonDiffusion
