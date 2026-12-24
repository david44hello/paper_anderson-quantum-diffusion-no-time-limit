-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Shell

/-!
# The characteristic function and the constants of the estimates

`charZ` is the function `Z_{t,k}` and `phaseSeminorm` the function `ψ_k` of Section 4. `supNorm` and
`fourierWeight` are the norm `‖F‖_∞` and the constant `C_F^{(1)}` of Lemma 4.1.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-- The unnormalized characteristic function `Z_{t,k}(ω) = ∑ₓ exp(i k·x) |⟨eₓ, U_t F(H) e₀⟩|²`. -/
noncomputable def charZ (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (k : Vec d) (ω : Disorder d) : ℂ :=
  ∑' x : Site d, Complex.exp (Complex.I * (dotSite k x : ℂ)) * ((‖wave g F t ω x‖ ^ 2 : ℝ) : ℂ)

/-- The root-mean-square size `ψ_k(s) = (𝔼‖[W_k, U_s] F(H) e₀‖²)^{1/2}` of the commutator `[W_k, U_s]` on the
packet. -/
noncomputable def phaseSeminorm (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (s : ℝ) : ℝ :=
  √(∫ ω, ‖comm (phaseOp k) (evol (hamiltonian g ω) s)
      (filterOp F (hamiltonian g ω) (delta 0))‖ ^ 2 ∂disorder d)

/-- The supremum norm `‖F‖_∞` of a bounded `F`. Lean gives `0` if `F` is not bounded. -/
noncomputable def supNorm (F : ℝ → ℂ) : ℝ := ⨆ u, ‖F u‖

/-- The constant `C_F^{(1)} = (2π)⁻¹ ∫ |ξ| |F̂(ξ)| dξ` of an integrable `F`, `F̂(ξ) = ∫ F(u) exp(-iξu) du`.
Lean gives `0` if the integral over `ξ` diverges. -/
noncomputable def fourierWeight (F : ℝ → ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, |ξ| * ‖∫ u : ℝ, F u * Complex.exp (-(Complex.I * ξ * u))‖

end AndersonDiffusion
