-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Laws

/-!
# Two steps of the proofs of Theorems 1.1 and 1.2(3), as propositions

* `ShellRegularity d e₂`: the free energy shells are regular near the band `I_d` (Section 1.1). This
  is proved in `Shells.shell_regularity`.
* `PhysicalRowLimit d e₂`: the limit (3.11) of Proposition 3.4(2). This is proved in
  `Walk.row_limit_of_damped`, together with `Bridge.damped_walk`.

Intermediate theorems have these propositions as hypotheses. The theorems in `Paper.Main` do not.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

/-- The regularity of the free energy shells on a neighbourhood `U` of the closed band: the
boundary resolvent exists and is continuous, its imaginary part is `π ρ₀ > 0`, the constant `D₀` is
positive and continuous, and the coarea formula holds for energies in the band. -/
def ShellRegularity (d : ℕ) (e₂ : ℝ) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ closure (band d e₂) ⊆ U ∧
    (∀ E ∈ U, Tendsto (fun ε : ℝ => green (freeH d) (E + ε * Complex.I) 0 0) (𝓝[>] 0)
      (𝓝 (rFree d E))) ∧
    ContinuousOn (rFree d) U ∧
    (∀ E ∈ U, (rFree d E).im = Real.pi * rho0 d E ∧ 0 < rho0 d E) ∧
    ContinuousOn (drude d) U ∧ (∀ E ∈ U, 0 < drude d E) ∧
    ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ band d e₂ →
      ∫ q, f (dispersion q) ∂momentum d = ∫ E in band d e₂, f E * rho0 d E

/-- The limit (3.11) of the resolvent rows. Uniformly for `E` in the band, for `ξ` in a bounded set
and for `α` in a compact subset of `(0,∞)`, as `g ↓ 0` and `η/g² → 0`, with
`k = g √(2 η p_free(E)/α) ξ` and `p_free(E) = Im r_free(E)`,
`𝔼 |η ∑ₓ exp(i k·x) |G(E + η r_free(E))_{0x}|² - 1/(1 + D₀(E)|ξ|²/α)| → 0`. -/
def PhysicalRowLimit (d : ℕ) (e₂ : ℝ) : Prop :=
  ∀ ε > 0, ∀ K α₀ α₁ : ℝ, 0 < α₀ → ∃ κ > 0, ∀ (g η E α : ℝ) (ξ : Vec d),
    0 < g → g < κ → 0 < η → η < κ * g ^ 2 → E ∈ band d e₂ → ‖ξ‖ ≤ K →
    α₀ ≤ α → α ≤ α₁ →
    ∫ ω, ‖(η : ℂ) * ∑' x : Site d,
        Complex.exp (Complex.I *
          (dotSite ((g * √(2 * η * (rFree d E).im / α)) • ξ) x : ℂ)) *
          ((‖green (hamiltonian g ω) (E + η * rFree d E) 0 x‖ ^ 2 : ℝ) : ℂ) -
        ((1 / (1 + drude d E * ‖ξ‖ ^ 2 / α) : ℝ) : ℂ)‖ ∂disorder d ≤ ε

end AndersonDiffusion
