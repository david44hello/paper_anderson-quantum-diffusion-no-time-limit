-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Shell
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Filtered wavepackets, their position laws and the conductivity

`wave g F t ω = exp(-itH) F(H) e₀` is the filtered wavepacket at time `t`.
`quenchedLaw` is its normalized position law in the coordinates `g x / √T`, and `limitLaw` is the
mixture of centred Gaussian heat kernels with the diffusion constants `D₀(E)`.

At fixed disorder strength, `avgLaw` is the disorder-averaged position law at a fixed time,
`cesaroLaw` its time average over `[0,T]` and `abelLaw` its exponential time average at the rate
`2η`. `AbelQuantiles` and `CesaroQuantiles` say that the mass of these laws outside
`a ≤ |x|/√T ≤ 1/a` vanishes in the limit of long times and then `a ↓ 0`.

`conductivity g η l E` is the Lorentzian-regularized Kubo--Greenwood conductivity, and
`IsCurrentMeasure` characterizes the current--current spectral measure.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-- The filtered wavepacket `exp(-itH) F(H) e₀`. -/
noncomputable def wave (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (ω : Disorder d) : State d :=
  evol (hamiltonian g ω) t (filterOp F (hamiltonian g ω) (delta 0))

/-- The unnormalized characteristic function `Z_{t,k}(ω) = ∑ₓ exp(i k·x) |⟨eₓ, U_t F(H) e₀⟩|²`. -/
noncomputable def charZ (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (k : Vec d) (ω : Disorder d) : ℂ :=
  ∑' x : Site d, Complex.exp (Complex.I * (dotSite k x : ℂ)) * ((‖wave g F t ω x‖ ^ 2 : ℝ) : ℂ)

/-- The quenched position law of the filtered wavepacket in the coordinates `g x / √T`. -/
noncomputable def quenchedLaw (g : ℝ) (F : ℝ → ℂ) (T : ℝ) (ω : Disorder d) : Measure (Vec d) :=
  Measure.sum fun x : Site d =>
    ENNReal.ofReal (‖wave g F T ω x‖ ^ 2 / ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2) •
      Measure.dirac ((g / √T) • sitePoint x)

/-- The density of the limiting mixture of Gaussian heat kernels. -/
noncomputable def limitDensity (d : ℕ) (e₂ : ℝ) (F : ℝ → ℂ) (y : Vec d) : ℝ :=
  (∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E)⁻¹ *
    ∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E *
      (Real.exp (-‖y‖ ^ 2 / (4 * drude d E)) / (4 * Real.pi * drude d E) ^ ((d : ℝ) / 2))

/-- The limiting mixture of Gaussian heat kernels. -/
noncomputable def limitLaw (d : ℕ) (e₂ : ℝ) (F : ℝ → ℂ) : Measure (Vec d) :=
  volume.withDensity fun y => ENNReal.ofReal (limitDensity d e₂ F y)

/-- The averaged mass `m = 𝔼‖F(H) e₀‖²`. -/
noncomputable def avgMass (d : ℕ) (g : ℝ) (F : ℝ → ℂ) : ℝ :=
  ∫ ω, ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 ∂disorder d

/-- The disorder-averaged position law at time `t`. -/
noncomputable def avgLaw (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (x : Site d) : ℝ :=
  (avgMass d g F)⁻¹ * ∫ ω, ‖wave g F t ω x‖ ^ 2 ∂disorder d

/-- The Cesàro average of the position law over `[0,T]`. -/
noncomputable def cesaroLaw (g : ℝ) (F : ℝ → ℂ) (T : ℝ) (x : Site d) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, avgLaw g F t x

/-- The Abel average of the position law at the rate `2η`. -/
noncomputable def abelLaw (g : ℝ) (F : ℝ → ℂ) (η : ℝ) (x : Site d) : ℝ :=
  2 * η * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * η * t)) * avgLaw g F t x

/-- The mass that the weights `p` give to a set `D` of sites. -/
noncomputable def siteMass (p : Site d → ℝ) (D : Set (Site d)) : ℝ := ∑' x, D.indicator p x

/-- The diffusive quantiles of the Abel averages:
`lim_{a↓0} limsup_{η↓0} ν_η({x : √η |x| ∉ [a, 1/a]}) = 0`. -/
def AbelQuantiles (d : ℕ) (g : ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ a₀ > 0, ∀ a, 0 < a → a < a₀ → ∀ᶠ η in 𝓝[>] (0 : ℝ),
    siteMass (abelLaw (d := d) g F η) {x | √η * ‖sitePoint x‖ ∉ Set.Icc a a⁻¹} ≤ ε

/-- The diffusive quantiles of the Cesàro averages:
`lim_{a↓0} limsup_{T→∞} μ_T({x : |x|/√T ∉ [a, 1/a]}) = 0`. -/
def CesaroQuantiles (d : ℕ) (g : ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ a₀ > 0, ∀ a, 0 < a → a < a₀ → ∀ᶠ T in atTop,
    siteMass (cesaroLaw (d := d) g F T) {x | ‖sitePoint x‖ / √T ∉ Set.Icc a a⁻¹} ≤ ε

/-- The seminorm `ψ_k(s) = (𝔼‖[W_k, U_s] F(H) e₀‖²)^{1/2}`. -/
noncomputable def phaseSeminorm (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (s : ℝ) : ℝ :=
  √(∫ ω, ‖comm (phaseOp k) (evol (hamiltonian g ω) s)
      (filterOp F (hamiltonian g ω) (delta 0))‖ ^ 2 ∂disorder d)

/-- The Lorentzian-regularized Kubo--Greenwood conductivity
`σ_{η,l}(E) = π⁻¹ 𝒯(v_l Im G(E+iη) v_l Im G(E+iη))`. -/
noncomputable def conductivity (g η : ℝ) (l : Fin d) (E : ℝ) : ℝ :=
  Real.pi⁻¹ * (traceVol fun ω : Disorder d =>
    velocityOp l * imOp (resolventOp (hamiltonian g ω) (E + η * Complex.I)) *
      (velocityOp l * imOp (resolventOp (hamiltonian g ω) (E + η * Complex.I)))).re

/-- `m` is the current--current spectral measure in the direction `l`: a finite measure on `ℝ²`
with `∫ f(a) h(b) dm(a,b) = 𝒯(f(H) v_l h(H) v_l)` for all continuous `f`, `h` with compact
support. These identities determine `m`. -/
structure IsCurrentMeasure (g : ℝ) (l : Fin d) (m : Measure (ℝ × ℝ)) : Prop where
  finite : IsFiniteMeasure m
  integral_eq : ∀ f h : ℝ → ℂ, Continuous f → HasCompactSupport f → Continuous h →
    HasCompactSupport h → ∫ p, f p.1 * h p.2 ∂m =
      traceVol fun ω : Disorder d => filterOp f (hamiltonian g ω) * velocityOp l *
        (filterOp h (hamiltonian g ω) * velocityOp l)

/-- The supremum norm `‖F‖_∞`. -/
noncomputable def supNorm (F : ℝ → ℂ) : ℝ := ⨆ u, ‖F u‖

/-- The constant `C_F^{(1)} = (2π)⁻¹ ∫ |ξ| |F̂(ξ)| dξ`, `F̂(ξ) = ∫ F(u) exp(-iξu) du`. -/
noncomputable def fourierWeight (F : ℝ → ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, |ξ| * ‖∫ u : ℝ, F u * Complex.exp (-(Complex.I * ξ * u))‖

end AndersonDiffusion
