-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Quantum waves spread like heat in weakly disordered crystals, with no time limit

The definitions and the two compared theorems. This file imports Mathlib only and has open proofs, the library in
`AndersonDiffusion/` proves the theorems. `theorem_1_1` is Theorem 1.1 of the paper, and `theorem_1_2_corollary_6_1` is
Theorem 1.2 with Corollary 6.1. The disorder strength `λ` of the paper is written `g`, and its constant `ε₀` is
written `e₂`.

* **The model.** `Site d` is `ℤᵈ`, `State d` is `ℓ²(ℤᵈ)`, `Op d` is the algebra of its bounded operators. The disorder
  space is `Ω = [-1,1]^{ℤᵈ}` with the product `disorder d` of the uniform laws, and `hamiltonian g ω = H₀ + g V_ω`. For
  a self-adjoint `A`: `evol A t = exp(-i t A)`, `filterOp F A = F(A)` for `F` continuous on the spectrum, and
  `resolventOp A z = (A - z)⁻¹` for `z` outside of it.
* **The free dispersion relation** `a(q) = -2 ∑ⱼ cos qⱼ` on the momentum cell `[-π,π)ᵈ`, its energy shells with the
  `(d-1)`-dimensional Euclidean surface measure `μHE[d-1]`, the free density of states `rho0`, the diffusion constant
  `drude d E = D₀(E)` and the energy band `band d e₂ = I_d`.
* **The laws.** `wave g F t ω = exp(-itH) F(H) e₀` is the filtered wavepacket, `quenchedLaw` its normalized position law
  in the coordinates `g x / √T`, and `limitLaw` the mixture of centred Gaussian heat kernels. `avgLaw`, `cesaroLaw` and
  `abelLaw` are the averages at fixed disorder strength.
* **The conductivity** `conductivity g η l E` and the current--current spectral measure `IsCurrentMeasure`.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

/-- The sites of the lattice `ℤᵈ`. Its norm is the maximum norm `|x|_∞`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Euclidean space `ℝᵈ`. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The Hilbert space `ℓ²(ℤᵈ)`. -/
noncomputable abbrev State (d : ℕ) := lp (fun _ : Site d => ℂ) 2

/-- The bounded operators on `ℓ²(ℤᵈ)`. -/
noncomputable abbrev Op (d : ℕ) := State d →L[ℂ] State d

variable {d : ℕ}

/-- The unit vector `e_x` at the site `x`. -/
noncomputable def delta (x : Site d) : State d := lp.single 2 x (1 : ℂ)

/-- The site `x` as a point of `ℝᵈ`. Its norm is the Euclidean norm `|x|`. -/
noncomputable def sitePoint (x : Site d) : Vec d := WithLp.toLp 2 fun j => (x j : ℝ)

theorem summable_sq (ψ : State d) : Summable fun x => ‖ψ x‖ ^ 2 := by
  have h2 := (memℓp_gen_iff (p := 2) (by norm_num)).1 (lp.memℓp ψ)
  simpa using h2

theorem memlp_of_le (e : Site d ≃ Site d) (ψ : State d) (g : Site d → ℂ)
    (h : ∀ x, ‖g x‖ ≤ ‖ψ (e x)‖) : Memℓp g 2 := by
  refine (memℓp_gen_iff (p := 2) (by norm_num)).2 ?_
  have hs : Summable fun x => ‖ψ (e x)‖ ^ 2 := e.summable_iff.2 (summable_sq ψ)
  have h3 : Summable fun x => ‖g x‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun x => by positivity)
      (fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2) hs
  simpa using h3

theorem norm_sq_eq_tsum (ψ : State d) : ‖ψ‖ ^ 2 = ∑' x, ‖ψ x‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ψ

theorem norm_mk_le (e : Site d ≃ Site d) (ψ : State d) (g : Site d → ℂ)
    (h : ∀ x, ‖g x‖ ≤ ‖ψ (e x)‖) :
    ‖(⟨g, memlp_of_le e ψ g h⟩ : State d)‖ ≤ ‖ψ‖ := by
  have hs : Summable fun x => ‖ψ (e x)‖ ^ 2 := e.summable_iff.2 (summable_sq ψ)
  have h3 : ∀ x, ‖g x‖ ^ 2 ≤ ‖ψ (e x)‖ ^ 2 := fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (h x) 2
  have h4 : Summable fun x => ‖g x‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun x => by positivity) h3 hs
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum, ← e.tsum_eq fun x => ‖ψ x‖ ^ 2]
  exact h4.tsum_le_tsum h3 hs

theorem norm_mul_le_of_le_one {f : Site d → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (ψ : State d) (x : Site d) :
    ‖f x * ψ x‖ ≤ ‖ψ (Equiv.refl _ x)‖ := by
  simpa using mul_le_mul_of_nonneg_right (hf x) (norm_nonneg (ψ x))

/-- The multiplication by a function `f` with `|f| ≤ 1`. -/
noncomputable def mulOp (f : Site d → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : Op d :=
  LinearMap.mkContinuous
    { toFun := fun ψ =>
        ⟨fun x => f x * ψ x, memlp_of_le (Equiv.refl _) ψ _ (norm_mul_le_of_le_one hf ψ)⟩
      map_add' := fun ψ φ => lp.ext (funext fun x => mul_add (f x) (ψ x) (φ x))
      map_smul' := fun c ψ => lp.ext (funext fun x => mul_left_comm (f x) c (ψ x)) } 1 fun ψ =>
    (norm_mk_le (Equiv.refl _) ψ _ (norm_mul_le_of_le_one hf ψ)).trans_eq (one_mul _).symm

/-- The translation `(T_y ψ)(x) = ψ(x - y)`. -/
noncomputable def shiftOp (y : Site d) : Op d :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ⟨fun x => ψ (x - y), memlp_of_le (Equiv.subRight y) ψ _ fun _ => le_rfl⟩
      map_add' := fun _ _ => lp.ext (funext fun _ => rfl)
      map_smul' := fun _ _ => lp.ext (funext fun _ => rfl) } 1 fun ψ =>
    (norm_mk_le (Equiv.subRight y) ψ _ fun _ => le_rfl).trans_eq (one_mul _).symm

/-- The unit lattice vector `e_j`. -/
def unitSite (j : Fin d) : Site d := Pi.single j 1

/-- The nearest-neighbour operator `(H₀ ψ)(x) = -∑ⱼ (ψ(x + eⱼ) + ψ(x - eⱼ))`. -/
noncomputable def freeH (d : ℕ) : Op d :=
  -∑ j : Fin d, (shiftOp (-unitSite j) + shiftOp (unitSite j))

/-- The disorder space `Ω = [-1,1]^{ℤᵈ}`. -/
abbrev Disorder (d : ℕ) := Site d → Set.Icc (-1 : ℝ) 1

/-- The uniform probability law `½ 𝟏_{[-1,1]}(v) dv` of one site potential. -/
noncomputable def uniformSite : Measure (Set.Icc (-1 : ℝ) 1) :=
  (2⁻¹ : ℝ≥0∞) • Measure.comap Subtype.val volume

instance : IsProbabilityMeasure uniformSite := by
  constructor
  have h : Measure.comap (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) volume Set.univ = 2 := by
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe,
      Real.volume_Icc]
    norm_num
  rw [uniformSite, Measure.smul_apply, h, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The law `ℙ` of the disorder: independent uniform site potentials. -/
noncomputable def disorder (d : ℕ) : Measure (Disorder d) :=
  Measure.infinitePi fun _ : Site d => uniformSite

theorem norm_potential_le (ω : Disorder d) (x : Site d) : ‖((ω x : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact (ω x).2

/-- The random potential, `(V_ω ψ)(x) = ω_x ψ(x)`. -/
noncomputable def potentialOp (ω : Disorder d) : Op d :=
  mulOp (fun x => ((ω x : ℝ) : ℂ)) (norm_potential_le ω)

/-- The Anderson Hamiltonian `H = H₀ + g V_ω`. -/
noncomputable def hamiltonian (g : ℝ) (ω : Disorder d) : Op d :=
  freeH d + (g : ℂ) • potentialOp ω

/-- The evolution `exp(-i t A)`. It is unitary for self-adjoint `A`. -/
noncomputable def evol (A : Op d) (t : ℝ) : Op d :=
  NormedSpace.exp ((-((t : ℂ) * Complex.I)) • A)

/-- For a self-adjoint `A`: the operator `F(A)` of the continuous functional calculus if `F` is continuous on the
spectrum of `A`, and `0` if it is not. -/
noncomputable def filterOp (F : ℝ → ℂ) (A : Op d) : Op d := cfc (fun z : ℂ => F z.re) A

/-- The resolvent `(A - z)⁻¹` if `A - z` has an inverse. Lean gives `0` otherwise. -/
noncomputable def resolventOp (A : Op d) (z : ℂ) : Op d := Ring.inverse (A - z • (1 : Op d))

/-- The imaginary part `(B - B*) / (2i)` of an operator. -/
noncomputable def imOp (B : Op d) : Op d := (2 * Complex.I)⁻¹ • (B - star B)

/-- The velocity operator `(v_l ψ)(x) = -i (ψ(x + e_l) - ψ(x - e_l))`. It is `i [H, X_l]` on the domain of `X_l`. -/
noncomputable def velocityOp (l : Fin d) : Op d :=
  (-Complex.I) • (shiftOp (-unitSite l) - shiftOp (unitSite l))

/-- The trace per unit volume `𝒯(B) = 𝔼⟨e₀, B e₀⟩` of a random operator. Lean gives `0` if `⟨e₀, B e₀⟩` is not
integrable. -/
noncomputable def traceVol (B : Disorder d → Op d) : ℂ :=
  ∫ ω, ⟪delta 0, B ω (delta 0)⟫_ℂ ∂disorder d

/-- The dispersion relation `a(q) = -2 ∑ⱼ cos qⱼ`. -/
noncomputable def dispersion (q : Fin d → ℝ) : ℝ := -2 * ∑ j, Real.cos (q j)

/-- The squared speed `|v(q)|² = ∑ⱼ (2 sin qⱼ)²`, where `v = ∇a`. -/
noncomputable def speedSq (q : Fin d → ℝ) : ℝ := ∑ j, (2 * Real.sin (q j)) ^ 2

/-- The energy shell `S_E = {q ∈ [-π,π)ᵈ : a(q) = E}`. -/
def energyShell (d : ℕ) (E : ℝ) : Set (Vec d) :=
  {q | (∀ j, q j ∈ Set.Ico (-Real.pi) Real.pi) ∧ dispersion q.ofLp = E}

/-- The free density of states `ρ₀(E) = (2π)⁻ᵈ ∫_{S_E} |∇a|⁻¹ dσ`. Lean gives `0` if the integral diverges. -/
noncomputable def rho0 (d : ℕ) (E : ℝ) : ℝ :=
  ((2 * Real.pi) ^ d)⁻¹ * ∫ q in energyShell d E, (√(speedSq q.ofLp))⁻¹ ∂μHE[d - 1]

/-- The shell average `⟨|v|²⟩_{S_E} = ((2π)ᵈ ρ₀(E))⁻¹ ∫_{S_E} |v|² |∇a|⁻¹ dσ` for `ρ₀(E) > 0`. Lean gives `0` for
`ρ₀(E) = 0`. -/
noncomputable def meanSqVelocity (d : ℕ) (E : ℝ) : ℝ :=
  ((2 * Real.pi) ^ d * rho0 d E)⁻¹ *
    ∫ q in energyShell d E, speedSq q.ofLp * (√(speedSq q.ofLp))⁻¹ ∂μHE[d - 1]

/-- The rescaled Boltzmann--Drude diffusion constant `D₀(E) = 3⟨|v|²⟩ / (2π d ρ₀(E))` for `ρ₀(E) > 0`. Lean gives `0`
for `ρ₀(E) = 0`. -/
noncomputable def drude (d : ℕ) (E : ℝ) : ℝ :=
  3 * meanSqVelocity d E / (2 * Real.pi * d * rho0 d E)

/-- The open energy band `I_d` for `d ≥ 3`, with the constant `e₂ ∈ (0, 1/100)` used in dimension three. -/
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

/-- The filtered wavepacket `exp(-itH) F(H) e₀`. -/
noncomputable def wave (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (ω : Disorder d) : State d :=
  evol (hamiltonian g ω) t (filterOp F (hamiltonian g ω) (delta 0))

/-- The quenched position law of the filtered wavepacket in the coordinates `g x / √T`, for `T > 0` and `F(H) e₀ ≠ 0`.
Lean gives the zero measure for `F(H) e₀ = 0`, and it puts all mass at `0` for `T ≤ 0`. -/
noncomputable def quenchedLaw (g : ℝ) (F : ℝ → ℂ) (T : ℝ) (ω : Disorder d) : Measure (Vec d) :=
  Measure.sum fun x : Site d =>
    ENNReal.ofReal (‖wave g F T ω x‖ ^ 2 / ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2) •
      Measure.dirac ((g / √T) • sitePoint x)

/-- The density (1.5) of the limiting mixture of Gaussian heat kernels, for `d ≥ 3`, `e₂ ∈ (0, 1/100)` and a nonzero
filter `F`. -/
noncomputable def limitDensity (d : ℕ) (e₂ : ℝ) (F : ℝ → ℂ) (y : Vec d) : ℝ :=
  (∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E)⁻¹ *
    ∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E *
      (Real.exp (-‖y‖ ^ 2 / (4 * drude d E)) / (4 * Real.pi * drude d E) ^ ((d : ℝ) / 2))

/-- The limiting mixture of Gaussian heat kernels, for `d ≥ 3`, `e₂ ∈ (0, 1/100)` and a nonzero filter `F`. -/
noncomputable def limitLaw (d : ℕ) (e₂ : ℝ) (F : ℝ → ℂ) : Measure (Vec d) :=
  volume.withDensity fun y => ENNReal.ofReal (limitDensity d e₂ F y)

/-- The averaged mass `m = 𝔼‖F(H) e₀‖²`. -/
noncomputable def avgMass (d : ℕ) (g : ℝ) (F : ℝ → ℂ) : ℝ :=
  ∫ ω, ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 ∂disorder d

/-- The disorder-averaged position law at time `t`: the average of `|(exp(-itH) F(H) e₀)(x)|²`, divided by the averaged
mass `m > 0`. Lean gives `0` for `m = 0`. -/
noncomputable def avgLaw (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (x : Site d) : ℝ :=
  (avgMass d g F)⁻¹ * ∫ ω, ‖wave g F t ω x‖ ^ 2 ∂disorder d

/-- The Cesàro average of the position law over `[0,T]`, for `T > 0`. -/
noncomputable def cesaroLaw (g : ℝ) (F : ℝ → ℂ) (T : ℝ) (x : Site d) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, avgLaw g F t x

/-- The Abel average of the position law at the rate `2η`, for `η > 0`. -/
noncomputable def abelLaw (g : ℝ) (F : ℝ → ℂ) (η : ℝ) (x : Site d) : ℝ :=
  2 * η * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * η * t)) * avgLaw g F t x

/-- The mass that the summable weights `p` give to a set `D` of sites. Lean gives `0` if the sum does not converge. -/
noncomputable def siteMass (p : Site d → ℝ) (D : Set (Site d)) : ℝ := ∑' x, D.indicator p x

/-- The weights `p` form a probability law on the sites. -/
def IsLaw (p : Site d → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ HasSum p 1

/-- The diffusive quantiles of the Abel averages:
`lim_{a↓0} limsup_{η↓0} ν_η({x : √η |x| ∉ [a, 1/a]}) = 0`. It has this meaning if the averages are probability laws. -/
def AbelQuantiles (d : ℕ) (g : ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ a₀ > 0, ∀ a, 0 < a → a < a₀ → ∀ᶠ η in 𝓝[>] (0 : ℝ),
    siteMass (abelLaw (d := d) g F η) {x | √η * ‖sitePoint x‖ ∉ Set.Icc a a⁻¹} ≤ ε

/-- The diffusive quantiles of the Cesàro averages:
`lim_{a↓0} limsup_{T→∞} μ_T({x : |x|/√T ∉ [a, 1/a]}) = 0`. It has this meaning if the averages are probability laws. -/
def CesaroQuantiles (d : ℕ) (g : ℝ) (F : ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ a₀ > 0, ∀ a, 0 < a → a < a₀ → ∀ᶠ T in atTop,
    siteMass (cesaroLaw (d := d) g F T) {x | ‖sitePoint x‖ / √T ∉ Set.Icc a a⁻¹} ≤ ε

/-- The Lorentzian-regularized Kubo--Greenwood conductivity
`σ_{η,l}(E) = π⁻¹ 𝒯(v_l Im G(E+iη) v_l Im G(E+iη))`, for `η > 0`. Lean takes the real part of the trace. -/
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

/-- **Theorem 1.1** (quenched quantum diffusion with no upper limit on the time). Let `d ≥ 3` and `0 < e₂ < 1/100`, and
let `F ≠ 0` be a smooth function with compact support in the open band `I_d`. Let `g n > 0` with `g n → 0`, and let
`T n` be real times with `T n * g n ^ 2 → ∞`. The Gaussian mixture `limitLaw d e₂ F` with the density (1.5) is a
probability law, and for all large `n` the position law `quenchedLaw (g n) F (T n) ω` of the filtered wavepacket is one
for every `ω`. For every bounded continuous real `f` the integrals `∫ f d(quenchedLaw)` are measurable in `ω`, the
expectation (1.6) tends to zero, and the integrals converge in probability to `∫ f d(limitLaw)`. -/
theorem theorem_1_1 (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (F : ℝ → ℂ)
    (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) (g T : ℕ → ℝ) (hgpos : ∀ n, 0 < g n)
    (hg : Tendsto g atTop (𝓝 0)) (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop) :
    IsProbabilityMeasure (limitLaw d e₂ F) ∧
      (∀ᶠ n in atTop, ∀ ω : Disorder d, IsProbabilityMeasure (quenchedLaw (g n) F (T n) ω)) ∧
      ∀ f : Vec d → ℝ, Continuous f → (∃ C, ∀ y, |f y| ≤ C) →
        (∀ n, Measurable fun ω : Disorder d => ∫ y, f y ∂quenchedLaw (g n) F (T n) ω) ∧
        Tendsto (fun n => ∫ ω, |∫ y, f y ∂quenchedLaw (g n) F (T n) ω -
            ∫ y, f y ∂limitLaw d e₂ F| ∂disorder d) atTop (𝓝 0) ∧
          TendstoInMeasure (disorder d) (fun n ω => ∫ y, f y ∂quenchedLaw (g n) F (T n) ω) atTop
            fun _ => ∫ y, f y ∂limitLaw d e₂ F := by
  sorry

/-- **Theorem 1.2 and Corollary 6.1** (transport at a fixed disorder strength). Let `d ≥ 3` and `0 < e₂ < 1/100`. There
are a threshold `gd > 0` and a constant `c > 0`, which depend only on `d` and `e₂`, such that the following holds for
every `g` with `0 < g < gd`. A filter is a smooth function `F ≠ 0` with compact support in the open band `I_d`.
* For every filter the averaged position law `avgLaw` is a probability law at every time, `abelLaw` at every rate
  `η > 0`, and `cesaroLaw` for every `T > 0`.
* (1) For every filter the Abel averages and the Cesàro averages of the position law have diffusive quantiles, (1.8) and
  (1.9).
* (2) For every filter the averaged position laws at deterministic times are tight on the scale `√T`. There are
  `0 < c₁ < C₁` and `c₀ > 0`, which may depend on `g` and `F`, such that for all large `T` a fraction at least `c₀` of
  the mass is at distances between `c₁ √T` and `C₁ √T` (in the maximum norm), and the second moment (with the Euclidean
  norm) is at least `c₀ c₁² T`.
* (3) In every direction `l` the conductivity is at least `c g⁻²` on the whole band for all small `η > 0`, (1.10). The
  current--current spectral measure exists, is unique and gives no mass to the diagonal over the band, (1.11).
* (Corollary 6.1) There is a `c' > 0` such that the disorder-averaged second moment of a particle that starts at the
  origin is at least `c' T` for all large `T`. -/
theorem theorem_1_2_corollary_6_1 (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) :
    ∃ gd > 0, ∃ c > 0, ∀ g, 0 < g → g < gd →
      (∀ F : ℝ → ℂ, IsFilter d e₂ F → F ≠ 0 →
        ((∀ t, IsLaw (avgLaw (d := d) g F t)) ∧ (∀ η > 0, IsLaw (abelLaw (d := d) g F η)) ∧
          ∀ T > 0, IsLaw (cesaroLaw (d := d) g F T)) ∧
        (AbelQuantiles d g F ∧ CesaroQuantiles d g F) ∧
        (∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ᶠ T in atTop,
          siteMass (avgLaw (d := d) g F T) {x | R * √T < ‖x‖} ≤ ε) ∧
        ∃ c₁ C₁ c₀ : ℝ, 0 < c₁ ∧ c₁ < C₁ ∧ 0 < c₀ ∧ ∀ᶠ T in atTop,
          c₀ ≤ siteMass (avgLaw (d := d) g F T) {x | c₁ * √T ≤ ‖x‖ ∧ ‖x‖ ≤ C₁ * √T} ∧
            ENNReal.ofReal (c₀ * c₁ ^ 2 * T) ≤
              ∑' x : Site d, ENNReal.ofReal (‖sitePoint x‖ ^ 2 * avgLaw g F T x)) ∧
      (∀ l : Fin d,
        (∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ E ∈ band d e₂, c * (g ^ 2)⁻¹ ≤ conductivity g η l E) ∧
        (∃! m : Measure (ℝ × ℝ), IsCurrentMeasure (d := d) g l m) ∧
        ∀ m : Measure (ℝ × ℝ), IsCurrentMeasure (d := d) g l m → m {p | p.1 = p.2 ∧ p.2 ∈ band d e₂} = 0) ∧
      ∃ c' > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ENNReal.ofReal (c' * T) ≤ ∫⁻ ω, ∑' x : Site d,
        ENNReal.ofReal (‖sitePoint x‖ ^ 2 * ‖evol (hamiltonian g ω) T (delta 0) x‖ ^ 2) ∂disorder d := by
  sorry

end AndersonDiffusion
