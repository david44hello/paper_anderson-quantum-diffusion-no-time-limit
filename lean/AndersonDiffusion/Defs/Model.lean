-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Lattice
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Probability.ProductMeasure

/-!
# The Anderson model with uniform site potentials

The disorder space is `Ω = [-1,1]^{ℤᵈ}` with the product `disorder d` of the uniform laws on
`[-1,1]`. The Hamiltonian at disorder strength `g` is `hamiltonian g ω = H₀ + g V_ω`.

For a bounded operator `A`: `evol A t = exp(-i t A)`, `filterOp F A = F(A)` (the continuous
functional calculus of the self-adjoint operator `A`), and `resolventOp A z = (A - z)⁻¹`.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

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

instance : IsProbabilityMeasure (disorder d) := by unfold disorder; infer_instance

/-- The shifted disorder `(τ_y ω)_x = ω_{x - y}`. -/
def shiftDisorder (y : Site d) (ω : Disorder d) : Disorder d := fun x => ω (x - y)

theorem norm_potential_le (ω : Disorder d) (x : Site d) : ‖((ω x : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact (ω x).2

/-- The random potential, `(V_ω ψ)(x) = ω_x ψ(x)`. -/
noncomputable def potentialOp (ω : Disorder d) : Op d :=
  mulOp (fun x => ((ω x : ℝ) : ℂ)) (norm_potential_le ω)

/-- The Anderson Hamiltonian `H = H₀ + g V_ω`. -/
noncomputable def hamiltonian (g : ℝ) (ω : Disorder d) : Op d :=
  freeH d + (g : ℂ) • potentialOp ω

/-- The unitary evolution `exp(-i t A)`. -/
noncomputable def evol (A : Op d) (t : ℝ) : Op d :=
  NormedSpace.exp ((-((t : ℂ) * Complex.I)) • A)

/-- The operator `F(A)` of the continuous functional calculus of a self-adjoint `A`. -/
noncomputable def filterOp (F : ℝ → ℂ) (A : Op d) : Op d := cfc (fun z : ℂ => F z.re) A

/-- The resolvent `(A - z)⁻¹`. -/
noncomputable def resolventOp (A : Op d) (z : ℂ) : Op d := Ring.inverse (A - z • (1 : Op d))

/-- The Green function `G(z)_{xy}` of `A`. -/
noncomputable def green (A : Op d) (z : ℂ) (x y : Site d) : ℂ := (resolventOp A z (delta y)) x

/-- The imaginary part `(B - B*) / (2i)` of an operator. -/
noncomputable def imOp (B : Op d) : Op d := (2 * Complex.I)⁻¹ • (B - star B)

/-- The velocity operator `v_l = i [H, X_l]`, `(v_l ψ)(x) = -i (ψ(x + e_l) - ψ(x - e_l))`. -/
noncomputable def velocityOp (l : Fin d) : Op d :=
  (-Complex.I) • (shiftOp (-unitSite l) - shiftOp (unitSite l))

/-- The trace per unit volume `𝒯(B) = 𝔼⟨e₀, B e₀⟩` of a random operator. -/
noncomputable def traceVol (B : Disorder d → Op d) : ℂ :=
  ∫ ω, ⟪delta 0, B ω (delta 0)⟫_ℂ ∂disorder d

/-- A random operator `B` is covariant: `T_y* B(ω) T_y = B(τ_{-y} ω)` for all sites `y`. -/
def IsCovariant (B : Disorder d → Op d) : Prop :=
  ∀ y ω, shiftOp (-y) * B ω * shiftOp y = B (shiftDisorder (-y) ω)

/-- A bounded random operator: measurable matrix entries and a deterministic norm bound. -/
def IsBoundedRandom (B : Disorder d → Op d) : Prop :=
  (∀ x y, Measurable fun ω => (B ω (delta y)) x) ∧ ∃ C : ℝ, ∀ ω, ‖B ω‖ ≤ C

end AndersonDiffusion
