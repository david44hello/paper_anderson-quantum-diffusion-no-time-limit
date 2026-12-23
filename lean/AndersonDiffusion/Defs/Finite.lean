-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite matrices and the finite momentum grid

The finite-volume identities of the paper are statements on finite matrices. `hsSq M` is the squared
Hilbert--Schmidt norm, `cayley ζ B = B (1 - ζ B)⁻¹` is the function `f_ζ(u) = u/(1 - ζ u)` of a
matrix (Section 2.3), `wardForm p q F = diag(p q) - diag(p) F diag(p)` is the Ward Laplacian (2.2),
and `mTau τ f` is the function `m_τ` of (3.6), written with the eigenvalue `f` of the kernel `F₀`.
-/

@[expose] public section

namespace AndersonDiffusion

open Matrix

/-- The squared Hilbert--Schmidt norm. -/
noncomputable def hsSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖M i j‖ ^ 2

/-- The matrix function `f_ζ(B) = B (1 - ζ B)⁻¹` if `1 - ζ B` has an inverse. Lean gives `0` otherwise. -/
noncomputable def cayley {n : Type*} [Fintype n] [DecidableEq n] (ζ : ℂ) (B : Matrix n n ℂ) :
    Matrix n n ℂ := B * (1 - ζ • B)⁻¹

/-- The Ward Laplacian `diag(p q) - diag(p) F diag(p)`. -/
def wardForm {n : Type*} [DecidableEq n] (p q : n → ℝ) (F : Matrix n n ℝ) :
    Matrix n n ℝ := fun i j => (if i = j then p i * q i else 0) - p i * F i j * p j

/-- The eigenvalue `m_τ = (1 - f)/(τ + (1 - τ)(1 - f))`, for `τ ∈ (0, 1]` and `f ≤ 1`. -/
noncomputable def mTau (τ f : ℝ) : ℝ := (1 - f) / (τ + (1 - τ) * (1 - f))

/-- The dispersion relation on the momentum grid `(2π/L)(ℤ/L)ᵈ`. -/
noncomputable def gridDispersion {d L : ℕ} (n : Fin d → ZMod L) : ℝ :=
  -2 * ∑ j, Real.cos (2 * Real.pi * ((n j).val : ℝ) / L)

/-- The free propagator `R(q) = (a(q) - E - t₀ r)⁻¹` on the momentum grid, for `t₀ Im r ≠ 0`. -/
noncomputable def gridPropagator {d L : ℕ} (E t₀ : ℝ) (r : ℂ) (n : Fin d → ZMod L) : ℂ :=
  ((gridDispersion n : ℂ) - E - t₀ * r)⁻¹

/-- The symbol `F̂₀(k) = (t₀/N) ∑_q R(q) conj R(q - k)`. -/
noncomputable def gridSymbol {d L : ℕ} [NeZero L] (E t₀ : ℝ) (r : ℂ) (k : Fin d → ZMod L) : ℂ :=
  (t₀ : ℂ) / (L : ℂ) ^ d *
    ∑ q, gridPropagator E t₀ r q * (starRingEnd ℂ) (gridPropagator E t₀ r (q - k))

end AndersonDiffusion
