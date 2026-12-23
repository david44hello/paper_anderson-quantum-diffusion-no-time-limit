-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Lattice

/-!
# Covariant and bounded random operators, the Green function

The families of operators for which Section 1.1 defines the trace per unit volume: they are
covariant under translations and bounded. `green` is the matrix entry `G(z)_{xy}` of the resolvent.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

instance : IsProbabilityMeasure (disorder d) := by unfold disorder; infer_instance

/-- The shifted disorder `(τ_y ω)_x = ω_{x - y}`. -/
def shiftDisorder (y : Site d) (ω : Disorder d) : Disorder d := fun x => ω (x - y)

/-- The Green function `G(z)_{xy}` of `A`. -/
noncomputable def green (A : Op d) (z : ℂ) (x y : Site d) : ℂ := (resolventOp A z (delta y)) x

/-- A random operator `B` is covariant: `T_y* B(ω) T_y = B(τ_{-y} ω)` for all sites `y`. -/
def IsCovariant (B : Disorder d → Op d) : Prop :=
  ∀ y ω, shiftOp (-y) * B ω * shiftOp y = B (shiftDisorder (-y) ω)

/-- A bounded random operator: measurable matrix entries and a deterministic norm bound. -/
def IsBoundedRandom (B : Disorder d → Op d) : Prop :=
  (∀ x y, Measurable fun ω => (B ω (delta y)) x) ∧ ∃ C : ℝ, ∀ ω, ‖B ω‖ ≤ C

end AndersonDiffusion
