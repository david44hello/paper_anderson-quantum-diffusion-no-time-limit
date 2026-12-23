module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace IV.Compression
open scoped Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def F (η : ℝ) (B : Matrix n n ℂ) := B * (1 - (η * Complex.I) • B)⁻¹

def hs (M : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, ‖M j i‖ ^ 2

/-- The trace on the right is the imaginary part of tr ((1-P) F).
The mask can be any orthogonal projection. No invertibility of B is required. -/
def Bound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (B P : Matrix ι ι ℂ),
    B.IsHermitian → P.IsHermitian → P * P = P → ∀ η : ℝ, 0 < η →
      η * hs (F η B - F η (P * B * P)) ≤ 2 * ((1-P) * F η B).trace.im
end IV.Compression
