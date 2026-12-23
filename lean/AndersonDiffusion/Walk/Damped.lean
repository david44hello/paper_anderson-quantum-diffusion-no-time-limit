-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Finite

/-!
# The damped matrix of the active sites

`dampedMatrix H A r η` is the matrix `S = (B_A⁻¹ - R)⁻¹` of Proposition 2.3, and `extendZero` is the
extension `P* S P` by zero to all sites.
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open Matrix

/-- The damped matrix `S = B_A (1 - R B_A)⁻¹` on the active sites, where `B_A` is the compression of `η H⁻¹`, for
invertible `H` and `1 - R B_A`. It is `(B_A⁻¹ - R)⁻¹` if `B_A` has an inverse. The argument `H` stands for `H - E`. -/
noncomputable def dampedMatrix {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (A : Finset n)
    (r : n → ℂ) (η : ℝ) : Matrix A A ℂ :=
  let BA : Matrix A A ℂ := ((η : ℂ) • H⁻¹).submatrix Subtype.val Subtype.val
  BA * (1 - diagonal (fun i : A => r i) * BA)⁻¹

/-- A matrix on the active sites, extended by zero. -/
noncomputable def extendZero {n : Type} [DecidableEq n] (A : Finset n) (S : Matrix A A ℂ) : Matrix n n ℂ :=
  fun i j => if h : i ∈ A ∧ j ∈ A then S ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

end AndersonDiffusion.Walk
