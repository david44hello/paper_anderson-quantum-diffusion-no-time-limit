-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Fixed.Approx
public import AndersonDiffusion.Fixed.DampingCommutator
public import AndersonDiffusion.Fixed.DampingImaginary
public import AndersonDiffusion.Fixed.NearSplit
public import QuantumEscape.H1Physical_v001
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# The resolvent, the loss and the active matrix on the torus

The definitions for the two tails of the true resolvent in the proof of Proposition 5.4. They are
for one potential and one set of active sites. `lossSum` is the imaginary part of the resolvent at
the sites outside a set, and `activeMatrix` is the matrix `S` of Lemma 5.3.
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {d L : ℕ}

/-- The resolvent `(H - E - it)⁻¹` on the torus, for `t ≠ 0`. Here `H - E` is `torusMatrix v`. -/
noncomputable def torusGreen [NeZero L] (v : (Fin d → ZMod L) → ℝ) (t : ℝ) :
    Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ :=
  (torusMatrix v - ((t : ℂ) * Complex.I) • (1 : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ))⁻¹

/-- The spectral weight at the sites outside `T`. -/
noncomputable def lossSum [NeZero L] (v : (Fin d → ZMod L) → ℝ) (t : ℝ) (T : Finset (Fin d → ZMod L)) : ℝ :=
  ∑ i ∈ Tᶜ, (torusGreen v t i i).im

/-- The active matrix `S = B_A (1 - R B_A)⁻¹` with `B_A` the compression of `s (H - E)⁻¹`. If `B_A` is
invertible, it is `(B_A⁻¹ - R)⁻¹`. -/
noncomputable def activeMatrix [NeZero L] (v : (Fin d → ZMod L) → ℝ) (A : Finset (Fin d → ZMod L))
    (r : (Fin d → ZMod L) → ℂ) (s : ℝ) : Matrix A A ℂ :=
  activeInverse v A s * (1 - diagonal (fun i : A => r i) * activeInverse v A s)⁻¹

end AndersonDiffusion.Fixed
