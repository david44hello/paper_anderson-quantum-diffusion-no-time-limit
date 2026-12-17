-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# The lattice `ℤᵈ`, the Hilbert space `ℓ²(ℤᵈ)` and its basic operators

`Site d` is `ℤᵈ`, `State d` is the complex Hilbert space `ℓ²(ℤᵈ)`, `Op d` is the algebra of its
bounded operators and `delta x` is the unit vector at the site `x`.

`shiftOp y` is the translation `(T_y ψ)(x) = ψ(x - y)`, `mulOp f` is the multiplication by a
function `f` with `|f| ≤ 1`, and `phaseOp k` is the multiplication by `x ↦ exp(i k·x)`.
`freeH d` is the nearest-neighbour operator `(H₀ ψ)(x) = -∑ⱼ (ψ(x + eⱼ) + ψ(x - eⱼ))`.
-/

@[expose] public section

namespace AndersonDiffusion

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

/-- The pairing `k·x`. -/
noncomputable def dotSite (k : Vec d) (x : Site d) : ℝ := ∑ j, k j * (x j : ℝ)

/-- The graph norm `|x|₁`. -/
noncomputable def siteNormOne (x : Site d) : ℝ := ∑ j, |(x j : ℝ)|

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

theorem norm_phase_le (k : Vec d) (x : Site d) :
    ‖Complex.exp (Complex.I * (dotSite k x : ℂ))‖ ≤ 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- The spatial phase `(W_k ψ)(x) = exp(i k·x) ψ(x)`. -/
noncomputable def phaseOp (k : Vec d) : Op d :=
  mulOp (fun x => Complex.exp (Complex.I * (dotSite k x : ℂ))) (norm_phase_le k)

/-- The unit lattice vector `e_j`. -/
def unitSite (j : Fin d) : Site d := Pi.single j 1

/-- The nearest-neighbour operator `(H₀ ψ)(x) = -∑ⱼ (ψ(x + eⱼ) + ψ(x - eⱼ))`. -/
noncomputable def freeH (d : ℕ) : Op d :=
  -∑ j : Fin d, (shiftOp (-unitSite j) + shiftOp (unitSite j))

/-- The commutator `[A, B] = AB - BA`. -/
noncomputable def comm (A B : Op d) : Op d := A * B - B * A

end AndersonDiffusion
