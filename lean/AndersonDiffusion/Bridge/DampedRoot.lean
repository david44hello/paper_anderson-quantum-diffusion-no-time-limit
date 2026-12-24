-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Bridge.DampedForms
public import AndersonDiffusion.Walk.FreeKernel
public import AndersonAC.S3.Comparators
public import AndersonAC.S3H.Fourier
public import QuantumEscape.H1Reference_v001

/-!
# The first state of the construction

The first damped resolvent of the library `AndersonAC` is `freeGreen`. If its diagonal is the
damping `ρ`, then `ρ` solves the equation for `r_init` in Section 3.1, and the reference form of the
library is the form (3.3) that `DampedPoint` uses.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Bridge

open Matrix
open OAI.Anderson (Torus sideLength)
open AndersonAC.S78 (endpointEnergy inverseEnergy normalizedInverse)
open AndersonAC.AgentS78 (initialEndpoint refForm)

variable {d m : ℕ}

theorem four_le_side (hm : 1 ≤ m) : 4 ≤ sideLength m := by
  unfold sideLength
  calc 4 = 4 ^ 1 := (pow_one 4).symm
    _ ≤ 4 ^ (20 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem free_matrix (E : ℝ) (w : ℂ) :
    Fixed.torusMatrix (d := d) (L := sideLength m) (fun _ => -E) - w • (1 : Matrix (Torus d m) (Torus d m) ℂ) =
      AndersonAC.S3.freeHopping (d := d) (L := sideLength m) - ((E : ℂ) + w) • (1 : Matrix (Torus d m) (Torus d m) ℂ) := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  unfold Fixed.torusMatrix AndersonAC.S3.freeHopping AndersonAC.S3.basisStep
  by_cases h : x = y
  · simp only [h, ite_true, mul_one]
    push_cast
    ring
  · simp only [h, ite_false, mul_zero, sub_zero, add_zero]

theorem dispersion_eq {L : ℕ} [NeZero L] (k : Fin d → ZMod L) :
    AndersonAC.S3.dispersion (AndersonAC.S3.gridAngle k) = gridDispersion k := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  unfold AndersonAC.S3.dispersion gridDispersion AndersonAC.S3.gridAngle
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rfl
  · rw [show 2 * Real.pi * (((k j).val : ℝ) - L) / L = 2 * Real.pi * ((k j).val : ℝ) / L - 2 * Real.pi by
      field_simp, Real.cos_sub_two_pi]

/-- The first damped resolvent of the construction is the free resolvent `freeGreen`. -/
theorem initial_green (hm : 1 ≤ m) {E t₀ : ℝ} {ρ : ℂ} (ht : 0 < t₀) (hρ : 0 < ρ.im) :
    (initialEndpoint d m E t₀ ρ).g = Walk.freeGreen (d := d) (L := sideLength m) E t₀ ρ := by
  have hL := four_le_side hm
  have h1 : (initialEndpoint d m E t₀ ρ).g = AndersonAC.S3.freeGreen ((E : ℂ) + t₀ * ρ) :=
    AndersonAC.S3.initialG_eq AndersonAC.S3.torusFourier_proof hL ht hρ
  have h2 := (((AndersonAC.S3.torusFourier_proof d (sideLength m) hL).1 _
    (AndersonAC.S3.resolvent_z_ne (E := E) ht hρ)).1).1
  rw [h1]
  symm
  unfold Walk.freeGreen
  apply Matrix.inv_eq_right_inv
  rw [free_matrix]
  convert h2 using 3

/-- The first damping is the average of the free propagator over the momentum grid. -/
theorem initial_root (hm : 1 ≤ m) {E t₀ : ℝ} {ρ : ℂ} (ht : 0 < t₀) (hρ : 0 < ρ.im)
    (hdiag : ∀ i, (initialEndpoint d m E t₀ ρ).g i i = ρ) :
    ρ = (∑ q : Fin d → ZMod (sideLength m), gridPropagator E t₀ ρ q) / (sideLength m : ℂ) ^ d := by
  have hL := four_le_side hm
  have h1 : (initialEndpoint d m E t₀ ρ).g = AndersonAC.S3.freeGreen ((E : ℂ) + t₀ * ρ) :=
    AndersonAC.S3.initialG_eq AndersonAC.S3.torusFourier_proof hL ht hρ
  have h2 := ((AndersonAC.S3.torusFourier_proof d (sideLength m) hL).1 _
    (AndersonAC.S3.resolvent_z_ne (E := E) ht hρ)).2 0
  have h3 := hdiag 0
  rw [h1, h2] at h3
  refine h3.symm.trans ?_
  unfold AndersonAC.S3.gridAvg
  have hc : (Fintype.card (AndersonAC.S3.Torus d (sideLength m)) : ℂ) = (sideLength m : ℂ) ^ d := by
    rw [show Fintype.card (AndersonAC.S3.Torus d (sideLength m)) = (sideLength m) ^ d from OAI.Anderson.torus_card d m]
    push_cast
    rfl
  rw [hc, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  beta_reduce
  rw [dispersion_eq]
  unfold gridPropagator
  rw [sub_add_eq_sub_sub]

/-- The energy of the first state is the form of `(Im ρ)² (1 - F₀)`. -/
theorem initial_energy (hm : 1 ≤ m) {E t₀ : ℝ} {ρ : ℂ} (ht : 0 < t₀) (hρ : 0 < ρ.im)
    (hdiag : ∀ i, (initialEndpoint d m E t₀ ρ).g i i = ρ) (f : Torus d m → ℝ) :
    endpointEnergy (initialEndpoint d m E t₀ ρ) (fun _ => ρ) t₀ f =
      f ⬝ᵥ (ρ.im ^ 2 • (1 - Walk.freeKernel (d := d) (L := sideLength m) E t₀ ρ)) *ᵥ f := by
  obtain ⟨hsym, -, hrow, -⟩ := Walk.free_kernel (d := d) (L := sideLength m) E t₀ ρ ht hρ
    (initial_root hm ht hρ hdiag)
  have hs : ∀ x y, Walk.freeKernel (d := d) (L := sideLength m) E t₀ ρ x y =
      Walk.freeKernel (d := d) (L := sideLength m) E t₀ ρ y x := fun x y => (hsym.apply x y).symm
  have hW : ρ.im ^ 2 • (1 - Walk.freeKernel (d := d) (L := sideLength m) E t₀ ρ) =
      wardForm (fun _ => ρ.im) (fun _ => ρ.im) (Walk.freeKernel (d := d) (L := sideLength m) E t₀ ρ) := by
    ext x y
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, wardForm]
    split_ifs <;> ring
  rw [hW, wardForm_quad _ _ _ hs]
  · unfold endpointEnergy AndersonAC.S78.wardEnergy normalizedInverse
    rw [initial_green hm ht hρ]
    refine congrArg (1 / 2 * ·) ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt ht.le]
    rfl
  · intro x
    rw [← Finset.mul_sum]
    simp_rw [fun y => hs y x]
    rw [hrow, mul_one]

/-- The reference form of the library `AndersonAC` is `τ X₀ + (1 - τ) (Im ρ)⁻²`, the form (3.3). -/
theorem refForm_eq (hm : 1 ≤ m) {E t₀ : ℝ} {ρ : ℂ} (ht : 0 < t₀) (hρ : 0 < ρ.im)
    (hdiag : ∀ i, (initialEndpoint d m E t₀ ρ).g i i = ρ) (τ : ℝ) (y : Torus d m → ℝ) :
    refForm d m E t₀ ρ τ y =
      τ * Walk.dualForm (ρ.im ^ 2 • (1 - Walk.freeKernel (d := d) (L := sideLength m) E t₀ ρ)) y +
        (1 - τ) * (ρ.im ^ 2)⁻¹ * ∑ x, y x ^ 2 := by
  unfold refForm
  rw [dualForm_univ _ _ (initial_energy hm ht hρ hdiag) y]
  ring

/-- For `0 ≤ τ ≤ 1` the reference form is not negative. -/
theorem refForm_nonneg {E t₀ τ : ℝ} {ρ : ℂ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (y : Torus d m → ℝ) :
    0 ≤ refForm d m E t₀ ρ τ y := by
  have hX : 0 ≤ inverseEnergy Finset.univ (endpointEnergy (initialEndpoint d m E t₀ ρ) (fun _ => ρ) t₀) y :=
    AndersonAC.AgentS78.Xof_nonneg (initialEndpoint d m E t₀ ρ) (fun _ => ρ) t₀ y
  have h2 : 0 ≤ 1 - τ := by linarith
  unfold refForm
  positivity

end AndersonDiffusion.Bridge
