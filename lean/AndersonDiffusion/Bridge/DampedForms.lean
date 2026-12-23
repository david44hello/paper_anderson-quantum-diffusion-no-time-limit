-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.RowForms
public import AndersonDiffusion.Defs.Finite
public import AndersonAC.S78.Definitions

/-!
# The two duals of a quadratic form agree

The library `AndersonAC` writes an energy as a function on all sites and its dual as
`inverseEnergy`. Section 3 of this library writes the energy as the form of a matrix on the active
sites and its dual as `dualForm`. Both duals are the same number.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Bridge

open Matrix
open AndersonAC.S78 (inverseEnergy)

/-- For a symmetric `F` with the Ward identity `q = F p` the form of `wardForm` is the energy of the
differences. -/
theorem wardForm_quad {n : Type*} [Fintype n] [DecidableEq n] (p q : n → ℝ) (F : Matrix n n ℝ)
    (hF : ∀ i j, F i j = F j i) (hq : ∀ i, q i = ∑ j, p j * F j i) (f : n → ℝ) :
    f ⬝ᵥ wardForm p q F *ᵥ f = 1 / 2 * ∑ i, ∑ j, p i * p j * F i j * (f i - f j) ^ 2 := by
  have h1 : f ⬝ᵥ wardForm p q F *ᵥ f =
      ∑ i, p i * q i * f i ^ 2 - ∑ i, ∑ j, p i * p j * F i j * (f i * f j) := by
    simp only [dotProduct, Matrix.mulVec, wardForm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, p i * q i * f i ^ 2 = ∑ i, ∑ j, p i * p j * F i j * f i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq i, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hF j i]; ring
  have h3 : ∑ i, ∑ j, p i * p j * F i j * f j ^ 2 = ∑ i, ∑ j, p i * p j * F i j * f i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hF j i]; ring
  have h4 : ∑ i, ∑ j, p i * p j * F i j * (f i - f j) ^ 2 =
      ∑ i, ∑ j, p i * p j * F i j * f i ^ 2 + ∑ i, ∑ j, p i * p j * F i j * f j ^ 2 -
        2 * ∑ i, ∑ j, p i * p j * F i j * (f i * f j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h4, h3]
  ring

/-- If the energy `D` is the form of the matrix `W` on the active sites, then the two duals
agree. -/
theorem dualForm_active {ι : Type} (A : Finset ι) (D : (ι → ℝ) → ℝ) (W : Matrix A A ℝ)
    (hW : ∀ f : ι → ℝ, D f = (fun i : A => f i) ⬝ᵥ W *ᵥ (fun i : A => f i)) (y : ι → ℝ) :
    Walk.dualForm W (fun i : A => y i) = inverseEnergy A D y := by
  classical
  unfold Walk.dualForm inverseEnergy
  congr 1
  ext t
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun i => if h : i ∈ A then f ⟨i, h⟩ else 0, ?_⟩
    have he : (fun i : A => (if h : (i : ι) ∈ A then f ⟨i, h⟩ else 0)) = f := by
      funext i
      simp [i.2]
    simp only [hW, he]
    rw [← Finset.sum_coe_sort A]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by simp [i.2]
  · rintro ⟨f, rfl⟩
    refine ⟨fun i : A => f i, ?_⟩
    simp only [hW]
    rw [← Finset.sum_coe_sort A]
    rfl

/-- If the energy `D` is the form of the matrix `W` on all sites, then the two duals agree. -/
theorem dualForm_univ {ι : Type} [Fintype ι] (D : (ι → ℝ) → ℝ) (W : Matrix ι ι ℝ)
    (hW : ∀ f : ι → ℝ, D f = f ⬝ᵥ W *ᵥ f) (y : ι → ℝ) :
    Walk.dualForm W y = inverseEnergy Finset.univ D y := by
  unfold Walk.dualForm inverseEnergy
  simp only [hW]
  rfl

end AndersonDiffusion.Bridge
