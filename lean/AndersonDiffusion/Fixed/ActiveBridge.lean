-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Fixed.TorusMean
public import QuantumEscape.IVSchur_v001
public import AndersonDiffusion.ActiveTails.Main

/-!
# The active matrix of the finite construction

The operator `H - E` on the torus is `torusMatrix v` with `v x = g ω_x - E`. For the final state of
a completed run the matrix `activeMatrix v A r s` of `Fixed.Tails` is `s g`, where `g` is the damped
resolvent of that state. So Lemma 5.3 gives the bounds that `fixed_far` and `fixed_near` use.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Fixed

open Matrix
open OAI.Anderson (Torus TorusConfiguration sideLength periodicHamiltonian)
open AndersonAC.S78 (Endpoint IsDampedEndpoint)

variable {d m : ℕ}

/-- The diagonal of `H - E`. -/
noncomputable def shiftedPotential (g E : ℝ) (ω : TorusConfiguration d m) (x : Torus d m) : ℝ := g * (ω x : ℝ) - E

theorem shiftedPotential_le {g E M : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (hE : |E| ≤ M) (ω : TorusConfiguration d m)
    (x : Torus d m) : |shiftedPotential g E ω x| ≤ 1 + M := by
  refine (abs_sub _ _).trans (add_le_add ?_ hE)
  rw [abs_mul, abs_of_nonneg hg.1]
  exact (mul_le_mul hg.2 (abs_le.2 (ω x).2) (abs_nonneg _) zero_le_one).trans (one_mul _).le

theorem torusMatrix_eq (g E : ℝ) (ω : TorusConfiguration d m) :
    torusMatrix (shiftedPotential g E ω) = periodicHamiltonian g ω - (E : ℂ) • 1 := by
  ext x y
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  unfold torusMatrix periodicHamiltonian shiftedPotential OAI.Anderson.torusBasisVector
  by_cases h : x = y
  · simp only [h, ite_true, smul_eq_mul, mul_one]
    push_cast
    ring
  · simp only [h, ite_false, smul_eq_mul, mul_zero, sub_zero]

theorem torusGreen_eq (g E t : ℝ) (ω : TorusConfiguration d m) (x y : Torus d m) :
    torusGreen (shiftedPotential g E ω) t x y = torusEntry g E t ω x y := by
  unfold torusGreen torusEntry AndersonAC.S9.matrixResolvent
  rw [torusMatrix_eq, add_smul, sub_sub]

theorem lossSum_eq (g E t : ℝ) (ω : TorusConfiguration d m) (T : Finset (Torus d m)) :
    lossSum (shiftedPotential g E ω) t T = ∑ i ∈ Tᶜ, torusIm g E t ω i := by
  unfold lossSum torusIm
  simp_rw [torusGreen_eq]

theorem trace_eq (g E t : ℝ) (ω : TorusConfiguration d m) :
    (torusGreen (shiftedPotential g E ω) t).trace.im = ∑ i, torusIm g E t ω i := by
  unfold Matrix.trace torusIm
  rw [Complex.im_sum]
  simp_rw [Matrix.diag_apply, torusGreen_eq]

section Active

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `X (1 - r X)⁻¹ = s g` for an invertible `S`, `X = s S⁻¹` and `(S - s r) g = 1`. -/
theorem damped_resolvent (S G : Matrix n n ℂ) (r : n → ℂ) (s : ℂ) (hS : IsUnit S)
    (hG : (S - s • diagonal r) * G = 1) :
    (s • S⁻¹) * (1 - diagonal r * (s • S⁻¹))⁻¹ = s • G := by
  have hdet := (Matrix.isUnit_iff_isUnit_det S).1 hS
  have h1 : 1 - diagonal r * (s • S⁻¹) = (S - s • diagonal r) * S⁻¹ := by
    rw [sub_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : (1 - diagonal r * (s • S⁻¹))⁻¹ = S * G := by
    apply Matrix.inv_eq_right_inv
    rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc S⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, hG]
  rw [h2, Matrix.smul_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- The Ward identity bounds the Hilbert--Schmidt norm of the damped inverse. -/
theorem damped_hsSq (S G : Matrix n n ℂ) (hS : S.IsHermitian) (r : n → ℂ) {s p Q : ℝ} (hs : 0 < s) (hp : 0 < p)
    (hr : ∀ i, p ≤ (r i).im) (hG : (S - (s : ℂ) • diagonal r) * G = 1) (hQ : ∀ i, ‖G i i‖ ≤ Q) :
    hsSq ((s : ℂ) • G) ≤ Q / p * s * Fintype.card n := by
  have hinv : (S - (s : ℂ) • diagonal r)⁻¹ = G := Matrix.inv_eq_right_inv hG
  have hw : ∀ i, s * ∑ j, ‖G j i‖ ^ 2 ≤ Q / p := by
    intro i
    have h := AndersonAC.SolS9.weighted_ward_diag S hS s hs r (fun i => hp.trans_le (hr i)) i
    rw [hinv] at h
    rw [le_div_iff₀ hp]
    calc (s * ∑ j, ‖G j i‖ ^ 2) * p = s * ∑ j, p * ‖G j i‖ ^ 2 := by
          rw [mul_assoc, Finset.sum_mul]
          simp_rw [mul_comm p]
      _ ≤ s * ∑ j, (r j).im * ‖G j i‖ ^ 2 := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hr j) (by positivity)) hs.le
      _ = (G i i).im := h.symm
      _ ≤ Q := (Complex.im_le_norm _).trans (hQ i)
  unfold hsSq
  rw [Finset.sum_comm]
  calc ∑ i, ∑ j, ‖((s : ℂ) • G) j i‖ ^ 2 = ∑ i, s * (s * ∑ j, ‖G j i‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
        ring
    _ ≤ ∑ _i : n, s * (Q / p) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw i) hs.le
    _ = Q / p * s * Fintype.card n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end Active

/-- What the final state `z` of a completed run says about the operator `B = H - E`. -/
structure FinalState (v : Torus d m → ℝ) (z : Endpoint (Torus d m)) (r : Torus d m → ℂ) (s p P Q : ℝ) : Prop where
  unit : IsUnit (torusMatrix v)
  terminal : IsUnit (AndersonAC.S9.compress z.activeᶜ (torusMatrix v))
  schur : z.M.submatrix (fun i : z.active => i.val) (fun i : z.active => i.val) =
    AndersonAC.SolS78.activeSchur (torusMatrix v) z.active
  damped : IsDampedEndpoint z r s
  damping : ∀ i ∈ z.active, p ≤ (r i).im ∧ ‖r i‖ ≤ P
  diag : ∀ i ∈ z.active, ‖z.g i i‖ ≤ Q

variable {v : Torus d m → ℝ} {z : Endpoint (Torus d m)} {r : Torus d m → ℂ} {s p P Q : ℝ}

theorem FinalState.active_eq (h : FinalState v z r s p P Q) :
    activeMatrix v z.active r s = (s : ℂ) • z.g.submatrix (fun i : z.active => i.val) (fun i : z.active => i.val) := by
  obtain ⟨hS, hSi⟩ := IV.Compression.restrict_real (torusMatrix v) z.active h.unit h.terminal
  have hX : activeInverse v z.active s =
      (s : ℂ) • (AndersonAC.SolS78.activeSchur (torusMatrix v) z.active)⁻¹ := by
    rw [hSi]
    rfl
  have hG := h.damped.2.2.1
  rw [h.schur] at hG
  unfold activeMatrix
  rw [hX]
  exact damped_resolvent _ _ _ _ hS hG

theorem FinalState.active_apply (h : FinalState v z r s p P Q) (i j : z.active) :
    activeMatrix v z.active r s i j = IV.activeS s z i j := by
  rw [h.active_eq]
  rfl

theorem FinalState.hsSq_le (h : FinalState v z r s p P Q) (hs : 0 < s) (hp : 0 < p) (hQ : 0 ≤ Q) :
    hsSq (activeMatrix v z.active r s) ≤ Q / p * s * (sideLength m : ℝ) ^ d := by
  have hG := h.damped.2.2.1
  have hH : (z.M.submatrix (fun i : z.active => i.val) (fun i : z.active => i.val)).IsHermitian := by
    apply Matrix.IsHermitian.submatrix
    ext i j
    obtain ⟨he, hi⟩ := h.damped.1 j i
    simp [Matrix.conjTranspose_apply, ← he, Complex.conj_eq_iff_im, hi]
  rw [h.active_eq]
  refine (damped_hsSq _ _ hH _ hs hp (fun i => (h.damping i i.2).1) hG fun i => h.diag i i.2).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Fintype.card_coe]
  have := Finset.card_le_univ z.active
  rw [OAI.Anderson.torus_card] at this
  exact_mod_cast this

/-- The far tail of the active matrix in the form of `fixed_far`. -/
theorem FinalState.far_sum (h : FinalState v z r s p P Q) {D : ℝ}
    (hD : ∀ k : Fin d, (1 / s) * ∑ i ∈ z.active, ∑ j ∈ z.active,
      (|(i k - j k).valMinAbs| : ℝ) ^ 2 * ‖IV.activeS s z i j‖ ^ 2 ≤ D) :
    s⁻¹ * ∑ l : Fin d, ∑ i : z.active, ∑ j : z.active,
      ((i.1 l - j.1 l).valMinAbs : ℝ) ^ 2 * ‖activeMatrix v z.active r s i j‖ ^ 2 ≤ d * D := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ => (le_of_eq ?_).trans (hD k)).trans (by simp)
  rw [one_div]
  congr 1
  simp_rw [h.active_apply, sq_abs]
  rw [← Finset.sum_coe_sort z.active]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_coe_sort z.active]

/-- The near tail of the active matrix in the form of `fixed_near`. -/
theorem FinalState.near_sum (h : FinalState v z r s p P Q) (hs : 0 < s) {D : ℝ} (T : Finset (Torus d m))
    (hD : (1 / s) * ∑ i ∈ z.active ∩ T, ∑ j ∈ z.active ∩ T, ‖IV.activeS s z i j‖ ^ 2 ≤ D) :
    ∑ i : z.active, ∑ j : z.active,
      (if i.1 ∈ T ∧ j.1 ∈ T then ‖activeMatrix v z.active r s i j‖ ^ 2 else 0) ≤ s * D := by
  have h1 : ∑ i : z.active, ∑ j : z.active,
      (if i.1 ∈ T ∧ j.1 ∈ T then ‖activeMatrix v z.active r s i j‖ ^ 2 else 0) =
      ∑ i ∈ z.active ∩ T, ∑ j ∈ z.active ∩ T, ‖IV.activeS s z i j‖ ^ 2 := by
    simp_rw [h.active_apply]
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter, ← Finset.sum_coe_sort z.active]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [Finset.sum_filter, ← Finset.sum_coe_sort z.active]
      simp only [hi, true_and]
    · simp only [hi, false_and, ite_false, Finset.sum_const_zero]
  rw [h1]
  rw [one_div, inv_mul_le_iff₀ hs] at hD
  exact hD

end AndersonDiffusion.Fixed
