-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.FreeKernel
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Plane waves on the torus and on the lattice

A frequency `k` of the torus with `L` sites in each direction gives the momentum `2π k / L` with
coordinates in `(-π, π]`. Its phase on the lattice is periodic, and it is the plane wave on the
torus. Every small momentum is within `2π / L` of such a momentum. The proof of Proposition 3.4(2)
uses this to round `k` to a frequency of the torus.
-/

@[expose] public section

namespace AndersonDiffusion.Walk

variable {d L : ℕ}

/-- The momentum `2π k / L` with coordinates in `(-π, π]`, as a vector. -/
noncomputable def gridVec (k : Fin d → ZMod L) : Vec d :=
  WithLp.toLp 2 fun j => 2 * Real.pi * ((k j).valMinAbs : ℝ) / L

/-- The phase of `gridVec k` at a lattice site is the plane wave at its class on the torus. -/
theorem planeWave_site [NeZero L] (k : Fin d → ZMod L) (x : Site d) :
    Complex.exp (Complex.I * (dotSite (gridVec k) x : ℂ)) = planeWave k fun j => (x j : ZMod L) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  obtain ⟨n, hn⟩ : (L : ℤ) ∣ ∑ j, (k j).valMinAbs * x j - ∑ j, ((k j).val : ℤ) * ((x j : ZMod L).val : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ L).1 ?_
    push_cast
    simp
  have hn' : ∑ j, ((k j).valMinAbs : ℂ) * (x j : ℂ) =
      ∑ j, ((k j).val : ℂ) * ((x j : ZMod L).val : ℂ) + L * n := by
    have h := congrArg (Int.cast : ℤ → ℂ) hn
    push_cast at h
    linear_combination h
  have h1 : (dotSite (gridVec k) x : ℂ) = 2 * Real.pi / L * ∑ j, ((k j).valMinAbs : ℂ) * (x j : ℂ) := by
    unfold dotSite gridVec
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold planeWave
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  rw [h1, hn']
  push_cast
  field_simp

theorem planeWave_rep [NeZero L] (k q : Fin d → ZMod L) :
    Complex.exp (Complex.I * (dotSite (gridVec k) (fun j => (q j).valMinAbs) : ℂ)) = planeWave k q := by
  rw [planeWave_site]
  simp only [ZMod.coe_valMinAbs]

theorem planeWave_norm [NeZero L] (k q : Fin d → ZMod L) : ‖planeWave k q‖ = 1 := by
  rw [← planeWave_rep, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem planeWave_ne [NeZero L] (k q : Fin d → ZMod L) : planeWave k q ≠ 0 := by
  rw [← norm_ne_zero_iff, planeWave_norm]
  exact one_ne_zero

theorem planeWave_zero (k : Fin d → ZMod L) : planeWave k 0 = 1 := by
  unfold planeWave
  simp

theorem planeWave_add [NeZero L] (k q q' : Fin d → ZMod L) :
    planeWave k (q + q') = planeWave k q * planeWave k q' := by
  have h : q + q' = fun j => (((q j).valMinAbs + (q' j).valMinAbs : ℤ) : ZMod L) := by
    funext j
    push_cast
    rfl
  rw [h, ← planeWave_site, ← planeWave_rep k q, ← planeWave_rep k q', ← Complex.exp_add, ← mul_add]
  congr 2
  unfold dotSite
  push_cast
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- For `L ≥ 2` and every momentum with coordinates of size at most one there is a momentum of the torus that
differs from it by at most `2π / L` in each coordinate. -/
theorem exists_grid [NeZero L] (hL : 2 ≤ L) (q : Fin d → ℝ) (hq : ∀ j, |q j| ≤ 1) :
    ∃ k : Fin d → ZMod L, ∀ j, |2 * Real.pi * ((k j).valMinAbs : ℝ) / L - q j| ≤ 2 * Real.pi / L := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  refine ⟨fun j => (round (q j * L / (2 * Real.pi)) : ZMod L), fun j => ?_⟩
  set y : ℝ := q j * L / (2 * Real.pi) with hy
  have hr : |(round y : ℝ) - y| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round y
  have hyL : |y| ≤ L / 6 := by
    rw [hy, abs_div, abs_mul, abs_of_pos hL0, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_iff₀ (by positivity)]
    nlinarith [hq j, mul_le_mul_of_nonneg_right (hq j) hL0.le, mul_pos hL0 hpi]
  have hb := abs_le.1 hr
  have hc := abs_le.1 hyL
  have hv : (round y : ZMod L).valMinAbs = round y := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_, ?_⟩
    · have : -(L : ℝ) < (round y : ℝ) * 2 := by linarith
      exact_mod_cast this
    · have : (round y : ℝ) * 2 ≤ L := by linarith
      exact_mod_cast this
  change |2 * Real.pi * ((round y : ZMod L).valMinAbs : ℝ) / L - q j| ≤ 2 * Real.pi / L
  rw [hv]
  have he : 2 * Real.pi * (round y : ℝ) / L - q j = 2 * Real.pi / L * ((round y : ℝ) - y) := by
    rw [hy]
    field_simp
  rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / L)]
  exact mul_le_of_le_one_right (by positivity) (by linarith)

end AndersonDiffusion.Walk
