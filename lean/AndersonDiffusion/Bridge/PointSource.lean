-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Bridge.Model
public import QuantumEscape.IVPsi_v001
public import QuantumEscape.IVTheorem_v001

/-!
# Corollary 6.1: the linear lower bound for a particle that starts at one site

The bound follows from Theorem III of Bruce A. Bassett, which is proved in the folder
`QuantumEscape`: at every late time a fixed fraction of the mass is at distances of order `√T / g`.
The paper deduces the corollary from its own Theorem 1.2(2).
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Bridge

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

theorem psi_eq (g t : ℝ) (ω : Disorder d) :
    IV.Time.psi g t ω = evol (hamiltonian g ω) t (delta 0) := by
  unfold IV.Time.psi evol delta
  rw [hamiltonian_eq]
  congr 3
  push_cast
  ring

theorem radius_eq (x : Site d) : IV.Time.radius x = ‖sitePoint x‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold IV.Time.radius IV.Time.coord sitePoint
  simp

/-- The mass in an annulus bounds the second moment from below, for every vector. -/
theorem moment_of_annulus (ψ : State d) {r R : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (r ^ 2 * ∑' x, (IV.Time.annulus d r R).indicator (fun y => ‖ψ y‖ ^ 2) x) ≤
      ∑' x : Site d, ENNReal.ofReal (‖sitePoint x‖ ^ 2 * ‖ψ x‖ ^ 2) := by
  have hs : Summable ((IV.Time.annulus d r R).indicator fun y => ‖ψ y‖ ^ 2) :=
    (summable_sq ψ).indicator _
  have hn : ∀ x, 0 ≤ (IV.Time.annulus d r R).indicator (fun y => ‖ψ y‖ ^ 2) x := fun x =>
    Set.indicator_nonneg (fun _ _ => by positivity) x
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (sq_nonneg r) (hn x))
    (hs.mul_left _)]
  refine ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ?_
  by_cases hx : x ∈ IV.Time.annulus d r R
  · rw [Set.indicator_of_mem hx]
    have h : r ≤ ‖sitePoint x‖ := by
      rw [← radius_eq]
      exact hx.1.le
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h 2) (by positivity)
  · rw [Set.indicator_of_notMem hx, mul_zero]
    positivity

theorem point_source_proof (hd : 3 ≤ d) :
    ∃ gd > 0, ∀ g, 0 < g → g < gd → ∃ c > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
      ENNReal.ofReal (c * T) ≤ ∫⁻ ω, ∑' x : Site d,
        ENNReal.ofReal (‖sitePoint x‖ ^ 2 *
          ‖(evol (hamiltonian g ω) T (delta 0)) x‖ ^ 2) ∂disorder d := by
  obtain ⟨a, b, p, δ, ha, -, hp, hδ, h⟩ := IV.Time.Limit.exact_theorem_IV d hd
  refine ⟨δ, hδ, fun g hg hgδ => ⟨p * (a / g) ^ 2, by positivity, max 0 (41 / g ^ 8), ?_⟩⟩
  intro T hT
  have hT0 : 0 ≤ T := (le_max_left _ _).trans hT
  have hmain := h g hg hgδ T ((le_max_right _ _).trans hT)
  let r := a * IV.Time.scale g T
  have hr : 0 ≤ r := by
    unfold r IV.Time.scale
    positivity
  have hrsq : r ^ 2 = (a / g) ^ 2 * T := by
    unfold r IV.Time.scale
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hT0]
    ring
  let mass := fun ω : Disorder d => ∑' x, (IV.Time.annulus d r (b * IV.Time.scale g T)).indicator
    (fun y => ‖IV.Time.psi g T ω y‖ ^ 2) x
  have hint : Integrable mass (disorder d) := by
    have hh := IV.Time.physical_int (d := d) g T (IV.Time.annulus d r (b * IV.Time.scale g T))
    simp_rw [IV.Time.cut_sq] at hh
    exact hh
  have hnonneg : ∀ ω, 0 ≤ mass ω := fun ω =>
    tsum_nonneg fun x => Set.indicator_nonneg (fun _ _ => by positivity) x
  calc ENNReal.ofReal (p * (a / g) ^ 2 * T)
      ≤ ENNReal.ofReal (∫ ω, r ^ 2 * mass ω ∂disorder d) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, hrsq, mul_comm p, mul_right_comm]
        exact mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = ∫⁻ ω, ENNReal.ofReal (r ^ 2 * mass ω) ∂disorder d :=
        ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (Filter.Eventually.of_forall fun ω => mul_nonneg (sq_nonneg r) (hnonneg ω))
    _ ≤ _ := by
        refine lintegral_mono fun ω => ?_
        have hh := moment_of_annulus (IV.Time.psi g T ω) (R := b * IV.Time.scale g T) hr
        rw [psi_eq] at hh
        simpa only [mass, psi_eq] using hh

end AndersonDiffusion.Bridge
