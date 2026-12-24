-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements
public import AndersonDiffusion.Fixed.EnergyMean
public import AndersonDiffusion.Fixed.AbelResolvent
public import AndersonDiffusion.Fixed.AbelScale
public import AndersonDiffusion.Proofs.PositiveMass

/-!
# Theorem 1.2(1) for the Abel averages

`abel_quantiles` proves the limit (1.8) at every small fixed disorder strength, for all filters at
once. It is deduced from the limit (5.1) along `η = u/4^m`, as in the last step of the proof of
Proposition 5.4.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Fixed

open MeasureTheory Filter Topology Set

/-- A compact set in the band lies in a closed interval inside the band. -/
theorem band_interval (d : ℕ) {e₂ : ℝ} (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) {K : Set ℝ} (hK : IsCompact K)
    (hKb : K ⊆ band d e₂) : ∃ a b : ℝ, a < b ∧ K ⊆ Icc a b ∧ Icc a b ⊆ band d e₂ := by
  obtain ⟨lo, hi, hlt, hb⟩ : ∃ lo hi : ℝ, lo < hi ∧ band d e₂ = Ioo lo hi := by
    unfold band
    split_ifs
    · exact ⟨_, _, by linarith [he₂.1], rfl⟩
    · exact ⟨_, _, by linarith, rfl⟩
  rw [hb] at hKb ⊢
  rcases K.eq_empty_or_nonempty with h | h
  · subst h
    refine ⟨(3 * lo + hi) / 4, (lo + 3 * hi) / 4, by linarith, empty_subset _, fun x hx => ?_⟩
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · obtain ⟨x, hx⟩ := hK.exists_isLeast h
    obtain ⟨y, hy⟩ := hK.exists_isGreatest h
    have h1 := (hKb hx.1).1
    have h2 := (hKb hy.1).2
    have h3 := hx.2 hy.1
    refine ⟨(lo + x) / 2, (y + hi) / 2, by linarith, fun z hz => ?_, fun z hz => ?_⟩
    · exact ⟨by linarith [hx.2 hz], by linarith [hy.2 hz]⟩
    · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- The diffusive quantiles (1.8) of the Abel averages at every small fixed disorder strength. -/
theorem abel_quantiles (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) :
    ∃ gd > 0, ∀ g : ℝ, 0 < g → g < gd → ∀ F : ℝ → ℂ, IsFilter d e₂ F → F ≠ 0 → AbelQuantiles d g F := by
  obtain ⟨gd, hgd, hgd1, H⟩ := energy_mean hd e₂ he₂
  refine ⟨gd, hgd, fun g hg hlt F hF hF0 ε hε => ?_⟩
  have hg1 : g ≤ 1 := hlt.le.trans hgd1
  have hmass := mass_positive_proof hd e₂ he₂ g F hF hF0
  obtain ⟨a₁, b₁, hab, hsupp, hband⟩ := band_interval d he₂ hF.compact hF.support
  obtain ⟨C, hC, hres⟩ := abel_resolvent (d := d) g hg hg1 F hF.toIsTestFunction hmass a₁ b₁ hab hsupp
  obtain ⟨a₀, ha₀, hmean⟩ := H g hg hlt a₁ b₁ hab hband (ε / (8 * C)) (by positivity)
  refine ⟨a₀, ha₀, fun a ha haa => ?_⟩
  have hroot : Tendsto (fun m => √(IV.eta g m)) atTop (𝓝 0) := by
    simpa using (eta_tendsto g).sqrt
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 ((hmean a ha haa).and
    ((hroot.eventually (ge_mem_nhds (show 0 < ε / (8 * C) by positivity))).and
      ((eta_tendsto g).eventually (ge_mem_nhds one_pos))))
  filter_upwards [choose_scale hg m₁] with η ⟨m, hm, h1, h2⟩
  obtain ⟨hmean, hsq, hs1⟩ := hm₁ m hm
  have hs := IV.eta_pos hg m
  set s := IV.eta g m
  set D : Set (Site d) := {x | √η * ‖sitePoint x‖ ∉ Icc a a⁻¹} with hD
  have hsplit : ∀ x ∈ D, √s * ‖sitePoint x‖ < a ∨ (2 * a)⁻¹ < √s * ‖sitePoint x‖ := by
    intro x hx
    have g1 : √s ≤ √η := Real.sqrt_le_sqrt h1
    have g2 : √η ≤ 2 * √s := by
      calc √η ≤ √(4 * s) := Real.sqrt_le_sqrt h2
        _ = 2 * √s := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hn := norm_nonneg (sitePoint x)
    by_cases h : a ≤ √η * ‖sitePoint x‖
    · right
      have h3 : a⁻¹ < √η * ‖sitePoint x‖ := by
        by_contra h4
        exact hx ⟨h, not_lt.1 h4⟩
      have h5 := h3.trans_le (mul_le_mul_of_nonneg_right g2 hn)
      rw [mul_inv]
      linarith
    · left
      exact (mul_le_mul_of_nonneg_right g1 hn).trans_lt (not_le.1 h)
  have hE := hmean D hsplit
  have hR := hres s hs hs1 D
  have hS := abel_scale g F hF.toIsTestFunction hmass s η hs h1 h2 D
  have e1 := mul_le_mul_of_nonneg_left hE hC.le
  have e2 := mul_le_mul_of_nonneg_left hsq hC.le
  have e3 : C * (ε / (8 * C)) = ε / 8 := by field_simp
  rw [e3] at e1 e2
  linarith

end AndersonDiffusion.Fixed
