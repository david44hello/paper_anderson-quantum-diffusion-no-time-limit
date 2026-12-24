-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Spatial

/-!
# Tail bounds and second moments for lattice probability weights

The quantile bound for the Euclidean distance gives lower and upper bounds for the mass of the
tails. Two bounds for the tails in the maximum norm then give a lower bound for the mass of a closed
annulus and for the Euclidean second moment. Theorem 1.2(2) uses this.
-/

@[expose] public section

namespace AndersonDiffusion.Annulus

variable {d : ℕ} {p : Site d → ℝ}

private theorem siteMass_le_add (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    {s t u : Set (Site d)} (h : s ⊆ t ∪ u) :
    siteMass p s ≤ siteMass p t + siteMass p u := by
  refine hasSum_le (fun x => ?_) (hs.summable.indicator s).hasSum
    ((hs.summable.indicator t).hasSum.add (hs.summable.indicator u).hasSum)
  have hn (v : Set (Site d)) : 0 ≤ v.indicator p x :=
    Set.indicator_apply_nonneg fun _ => hp x
  refine Set.indicator_apply_le' (fun hx => ?_) (fun _ => add_nonneg (hn t) (hn u))
  rcases h hx with ht | hu
  · rw [Set.indicator_of_mem ht]
    exact le_add_of_nonneg_right (hn u)
  · rw [Set.indicator_of_mem hu]
    exact le_add_of_nonneg_left (hn t)

/-- A Euclidean quantile of mass at least one half gives a strict lower tail
bound in the maximum norm. -/
theorem half_le_tail_of_quantile (hd : 0 < d) (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    {T a : ℝ} (hT : 0 < T) (ha : 0 < a)
    (h : siteMass p {x | ‖sitePoint x‖ / √T ∉ Set.Icc a a⁻¹} ≤ 1 / 2) :
    1 / 2 ≤ siteMass p {x | a / (2 * d) * √T < ‖x‖} := by
  have hsum : siteMass p Set.univ ≤
      siteMass p {x | ‖sitePoint x‖ / √T ∉ Set.Icc a a⁻¹} +
      siteMass p {x | a / (2 * d) * √T < ‖x‖} := by
    apply siteMass_le_add hp hs
    intro x _
    by_cases hx : ‖sitePoint x‖ / √T ∈ Set.Icc a a⁻¹
    · right
      have hroot := Real.sqrt_pos.2 hT
      have hl := ((le_div_iff₀ hroot).1 hx.1).trans (Spatial.norm_sitePoint_le x)
      change a / (2 * d) * √T < ‖x‖
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
      linarith only [hl, mul_pos ha hroot]
    · exact Or.inl hx
  have hu : siteMass p Set.univ = 1 := by rw [siteMass, Set.indicator_univ, hs.tsum_eq]
  linarith only [hsum, hu, h]

/-- Points beyond the upper quantile radius lie outside the quantile interval. -/
theorem sitePoint_tail_le_of_quantile (_hd : 0 < d) (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    {T a ε : ℝ} (hT : 0 < T) (_ha : 0 < a)
    (h : siteMass p {x | ‖sitePoint x‖ / √T ∉ Set.Icc a a⁻¹} ≤ ε) :
    siteMass p {x | a⁻¹ * √T < ‖sitePoint x‖} ≤ ε := by
  refine le_trans ?_ h
  unfold siteMass
  refine (hs.summable.indicator _).tsum_le_tsum
    (Set.indicator_le_indicator_of_subset ?_ hp) (hs.summable.indicator _)
  intro x hx hin
  exact (not_lt_of_ge ((div_le_iff₀ (Real.sqrt_pos.2 hT)).1 hin.2)) hx

private theorem moment_lower_bound (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    {r : ℝ} (hr : 0 ≤ r) {s : Set (Site d)} (h : ∀ x ∈ s, r ≤ ‖x‖) :
    ENNReal.ofReal (r ^ 2 * siteMass p s) ≤
      ∑' x : Site d, ENNReal.ofReal (‖sitePoint x‖ ^ 2 * p x) := by
  have hn (x : Site d) : 0 ≤ r ^ 2 * s.indicator p x :=
    mul_nonneg (sq_nonneg _) (Set.indicator_apply_nonneg fun _ => hp x)
  rw [siteMass, ← tsum_mul_left,
    ENNReal.ofReal_tsum_of_nonneg hn ((hs.summable.indicator s).mul_left _)]
  refine ENNReal.tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hr (norm_nonneg _)).2 ((h x hx).trans (Spatial.norm_le_norm_sitePoint x))) (hp x)
  · rw [Set.indicator_of_notMem hx, mul_zero]
    exact mul_nonneg (sq_nonneg _) (hp x)

/-- The gap between two tail masses bounds the mass in the annulus and hence
the second moment, even when the latter is infinite. -/
theorem mass_and_moment_of_tails (_hd : 0 < d) (hp : ∀ x, 0 ≤ p x) (hs : HasSum p 1)
    {c₁ C₁ c₀ T : ℝ} (hc₁ : 0 < c₁) (_hC₁ : 0 < C₁) (_hc₀ : 0 < c₀) (hT : 0 < T)
    (hlo : 2 * c₀ ≤ siteMass p {x | c₁ * √T < ‖x‖})
    (hhi : siteMass p {x | C₁ * √T < ‖x‖} ≤ c₀) :
    c₀ ≤ siteMass p {x | c₁ * √T ≤ ‖x‖ ∧ ‖x‖ ≤ C₁ * √T} ∧
      ENNReal.ofReal (c₀ * c₁ ^ 2 * T) ≤
        ∑' x : Site d, ENNReal.ofReal (‖sitePoint x‖ ^ 2 * p x) := by
  let s := {x : Site d | c₁ * √T ≤ ‖x‖ ∧ ‖x‖ ≤ C₁ * √T}
  have hsum : siteMass p {x | c₁ * √T < ‖x‖} ≤
      siteMass p s + siteMass p {x | C₁ * √T < ‖x‖} := by
    apply siteMass_le_add hp hs
    intro x hx
    rcases le_or_gt ‖x‖ (C₁ * √T) with h | h
    · exact Or.inl ⟨le_of_lt hx, h⟩
    · exact Or.inr h
  have hm : c₀ ≤ siteMass p s := by linarith only [hsum, hlo, hhi]
  refine ⟨hm, le_trans ?_ (moment_lower_bound hp hs
    (by positivity : 0 ≤ c₁ * √T) (s := s) fun _ hx => hx.1)⟩
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow, Real.sq_sqrt hT.le, mul_assoc c₀, mul_comm c₀]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end AndersonDiffusion.Annulus
