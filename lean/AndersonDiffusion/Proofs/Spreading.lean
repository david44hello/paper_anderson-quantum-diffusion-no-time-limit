-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Recurrence

/-!
# Theorem 1.2(2): the positive diffusive fraction and the second moment

If the position law at a large time `T` were concentrated at distances much smaller than `√T`, then
by the subadditivity of Lemma 4.4 the same would hold on a longer time interval, against the
limit (1.9). So a fixed fraction of the mass is at distances of order `√T`, and the second moment is
at least a constant times `T`.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace Scale
open Fields Spatial Averaged Annulus Set
variable {g : ℝ} {F : ℝ → ℂ}

/-- For `r > 0` there is a positive integer `N` with `L ≤ r √N`. -/
theorem long_ratio {L r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, 0 < (N:ℝ) ∧ L ≤ r * √N := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((L/r)^2)
  have h := (Real.sqrt_le_sqrt hN.le)
  rw [Real.sqrt_sq_eq_abs] at h
  exact ⟨N, (sq_nonneg _).trans_lt hN,
    (div_le_iff₀' hr).mp ((le_abs_self _).trans h)⟩

/-- For all large `T` there is a frequency with `|k| √T ≤ r` at which the characteristic function of
the position law at the time `T` differs from one by at least `b`. -/
theorem detects (hd : 0 < d) (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    (hc : CesaroQuantiles d g F) :
    ∃ r > 0, ∃ b > 0, ∀ᶠ T : ℝ in atTop, ∃ k : Vec d,
      ‖k‖ * √T ≤ r ∧ b < loss g F T k := by
  obtain ⟨L,hL,β,hβ,hdet⟩ := mean_detects hd hF hm hc
  obtain ⟨u,hu,hu'⟩ := small_loss hF hm hβ
  obtain ⟨r,hr,hshort⟩ := short_uniform hd hF hm hc (half_pos hu)
  obtain ⟨N,hN,hNr⟩ := long_ratio (L := L) hr
  obtain ⟨b,hb,hb'⟩ := small_psi hF hm (show 0 < u/2 / N by positivity)
  have hmul : Tendsto (fun T : ℝ => N*T) atTop atTop := tendsto_id.const_mul_atTop hN
  refine ⟨r,hr,b,hb,?_⟩
  filter_upwards [hmul.eventually hdet, hshort, eventually_gt_atTop 0,
    eventually_ge_atTop ((r/b)^2)] with T hlong hshortT ht hlarge
  obtain ⟨k,hk,hk'⟩ := hlong
  have hkr : ‖k‖ * √T ≤ r := by
    rw [mul_comm (N:ℝ) T, Real.sqrt_mul ht.le, ← mul_assoc] at hk
    exact le_of_mul_le_mul_right (hk.trans hNr) (Real.sqrt_pos.2 hN)
  have hkb : ‖k‖ ≤ b := by
    have ht' := Real.sqrt_le_sqrt hlarge
    rw [Real.sqrt_sq_eq_abs] at ht'
    exact le_of_mul_le_mul_right (hkr.trans
      ((div_le_iff₀' hb).mp ((le_abs_self _).trans ht'))) (Real.sqrt_pos.2 ht)
  obtain ⟨hku,hsmall⟩ := hshortT k hkr
  refine ⟨k,hkr,?_⟩
  by_contra! hbad
  have hp := (le_div_iff₀' hN).mp (hb' _ _ hkb hbad)
  refine hk'.not_ge (interval_mean hF hm (mul_pos hN ht) (fun s hs => ?_))
  apply hu' _ _ (hku.trans (half_le_self hu.le))
  have hres := restrict_interval (phaseSeminorm g F k) (psi_add g hF k)
    (psi_nonneg g F k) ht.le hsmall N hs
  exact hres.trans ((add_le_add hp le_rfl).trans_eq (add_halves u))

theorem positive_fraction (hd : 0 < d) (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    (hc : CesaroQuantiles d g F) :
    ∃ c > 0, ∃ b > 0, ∀ᶠ T : ℝ in atTop,
      2 * b ≤ siteMass (avgLaw (d := d) g F T) {x | c * √T < ‖x‖} := by
  obtain ⟨r,hr,b,hb,hdet⟩ := detects hd hF hm hc
  obtain ⟨c,hc',he⟩ := small_positive (f := fun c => (r * d * c)^2)
    (by fun_prop) (ε := b/2) (by simpa using half_pos hb)
  refine ⟨c,hc',b/8,by positivity,?_⟩
  filter_upwards [hdet, eventually_gt_atTop 0] with T h ht
  obtain ⟨k,hk,hk'⟩ := h
  have hbound := deficit_le_tail (avgLaw_nonneg hm T) (avgLaw_hasSum hF hm T)
    k (R := c * √T) (by positivity)
  have hfreq : ‖k‖ * d * (c * √T) ≤ r * d * c := by
    rw [show ‖k‖ * d * (c * √T) = ‖k‖ * √T * d * c by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by positivity)) hc'.le
  have hsq := (pow_le_pow_left₀ (by positivity) hfreq 2).trans he.le
  unfold loss at hk'
  linarith

end Scale

theorem thm_1_2_2_of_mass (hd : 0 < d) (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (hmass : 0 < avgMass d g F) (habel : AbelQuantiles d g F) :
    (∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ᶠ T in atTop,
        siteMass (avgLaw (d := d) g F T) {x | R * √T < ‖x‖} ≤ ε) ∧
      ∃ c₁ C₁ c₀ : ℝ, 0 < c₁ ∧ c₁ < C₁ ∧ 0 < c₀ ∧ ∀ᶠ T in atTop,
        c₀ ≤ siteMass (avgLaw (d := d) g F T) {x | c₁ * √T ≤ ‖x‖ ∧ ‖x‖ ≤ C₁ * √T} ∧
          ENNReal.ofReal (c₀ * c₁ ^ 2 * T) ≤
            ∑' x : Site d, ENNReal.ofReal (‖sitePoint x‖ ^ 2 * avgLaw g F T x) := by
  have hc := thm_1_2_1_cesaro_proof g F hF habel
  have ht := Scale.tight hd hF hmass hc
  obtain ⟨c,hc',b,hb,hl⟩ := Scale.positive_fraction hd hF hmass hc
  obtain ⟨R,hR,hR'⟩ := ht b hb
  refine ⟨ht,c,c+R,b,hc',lt_add_of_pos_right c hR,hb,?_⟩
  filter_upwards [hl,hR' (c+R) (le_add_of_nonneg_left hc'.le),eventually_gt_atTop 0]
    with T hlo hhi hT
  exact Annulus.mass_and_moment_of_tails hd (Averaged.avgLaw_nonneg hmass T)
    (Averaged.avgLaw_hasSum hF hmass T) hc' (add_pos hc' hR) hb hT hlo hhi

end AndersonDiffusion
