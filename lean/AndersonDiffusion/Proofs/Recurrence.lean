-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Scale
public import AndersonDiffusion.Proofs.Annulus
public import AndersonDiffusion.Proofs.Convergence

/-!
# Tightness at deterministic times, for Theorem 1.2(2)

The limit (1.9) for the Cesàro averages bounds `ψ_k(s)` for all times `s ≤ T` and all frequencies of
order `1/√T`, by the subadditivity of Lemma 4.4. This gives the tightness of the position law at the
time `T`. The limit (1.9) also gives a frequency of order `1/√T` at which the Cesàro average has
spread.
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

/-- For all large `T` one minus the characteristic function of the Cesàro average is small at all
frequencies with `|k| √T ≤ r`. -/
theorem mean_small (hd : 0 < d) (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    (hc : CesaroQuantiles d g F) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ᶠ T : ℝ in atTop, ∀ k : Vec d, ‖k‖ * √T ≤ r → meanLoss g F T k ≤ ε := by
  obtain ⟨a₀,ha₀,h⟩ := hc (ε/4) (by positivity)
  let a := a₀/2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨r,hr,hr'⟩ := small_positive (f := fun r => (r * a⁻¹)^2 + 2 * (ε/4))
    (by fun_prop) (ε := ε) (by simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]; linarith)
  refine ⟨r,hr,?_⟩
  filter_upwards [h a ha (half_lt_self ha₀), eventually_gt_atTop 0] with T hq hT
  intro k hk
  have hp := cesaroLaw_nonneg hm hT
  have hs := cesaroLaw_hasSum hF hm hT
  have htail := sitePoint_tail_le_of_quantile hd hp hs hT ha hq
  refine (deficit_le_sitePoint_tail hp hs k (R := a⁻¹ * √T) (by positivity)).trans
    (le_trans ?_ hr'.le)
  rw [show ‖k‖ * (a⁻¹ * √T) = ‖k‖ * √T * a⁻¹ by ring]
  exact add_le_add (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hk (by positivity)) _)
    (mul_le_mul_of_nonneg_left htail zero_le_two)

/-- For all large `T` and all frequencies with `|k| √T ≤ r`, `ψ_k(s)` is small for all
`s ∈ [0,T]`. -/
theorem short_uniform (hd : 0 < d) (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    (hc : CesaroQuantiles d g F) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ᶠ T : ℝ in atTop, ∀ k : Vec d, ‖k‖ * √T ≤ r →
      ‖k‖ ≤ ε ∧ ∀ s ∈ Icc 0 T, phaseSeminorm g F k s ≤ ε := by
  obtain ⟨u,hu,hu'⟩ := small_positive
    (f := fun u => 4 * √(2 * avgMass d g F * u) + 4 * cost d F * u)
    (by fun_prop) (ε := ε) (by simpa)
  obtain ⟨r,hr,hr'⟩ := mean_small hd hF hm hc hu
  refine ⟨min ε (min u (r/√2)), by positivity, ?_⟩
  have h2 : Tendsto (fun t : ℝ => 2*t) atTop atTop := tendsto_id.const_mul_atTop zero_lt_two
  filter_upwards [h2.eventually hr', eventually_ge_atTop 1] with T hq hT
  intro k hk
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hnorm := norm_of_scaled hT hk
  refine ⟨(le_min_iff.mp hnorm).1, fun s hs => ?_⟩
  have hku := (le_min_iff.mp (le_min_iff.mp hnorm).2).1
  have hkr := (le_min_iff.mp (le_min_iff.mp hk).2).2
  have hscaled : ‖k‖ * √(2*T) ≤ r := by
    rw [Real.sqrt_mul zero_le_two, mul_comm (√2), ← mul_assoc]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < √2)).mp hkr
  refine (short_loss hF hm ht k hs).trans (le_trans ?_ hu'.le)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hq k hscaled) (by positivity))) (by norm_num))
    (mul_le_mul_of_nonneg_left hku (mul_nonneg (by norm_num) (cost_nn _ _)))

/-- For all large `T` there is a frequency with `|k| √T ≤ L` at which the characteristic function of
the Cesàro average differs from one by at least `β`. -/
theorem mean_detects (hd : 0 < d) (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    (hc : CesaroQuantiles d g F) :
    ∃ L > 0, ∃ β > 0, ∀ᶠ T : ℝ in atTop, ∃ k : Vec d,
      ‖k‖ * √T ≤ L ∧ β < meanLoss g F T k := by
  obtain ⟨a₀,ha₀,h⟩ := hc (1/2) (by norm_num)
  let a := a₀/2
  have ha : 0 < a := half_pos ha₀
  let r := a / (2*d)
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨β,hβ,hβ'⟩ := small_positive (f := fun b => 2 * (d:ℝ) * b)
    (by fun_prop) (ε := 1/2) (by norm_num)
  refine ⟨2/r, by positivity, β, hβ, ?_⟩
  filter_upwards [h a ha (half_lt_self ha₀), eventually_gt_atTop 0] with T hq hT
  have hp := cesaroLaw_nonneg hm hT
  have hs := cesaroLaw_hasSum hF hm hT
  have htail := half_le_tail_of_quantile hd hp hs hT ha hq
  by_contra! hbad
  exact hβ'.not_ge (htail.trans (tail_le_of_deficit_le hp hs (R := r * √T)
    (by positivity) hd hβ.le (fun k hk => hbad k (low_frequency hr hT hk))))

/-- The tightness in Theorem 1.2(2): at large times `T` there is little mass at distances larger
than `R √T`, if `R` is large. -/
theorem tight (hd : 0 < d) (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    (hc : CesaroQuantiles d g F) :
    ∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ᶠ T in atTop,
        siteMass (avgLaw (d := d) g F T) {x | R * √T < ‖x‖} ≤ ε := by
  intro ε he
  obtain ⟨β,hβ,hβ'⟩ := small_positive (f := fun b => 2 * (d:ℝ) * b)
    (by fun_prop) (ε := ε) (by simpa)
  obtain ⟨b,hb,hb'⟩ := small_loss hF hm hβ
  obtain ⟨r,hr,hr'⟩ := short_uniform hd hF hm hc hb
  refine ⟨2/r, by positivity, fun R hR => ?_⟩
  filter_upwards [hr', eventually_gt_atTop 0] with T hu hT
  have hR' : 0 < R := lt_of_lt_of_le (by positivity) hR
  refine le_trans (tail_le_of_deficit_le (avgLaw_nonneg hm T) (avgLaw_hasSum hF hm T)
    (by positivity) hd hβ.le ?_) hβ'.le
  intro k hk
  have hkr : 2 / R ≤ r := (div_le_iff₀ hR').mpr ((div_le_iff₀ hr).mp hR |>.trans_eq (mul_comm _ _))
  obtain ⟨hkn,hkt⟩ := hu k ((low_frequency hR' hT hk).trans hkr)
  exact hb' _ _ hkn (hkt T ⟨hT.le,le_rfl⟩)

end Scale
end AndersonDiffusion
