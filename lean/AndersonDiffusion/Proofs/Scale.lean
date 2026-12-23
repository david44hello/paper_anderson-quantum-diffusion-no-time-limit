-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.ShortTime
public import AndersonDiffusion.Proofs.Spatial
public import AndersonDiffusion.Proofs.Averaged

/-!
# The characteristic functions of the averaged laws on the diffusive scale

For the position law at one time and for its Cesàro average, one minus the characteristic function
is small if and only if `ψ_k` is small, up to terms of order `|k|`. With the subadditivity of
Lemma 4.4 this controls all times up to `T` by the Cesàro average over `[0, 2T]`. The proof of
Theorem 1.2(2) uses it.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace Scale
open Fields Spatial Averaged Set

variable {g : ℝ} {F : ℝ → ℂ}

abbrev loss (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (k : Vec d) := deficit (avgLaw g F t) k
abbrev meanLoss (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (k : Vec d) := deficit (cesaroLaw g F t) k
abbrev cost (d : ℕ) (F : ℝ → ℂ) := 2 * √d * fourierWeight F

theorem cost_nn (d : ℕ) (F : ℝ → ℂ) : 0 ≤ cost d F :=
  mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (filterbounds_weight_nonneg F)

theorem loss_nn (hF : IsTestFunction F) (hm : 0 < avgMass d g F) (t : ℝ) (k : Vec d) :
    0 ≤ loss g F t k :=
  deficit_nonneg (avgLaw_nonneg hm t) (avgLaw_hasSum hF hm t) k

theorem gap_loss (hF : IsTestFunction F) (hm : 0 < avgMass d g F) (t : ℝ) (k : Vec d) :
    gap g F k t = avgMass d g F * loss g F t k :=
  integral_charZ_re_sub hF hm t k

theorem short_loss (hF : IsTestFunction F) (hm : 0 < avgMass d g F) {T : ℝ} (hT : 0 < T)
    (k : Vec d) {s : ℝ} (hs : s ∈ Icc 0 T) :
    phaseSeminorm g F k s ≤ 4 * √(2 * avgMass d g F * meanLoss g F (2*T) k) +
      4 * cost d F * ‖k‖ := by
  have he : (∫ t in (0:ℝ)..2*T, gap g F k t) / T =
      2 * avgMass d g F * meanLoss g F (2*T) k := by
    simp_rw [gap_loss hF hm]
    unfold loss meanLoss deficit
    rw [intervalIntegral.integral_const_mul, integral_avgLaw_deficit hF hm (by positivity) k]
    field_simp
  exact (cesaro_bound g hF k T s hT hs).trans_eq (by rw [he])

theorem small_positive {f : ℝ → ℝ} (hc : Continuous f) {ε : ℝ} (hε : f 0 < ε) :
    ∃ r > 0, f r < ε := by
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r < ε :=
    hc.continuousWithinAt.eventually (gt_mem_nhds hε)
  exact ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and he).exists

/-- If `|k|` is small and the characteristic function of the position law at the time `t` is close
to one at `k`, then `ψ_k(t)` is small. -/
theorem small_psi (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ (t : ℝ) (k : Vec d), ‖k‖ ≤ b → loss g F t k ≤ b →
      phaseSeminorm g F k t ≤ ε := by
  obtain ⟨b,hb,hbe⟩ := small_positive
    (f := fun r => √(2 * (avgMass d g F * r)) + cost d F * r)
    (by fun_prop) (ε := ε) (by simpa)
  refine ⟨b,hb,fun t k hk hl => ?_⟩
  have h := (abs_le.mp (psi_gap g hF k t)).2
  rw [gap_loss hF hm] at h
  refine (sub_le_iff_le_add'.mp h).trans (le_trans ?_ hbe.le)
  exact add_le_add (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hm.le) zero_le_two))
    (mul_le_mul_of_nonneg_left hk (cost_nn d F))

/-- If `|k|` and `ψ_k(t)` are small, then the characteristic function of the position law at the
time `t` is close to one at `k`. -/
theorem small_loss (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ (t : ℝ) (k : Vec d), ‖k‖ ≤ b → phaseSeminorm g F k t ≤ b →
      loss g F t k ≤ ε := by
  obtain ⟨b,hb,hbe⟩ := small_positive
    (f := fun r => (r + cost d F * r) ^ 2)
    (by fun_prop) (ε := 2 * (avgMass d g F * ε)) (by simp; positivity)
  refine ⟨b,hb,fun t k hk hl => ?_⟩
  have h := (abs_sub_le_iff.mp (psi_gap g hF k t)).2
  rw [gap_loss hF hm] at h
  have he := (sub_le_iff_le_add'.mp h).trans (add_le_add hl
    (mul_le_mul_of_nonneg_left hk (cost_nn d F)))
  have hbnd := (pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2).trans hbe.le
  rw [Real.sq_sqrt (mul_nonneg zero_le_two (mul_nonneg hm.le (loss_nn hF hm t k)))] at hbnd
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hbnd zero_lt_two) hm

theorem interval_mean (hF : IsTestFunction F) (hm : 0 < avgMass d g F)
    {T : ℝ} (hT : 0 < T) {k : Vec d} {β : ℝ}
    (h : ∀ t ∈ Icc 0 T, loss g F t k ≤ β) : meanLoss g F T k ≤ β := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT.le
    (intervalIntegrable_avgLaw_deficit hF hm hT k) (intervalIntegrable_const (c := β)) h
  rw [integral_avgLaw_deficit hF hm hT k, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  exact le_of_mul_le_mul_left hi hT

theorem low_frequency {k : Vec d} {T r : ℝ} (hr : 0 < r) (hT : 0 < T)
    (hk : ‖k‖ ≤ 2 / (r * √T)) : ‖k‖ * √T ≤ 2 / r := by
  rw [le_div_iff₀ (by positivity)] at hk
  rw [le_div_iff₀ hr, mul_assoc, mul_comm (√T)]
  exact hk

theorem norm_of_scaled {k : Vec d} {T r : ℝ} (hT : 1 ≤ T)
    (hk : ‖k‖ * √T ≤ r) : ‖k‖ ≤ r :=
  (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_sqrt.mpr hT)).trans hk

theorem restrict_interval (p : ℝ → ℝ) (hadd : ∀ u v, p (u+v) ≤ p u + p v)
    (hn : ∀ t, 0 ≤ p t) {T b : ℝ} (ht : 0 ≤ T) (hb : ∀ u ∈ Icc 0 T, p u ≤ b)
    (N : ℕ) {s : ℝ} (hs : s ∈ Icc 0 (N*T)) :
    p s ≤ N * p T + b := by
  induction N generalizing s with
  | zero =>
    have hs' : s ≤ 0 := by simpa using hs.2
    simpa using hb s ⟨hs.1, hs'.trans ht⟩
  | succ N ih =>
    rw [Nat.cast_succ]
    by_cases h : s ≤ T
    · exact (hb s ⟨hs.1,h⟩).trans (le_add_of_nonneg_left
        (mul_nonneg (by positivity) (hn _)))
    · have hu : s - T ∈ Icc 0 (N*T) := by
        have hs' := hs.2
        rw [Nat.cast_succ] at hs'
        exact ⟨by linarith, by linarith⟩
      have h' := hadd (s-T) T
      rw [sub_add_cancel] at h'
      linarith [ih hu]

end Scale
end AndersonDiffusion
