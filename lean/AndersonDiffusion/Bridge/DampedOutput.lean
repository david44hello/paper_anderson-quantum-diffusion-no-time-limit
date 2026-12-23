-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.DampedWalk
public import AndersonDiffusion.Bridge.DampedRun
public import QuantumEscape.EveryDamping_v001

/-!
# The multiscale construction gives `DampedWalk`

`damped_walk` proves the statement `DampedWalk`: for every small damping the construction gives what
Section 3 uses of Proposition 2.1 and of Lemmas 2.2, 3.1 and 3.2(1).
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Bridge

open MeasureTheory
open AndersonAC.AgentS78 AndersonAC.S78
open OAI.Anderson (sideLength)

/-- A positive power times a constant is small near zero. -/
theorem small_power {B b ε : ℝ} (hB : 0 < B) (hb : 0 < b) (hε : 0 < ε) :
    ∃ κ > 0, ∀ t : ℝ, 0 < t → t < κ → B * t ^ b ≤ ε := by
  have hq : 0 < ε / B := div_pos hε hB
  refine ⟨(ε / B) ^ b⁻¹, Real.rpow_pos_of_pos hq _, fun t ht hlt => ?_⟩
  have h1 : t ^ b ≤ ε / B := by
    calc t ^ b ≤ ((ε / B) ^ b⁻¹) ^ b := Real.rpow_le_rpow ht.le hlt.le hb.le
      _ = ε / B := by rw [← Real.rpow_mul hq.le, inv_mul_cancel₀ hb.ne', Real.rpow_one]
  calc B * t ^ b ≤ B * (ε / B) := mul_le_mul_of_nonneg_left h1 hB.le
    _ = ε := by field_simp

/-- For `m ≥ 2` and `η ≥ 1/(12·4^m)` the side of the torus is at least `η⁻¹⁰`. -/
theorem side_large {m : ℕ} (hm : 2 ≤ m) {η : ℝ} (h : 1 / 12 / 4 ^ m ≤ η) : η⁻¹ ^ 10 ≤ (sideLength m : ℝ) := by
  have h4 : (0 : ℝ) < 4 ^ m := by positivity
  have h12 : (12 : ℝ) ≤ 4 ^ m := by
    calc (12 : ℝ) ≤ 4 ^ 2 := by norm_num
      _ ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hm
  have h0 : (0 : ℝ) < 1 / 12 / 4 ^ m := by positivity
  have h1 : η⁻¹ ≤ 4 ^ m * 4 ^ m := by
    calc η⁻¹ ≤ (1 / 12 / 4 ^ m)⁻¹ := inv_anti₀ h0 h
      _ = 12 * 4 ^ m := by field_simp
      _ ≤ 4 ^ m * 4 ^ m := mul_le_mul_of_nonneg_right h12 h4.le
  calc η⁻¹ ^ 10 ≤ (4 ^ m * 4 ^ m) ^ 10 := pow_le_pow_left₀ (inv_nonneg.2 (h0.trans_le h).le) h1 10
    _ = (sideLength m : ℝ) := by
      unfold sideLength
      push_cast
      rw [← pow_add, ← pow_mul]
      congr 1
      ring

/-- For every small disorder strength and every small damping the construction gives a torus, active
sites and dampings as in `DampedWalk`. -/
theorem damped_walk (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) :
    Walk.DampedWalk d e₂ := by
  obtain ⟨F, c, ch, C, -, -, -, q, -, K, -, H⟩ := IV.exact_every_damping d hd e₂ he₂
  refine ⟨F.p, F.P + 1, 1 / 12, F.hp, F.hP.trans (by linarith), by norm_num, fun ε hε => ?_⟩
  have hδ : 0 < AndersonAC.S78.delta := by norm_num [AndersonAC.S78.delta]
  set ε₁ : ℝ := min ε 1 with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε one_pos
  obtain ⟨δ, hδ0, H⟩ := H 0 ε₁ hε₁0
  obtain ⟨κ₁, hκ₁, hs₁⟩ := small_power F.hB (show 0 < 0.42 * AndersonAC.S78.delta by positivity) (half_pos hε₁0)
  obtain ⟨κ₂, hκ₂, hs₂⟩ := small_power F.hB (show 0 < 0.35 * AndersonAC.S78.delta by positivity) (half_pos hε₁0)
  obtain ⟨κ₃, hκ₃, hs₃⟩ := small_power F.hB (show 0 < 0.10 * AndersonAC.S78.delta by positivity) hε₁0
  set κ : ℝ := min (min (1 / 9) δ) (min κ₁ (min κ₂ κ₃)) with hκ
  have k1 : κ ≤ 1 / 9 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : κ ≤ κ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : κ ≤ κ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k5 : κ ≤ κ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨κ, lt_min (lt_min (by norm_num) hδ0) (lt_min hκ₁ (lt_min hκ₂ hκ₃)), fun g η E hg hgκ hη hηκ hE => ?_⟩
  have hg2 : g ^ 2 ≤ g := by nlinarith
  have hηg : η ≤ g ^ 2 / 9 := by nlinarith [sq_nonneg g]
  obtain ⟨m, Rat, hm, hmη⟩ := IV.every_eta hg hη hηg
  let _ : Ratio := Rat
  obtain ⟨hcoup, hdamp, -, -, hfirst, hu, hn0, ⟨P, hPn, hPu, hPf⟩, HR⟩ := H g hg (hgκ.trans_le k2) E hE m hm
  obtain ⟨hlaw, ρ, -, hS, -, hrate, -, -, -, -, ha, hR, -, hloss, -⟩ := HR P hPn hPu hPf
  rw [hmη] at hdamp hfirst hrate
  let R : IV.Trace d m := ⟨P, E, ρ⟩
  have ht0 : 0 < g ^ 2 / 3 + η := by positivity
  have htκ : g ^ 2 / 3 + η < κ := by nlinarith [sq_nonneg g]
  have hηlt : η < κ := by nlinarith [sq_nonneg g]
  have hlow : 1 / 12 / 4 ^ m ≤ η := by
    rw [← hmη]
    have h1 : 1 / 4 / (4 : ℝ) ^ m ≤ IV.u g / 4 ^ m := div_le_div_of_nonneg_right hu.1.le (by positivity)
    have h2 := le_kappa_mul (show 0 ≤ IV.u g / (4 : ℝ) ^ m by have := hu.1; positivity)
    unfold IV.eta
    calc 1 / 12 / 4 ^ m = 1 / 3 * (1 / 4 / (4 : ℝ) ^ m) := by ring
      _ ≤ 1 / 3 * (IV.u g / 4 ^ m) := by linarith
      _ ≤ _ := h2
  have hrate' : R.μ.real (IV.completed P E ρ)ᶜ < ε₁ * η := (div_lt_iff₀ hη).1 hrate
  have hpoint := fun ω hx hω => point_of_run R (g := g) (η := η) (t₀ := g ^ 2 / 3 + η) (ε := ε) (ε₀ := ε₁) (F := F) (by omega)
    (show P.n₀ ≤ m by omega) (show P.u ∈ _ by rw [hPu]; exact hu)
    (show OAI.Anderson.scaleCoupling P.n₀ P.u = g by rw [hPn, hPu]; exact hcoup)
    (show dampHeight m P.u = η by rw [hPu]; exact hdamp)
    (show stageScale P.u P.n₀ m = g ^ 2 / 3 + η by rw [hPn, hPu]; exact hfirst) ha hR
    (hs₁ η hη (hηlt.trans_le k3)) (hs₂ _ ht0 (htκ.trans_le k4)) (hs₃ _ ht0 (htκ.trans_le k5)) (min_le_right _ _) (min_le_left _ _)
    (ω := ω) hx hω
  obtain ⟨ω₀, hx₀, hω₀⟩ := exists_run R ha (hrate'.trans_le (by
    have : ε₁ ≤ 1 := min_le_right _ _
    nlinarith))
  obtain ⟨hroot, hρp, hρP, -⟩ := hpoint ω₀ hx₀ hω₀
  refine ⟨m, by omega, hlow, side_large (by omega) hlow, R.Ω, inferInstance, R.μ, trueConfig,
    fun ω => (R.outcome ω).endpoint.active, fun ω => (R.boundary m ω).r, IV.completed P E ρ, ρ, inferInstance,
    trueConfig_measurable d m _, hlaw, hS, ?_, active_measurable R hS, hroot, hρp, hρP, fun t ht => ?_, ?_⟩
  · exact hrate'.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hη.le)
  · refine (loss_of_run R (ε := ε₁) hS fun i => ?_).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have h := hloss t ht i
    rwa [pow_zero, mul_one] at h
  · filter_upwards [ha.1] with ω hx hω
    exact (hpoint ω hx hω).2.2.2

end AndersonDiffusion.Bridge
