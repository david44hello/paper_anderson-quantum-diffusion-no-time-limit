-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Fixed.PairBound
public import QuantumEscape.UnitRatio_v001

/-!
# The bound for a column of the resolvent on the torus

`torus_bound` is the mean over the potentials of both tails at one energy, with all error terms of
the proof of Proposition 5.4. The constants are chosen in the order: disorder strength, late loss
`θ` (this fixes the stage `J` and the constant `C`), volume `m`. The energy, the split `h`, the
radii `ρ`, `ρ'` and the level `M` are free.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Fixed

open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open OAI.Anderson (TorusConfiguration sideLength torusLaw)

theorem le_sideLength (m : ℕ) : m ≤ sideLength m := by
  unfold sideLength
  exact (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem window_abs {d : ℕ} (hd : 3 ≤ d) {e₂ : ℝ} (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) {E : ℝ}
    (hE : E ∈ IV.window d e₂) : |E| ≤ 2 * d := by
  have h := OAI.Anderson.energyWindow_subset_freeBand hd he₂ (show E ∈ OAI.Anderson.energyWindow d e₂ from hE)
  exact abs_le.2 ⟨by linarith [h.1], h.2.le⟩

/-- The constant in front of the near tail after the enlargement of the radius. -/
theorem near_constant {d : ℕ} {Cn A x y w ρ : ℝ} (hCn : 0 < Cn) (hA : 1 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hρ : 0 ≤ ρ) : Cn * A ^ d * (x + y * (A * ρ) ^ 2 + (A * ρ) ^ d * w) ≤
      Cn * A ^ (2 * d + 2) * (x + y * ρ ^ 2 + ρ ^ d * w) := by
  have hA0 : 0 < A := by linarith
  have h1 : A ^ d ≤ A ^ (2 * d + 2) := pow_le_pow_right₀ hA (by omega)
  have h2 : A ^ d * A ^ 2 ≤ A ^ (2 * d + 2) := by rw [← pow_add]; exact pow_le_pow_right₀ hA (by omega)
  have h3 : A ^ d * A ^ d ≤ A ^ (2 * d + 2) := by rw [← pow_add]; exact pow_le_pow_right₀ hA (by omega)
  have g1 := mul_le_mul_of_nonneg_right h1 hx
  have g2 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ y * ρ ^ 2)
  have g3 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ρ ^ d * w)
  calc Cn * A ^ d * (x + y * (A * ρ) ^ 2 + (A * ρ) ^ d * w)
      = Cn * (A ^ d * x + A ^ d * A ^ 2 * (y * ρ ^ 2) + A ^ d * A ^ d * (ρ ^ d * w)) := by
        rw [mul_pow, mul_pow]; ring
    _ ≤ Cn * (A ^ (2 * d + 2) * x + A ^ (2 * d + 2) * (y * ρ ^ 2) + A ^ (2 * d + 2) * (ρ ^ d * w)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCn.le
    _ = _ := by ring

/-- **The bound on the torus at one energy.** The mean of a column of the squared resolvent, with a
weight that lives on small and on large distances, is bounded by the loss, the split at `h` and the
two tails of the active matrix. -/
theorem torus_bound (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) :
    ∃ gd > 0, gd ≤ 1 ∧ ∀ l : ℝ, 0 < l → l < gd → ∃ κ q : ℝ, 0 < κ ∧ 0 < q ∧ ∀ θ > 0, ∃ C > 0, ∃ m₀ : ℕ,
      ∀ m ≥ m₀, ∀ E ∈ IV.window d e₂, ∀ h : ℝ, 0 < h → h < 1 → ∀ ρ : ℕ, 1 ≤ ρ → ρ ≤ sideLength m →
      ∀ ρ' : ℝ, 0 < ρ' → ∀ W : Torus d m → ℝ, (∀ q, 0 ≤ W q) → (∀ q, W q ≤ 1) →
      (∀ q, W q ≠ 0 → (∀ l, |((q l).valMinAbs : ℝ)| ≤ ρ) ∨ ∃ l, ρ' ≤ |((q l).valMinAbs : ℝ)|) →
      ∀ M : ℝ, 0 ≤ M →
      ∫ ω, columnSum l E (IV.eta l m) W ω 0 ∂torusLaw d m ≤
        8 * (M * θ + ∫ ω, max 0 (torusIm l E (IV.eta l m) ω 0 - M) ∂torusLaw d m) +
          C * h * (∫ ω, torusIm l E (IV.eta l m / h) ω 0 ∂torusLaw d m) +
          (C * IV.eta l m + C / ρ' ^ 2 * (1 + 1 / IV.eta l m) +
            C / h ^ 2 * (IV.eta l m ^ κ + IV.eta l m * ρ ^ 2 + ρ ^ d * ((sideLength m : ℝ) ^ d)⁻¹)) +
          IV.rate d m q 1 / IV.eta l m := by
  obtain ⟨F, CA, Cf, Cn, κ, hCA, hCf, hCn, hκ, c, ch, Cc, hc, hch, -, q, hq, K, hK, H⟩ := IV.active_tails d hd e₂ he₂
  obtain ⟨δ, hδ, H⟩ := H 1 one_pos
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun l hl hlt => ⟨κ, q, hκ, hq, fun θ hθ => ?_⟩⟩
  have hl1 : l ≤ 1 := (hlt.trans_le (min_le_right _ _)).le
  have hu := IV.u_range hl hl1
  have hu0 : 0 < IV.u l := by linarith [hu.1]
  obtain ⟨J, hJ0, hJ⟩ := late_small d hK hc hch θ hθ (IV.n0 l + 1)
  set n := rankBound J with hn
  set M₀ : ℝ := 1 + 2 * d with hM₀
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  let j₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨C₀, hC₀, hpair⟩ := pair_bound d j₀ M₀ F.p F.P (F.P + CA) (by linarith) F.hp F.hP
    (by have := F.hp.trans_le F.hP; linarith) n
  set t₁ : ℝ := IV.u l / 4 ^ IV.n0 l with ht₁
  have ht₁0 : 0 < t₁ := by positivity
  set A : ℝ := 4 * n + 9 with hA
  have hA1 : 1 ≤ A := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hA0 : 0 < A := by linarith
  set G₁ : ℝ := 1 + d * (Cf / t₁) with hG₁
  set G₂ : ℝ := 1 + Cn * A ^ (2 * d + 2) with hG₂
  have hG₁1 : 1 ≤ G₁ := by have : 0 ≤ d * (Cf / t₁) := by positivity
                           linarith
  have hG₂1 : 1 ≤ G₂ := by have : 0 ≤ Cn * A ^ (2 * d + 2) := by positivity
                           linarith
  refine ⟨C₀ * G₁ * G₂, by positivity, 4 * IV.n0 l + 2 * J + 4 * n + 12, ?_⟩
  intro m hm E hE h hh hh1 ρ hρ hρL ρ' hρ' W hW0 hW1 hW M hM
  obtain ⟨hcoup, hη, hs, -, -, ⟨P, hPn, hPu, hPf⟩, HR⟩ := H l hl (hlt.trans_le (min_le_left _ _)) E hE m (by omega)
  obtain ⟨hLaw, ρc, -, hSm, hrate, -, -, -, -, h2, ha, hlag, hfar, hnear, -, -, -⟩ := HR P hPn hPu hPf
  let R : IV.Trace d m := ⟨P, E, ρc⟩
  set s := IV.eta l m with hsdef
  have hs1 : s ≤ 1 := by
    rw [hsdef, IV.eta_unit, div_le_one (by positivity)]
    exact hu.2.trans (one_le_pow₀ (by norm_num))
  have hL : 4 * n + 8 ≤ sideLength m := le_trans (by omega) (le_sideLength m)
  have hN : (Fintype.card (Torus d m) : ℝ) = (sideLength m : ℝ) ^ d := by
    rw [OAI.Anderson.torus_card]
    push_cast
    rfl
  have hL0 : (0 : ℝ) < sideLength m := by exact_mod_cast (by omega : 0 < sideLength m)
  set N : ℝ := (sideLength m : ℝ) ^ d with hNdef
  have hN0 : 0 < N := by positivity
  have hu' : 1 / 4 < R.P.u := by change 1 / 4 < P.u; rw [hPu]; exact hu.1
  have hn₀ : R.P.n₀ < J := by change P.n₀ < J; omega
  have hB : ∀ i, R.μ.real (lateEvent R J (2 * ((n : ℝ) + 1)) i) ≤ θ := fun i =>
    (lateEvent_mass R hd hK hu' hPf h2.1 h2.2.1 hn₀ (by omega) (by positivity) i).trans (hJ (m / 2))
  set D₁ : ℝ := Cf / t₁ / s with hD₁
  set D₂ : ℝ := Cn * A ^ d * (s ^ κ + s * (A * ρ) ^ 2 + (A * ρ) ^ d * N⁻¹) with hD₂
  have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hsκ : 0 ≤ s ^ κ := Real.rpow_nonneg hs.le _
  have hD₁0 : 0 ≤ D₁ := by positivity
  have hD₂0 : 0 ≤ D₂ := by positivity
  have hmean := mean_bound R.μ trueConfig (trueConfig_measurable d m _) hLaw hSm
    (lateEvent R J (2 * ((n : ℝ) + 1))) hB l E hs (div_pos hs hh) hW0 hW1
    (a := C₀ * h) (b := C₀ * s + C₀ / ρ' ^ 2 * (1 + d * D₁) + C₀ / h ^ 2 * D₂) (M := M)
    (by positivity) (by positivity) hM (by
      filter_upwards [ha.1, hfar, hnear] with ω hx hf hne
      intro hω
      obtain ⟨K', rank, hrec, hlost⟩ := kept_of_run R hd j₀ hu' ha hn₀ (by omega) hL hx hω
      refine ⟨(R.outcome ω).endpoint.active ∪ K', hlost, ?_⟩
      have hstate := finalState_of_run R (l := l) (by change OAI.Anderson.scaleCoupling P.n₀ P.u = l; rw [hPn, hPu]; exact hcoup)
        (by change OAI.Anderson.scaleHeight m P.u = _; rw [hPu]; exact hη) hs hs1 hCA ha hlag hx hω
      rw [hN]
      refine hpair m (by omega) l E (trueConfig ω)
        (shiftedPotential_le ⟨hl.le, hl1⟩ (window_abs hd he₂ hE) _) _ _ s hs hs1 hstate K' rank hrec
        h hh hh1 ρ hρ hρL ρ' hρ' D₁ D₂ (fun k => ?_) (fun T hT => ?_) W hW1 hW
      · refine (hf hω k).trans ?_
        rw [hN, hD₁]
        have ht : t₁ ≤ stageScale (IV.u l) (IV.n0 l) m := by
          rw [IV.stage_unit]
          have : 0 ≤ IV.u l / 4 ^ m := by positivity
          linarith
        calc Cf * N / (stageScale (IV.u l) (IV.n0 l) m * s) ≤ Cf * N / (t₁ * s) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right ht hs.le)
          _ = Cf / t₁ / s * N := by field_simp
      · have hr : 1 ≤ A * ρ := by nlinarith
        refine (hne hω T (A * ρ) hr hT).trans (le_of_eq ?_)
        rw [hN, hD₂, mul_pow]
        ring)
  have hrate' : R.μ.real (IV.completed P E ρc)ᶜ / s ≤ IV.rate d m q 1 / s := div_le_div_of_nonneg_right hrate hs.le
  have hI : 0 ≤ ∫ ω, torusIm l E (s / h) ω 0 ∂torusLaw d m :=
    integral_nonneg fun ω => torusIm_nonneg l E (div_pos hs hh) ω 0
  have hC1 : C₀ ≤ C₀ * G₁ * G₂ := by
    calc C₀ = C₀ * 1 * 1 := by ring
      _ ≤ C₀ * G₁ * G₂ := by gcongr
  have f1 : C₀ * h * (∫ ω, torusIm l E (s / h) ω 0 ∂torusLaw d m) ≤
      C₀ * G₁ * G₂ * h * (∫ ω, torusIm l E (s / h) ω 0 ∂torusLaw d m) := by gcongr
  have f2 : C₀ * s ≤ C₀ * G₁ * G₂ * s := by gcongr
  have f3 : C₀ / ρ' ^ 2 * (1 + d * D₁) ≤ C₀ * G₁ * G₂ / ρ' ^ 2 * (1 + 1 / s) := by
    have g : 1 + d * D₁ ≤ G₁ * (1 + 1 / s) := by
      have e : G₁ * (1 + 1 / s) = (1 + d * D₁) + (d * (Cf / t₁) + 1 / s) := by rw [hG₁, hD₁]; ring
      have : 0 ≤ d * (Cf / t₁) + 1 / s := by positivity
      linarith
    calc C₀ / ρ' ^ 2 * (1 + d * D₁) ≤ C₀ / ρ' ^ 2 * (G₁ * (1 + 1 / s)) := by gcongr
      _ = C₀ / ρ' ^ 2 * (G₁ * (1 + 1 / s)) * 1 := by ring
      _ ≤ C₀ / ρ' ^ 2 * (G₁ * (1 + 1 / s)) * G₂ := by gcongr
      _ = _ := by ring
  have f4 : C₀ / h ^ 2 * D₂ ≤ C₀ * G₁ * G₂ / h ^ 2 * (s ^ κ + s * ρ ^ 2 + ρ ^ d * N⁻¹) := by
    have g : D₂ ≤ Cn * A ^ (2 * d + 2) * (s ^ κ + s * ρ ^ 2 + ρ ^ d * N⁻¹) :=
      near_constant hCn hA1 hsκ hs.le (by positivity) (by positivity)
    have g' : D₂ ≤ G₂ * (s ^ κ + s * ρ ^ 2 + ρ ^ d * N⁻¹) :=
      g.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc C₀ / h ^ 2 * D₂ ≤ C₀ / h ^ 2 * (G₂ * (s ^ κ + s * ρ ^ 2 + ρ ^ d * N⁻¹)) := by gcongr
      _ = 1 * (C₀ / h ^ 2 * (G₂ * (s ^ κ + s * ρ ^ 2 + ρ ^ d * N⁻¹))) := by ring
      _ ≤ G₁ * (C₀ / h ^ 2 * (G₂ * (s ^ κ + s * ρ ^ 2 + ρ ^ d * N⁻¹))) := by gcongr
      _ = _ := by ring
  linarith

end AndersonDiffusion.Fixed
