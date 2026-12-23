-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Fixed.FixedEnergy
public import AndersonDiffusion.Fixed.Far
public import AndersonDiffusion.Fixed.Near

/-!
# The sum of both tails for one potential, and its mean over the potentials

`pair_bound` adds the far and the near tail of the true resolvent for one potential and the final
state of one run. `mean_bound` takes the mean over the potentials on the torus. Both are steps in
the proof of Proposition 5.4.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Fixed

open MeasureTheory AndersonAC.S78
open OAI.Anderson (TorusConfiguration sideLength periodicHamiltonian torusLaw)

variable {d m : ℕ}

/-- Both tails of the true resolvent per site, for one potential and one final state. -/
theorem pair_bound (d : ℕ) (j₀ : Fin d) (M₀ p P Q : ℝ) (hM₀ : 1 ≤ M₀) (hp : 0 < p) (hP : p ≤ P) (hQ : 0 ≤ Q)
    (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ sideLength m → ∀ (g E : ℝ) (ω : TorusConfiguration d m),
      (∀ x, |shiftedPotential g E ω x| ≤ M₀) → ∀ (z : Endpoint (Torus d m)) (r : Torus d m → ℂ) (s : ℝ),
      0 < s → s ≤ 1 → FinalState (shiftedPotential g E ω) z r s p P Q →
      ∀ (K : Finset (Torus d m)) (rank : Torus d m → ℕ), Recoverable j₀ n z.active K rank →
      ∀ h : ℝ, 0 < h → h < 1 → ∀ ρ : ℕ, 1 ≤ ρ → ρ ≤ sideLength m → ∀ ρ' : ℝ, 0 < ρ' → ∀ D₁ D₂ : ℝ,
      (∀ k : Fin d, (1 / s) * ∑ i ∈ z.active, ∑ j ∈ z.active,
        (|(i k - j k).valMinAbs| : ℝ) ^ 2 * ‖IV.activeS s z i j‖ ^ 2 ≤ D₁ * (sideLength m : ℝ) ^ d) →
      (∀ T : Finset (Torus d m), (T.card : ℝ) ≤ ((4 * n + 9) * ρ : ℝ) ^ d →
        (1 / s) * ∑ i ∈ z.active ∩ T, ∑ j ∈ z.active ∩ T, ‖IV.activeS s z i j‖ ^ 2 ≤ (ρ : ℝ) ^ d * D₂) →
      ∀ W : Torus d m → ℝ, (∀ q, W q ≤ 1) →
      (∀ q, W q ≠ 0 → (∀ l, |((q l).valMinAbs : ℝ)| ≤ ρ) ∨ ∃ l, ρ' ≤ |((q l).valMinAbs : ℝ)|) →
      ((sideLength m : ℝ) ^ d)⁻¹ * ∑ y, columnSum g E s W ω y ≤
        8 * (((sideLength m : ℝ) ^ d)⁻¹ * lossSum (shiftedPotential g E ω) s (z.active ∪ K)) +
          C * h * (((sideLength m : ℝ) ^ d)⁻¹ * ∑ i, torusIm g E (s / h) ω i) +
          (C * s + C / ρ' ^ 2 * (1 + d * D₁) + C / h ^ 2 * D₂) := by
  set P' : ℝ := max P (Q / p) with hP'
  have hPP : p ≤ P' := hP.trans (le_max_left _ _)
  obtain ⟨C₁, hC₁, far⟩ := fixed_far d j₀ M₀ p P' hM₀ hp hPP n
  obtain ⟨C₂, hC₂, near⟩ := fixed_near d j₀ M₀ p P' hM₀ hp hPP n
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro m hL g E ω hv z r s hs hs1 hz K rank hK h hh hh1 ρ hρ hρL ρ' hρ' D₁ D₂ hD₁ hD₂ W hW1 hW
  set N : ℝ := (sideLength m : ℝ) ^ d with hN
  have hL0 : (0 : ℝ) < sideLength m := by exact_mod_cast (by omega : 0 < sideLength m)
  have hN0 : 0 < N := by positivity
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hr : ∀ i ∈ z.active, p ≤ (r i).im ∧ ‖r i‖ ≤ P' := fun i hi =>
    ⟨(hz.damping i hi).1, (hz.damping i hi).2.trans (le_max_left _ _)⟩
  have hhs : hsSq (activeMatrix (shiftedPotential g E ω) z.active r s) ≤ P' * s * N :=
    (hz.hsSq_le hs hp hQ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le) hN0.le)
  have hfar := far (sideLength m) hL _ hv hz.unit z.active K rank hK r hr s hs hs1 hhs ρ' hρ'
  have hnear := near (sideLength m) hL _ hv hz.unit z.active K rank hK r hr s hs hs1 h hh hh1 ρ hρ hρL
    (s * ((ρ : ℝ) ^ d * D₂)) (fun T hT => hz.near_sum hs T (hD₂ T hT))
  have hsum := columns_split g E hs ω hW1 hW
  rw [trace_eq] at hnear
  have hactive := hz.far_sum hD₁
  -- the two active terms
  have e1 : C₁ / ρ' ^ 2 * (N + s⁻¹ * ∑ l : Fin d, ∑ i : z.active, ∑ j : z.active,
      ((i.1 l - j.1 l).valMinAbs : ℝ) ^ 2 * ‖activeMatrix (shiftedPotential g E ω) z.active r s i j‖ ^ 2) ≤
      C₁ / ρ' ^ 2 * (1 + d * D₁) * N := by
    calc _ ≤ C₁ / ρ' ^ 2 * (N + d * (D₁ * N)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have e2 : C₂ / (h ^ 2 * s) * ((sideLength m : ℝ) / ρ) ^ d * (s * ((ρ : ℝ) ^ d * D₂)) = C₂ / h ^ 2 * D₂ * N := by
    rw [hN, div_pow]
    field_simp
  rw [e2] at hnear
  set X := ∑ y, columnSum g E s W ω y
  set Y := lossSum (shiftedPotential g E ω) s (z.active ∪ K)
  set Z := ∑ i, torusIm g E (s / h) ω i with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i _ => torusIm_nonneg g E (by positivity) ω i
  have hD₁0 : 0 ≤ 1 + d * D₁ := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; exact j₀.elim0
    · have h1 : 0 ≤ D₁ * N := le_trans (by positivity) (hD₁ j₀)
      have h2 : 0 ≤ D₁ := nonneg_of_mul_nonneg_left h1 hN0
      positivity
  have hD₂0 : 0 ≤ D₂ := by
    have h1 := hD₂ ∅ (by simp; positivity)
    simp only [Finset.inter_empty, Finset.sum_empty, mul_zero] at h1
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have key : X ≤ 8 * Y + (C₁ + C₂) * h * Z +
      ((C₁ + C₂) * s + (C₁ + C₂) / ρ' ^ 2 * (1 + d * D₁) + (C₁ + C₂) / h ^ 2 * D₂) * N := by
    have a1 : 0 ≤ C₁ * h * Z := by positivity
    have a2 : 0 ≤ C₂ / ρ' ^ 2 * (1 + d * D₁) * N := by positivity
    have a3 : 0 ≤ C₁ / h ^ 2 * D₂ * N := by positivity
    have a4 : (C₁ + C₂) * h * Z + ((C₁ + C₂) * s + (C₁ + C₂) / ρ' ^ 2 * (1 + d * D₁) + (C₁ + C₂) / h ^ 2 * D₂) * N =
        (C₁ * h * Z + C₂ / ρ' ^ 2 * (1 + d * D₁) * N + C₁ / h ^ 2 * D₂ * N) +
        (C₂ * h * Z + C₁ / ρ' ^ 2 * (1 + d * D₁) * N + C₂ / h ^ 2 * D₂ * N) + C₁ * s * N + C₂ * s * N := by ring
    linarith
  calc N⁻¹ * X ≤ N⁻¹ * (8 * Y + (C₁ + C₂) * h * Z +
        ((C₁ + C₂) * s + (C₁ + C₂) / ρ' ^ 2 * (1 + d * D₁) + (C₁ + C₂) / h ^ 2 * D₂) * N) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by field_simp

/-- The mean of a site average is bounded by the largest mean. -/
theorem integral_site_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ) (B : ℝ) (hB : ∀ i, ∫ ω, f i ω ∂μ ≤ B) :
    ∫ ω, ((Fintype.card ι : ℝ))⁻¹ * ∑ i, f i ω ∂μ ≤ B := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hf i, inv_mul_le_iff₀ hN]
  refine (Finset.sum_le_sum fun i _ => hB i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The mean over the potentials of a bound that holds on the good event. The sites outside `T`
belong to the events `B i` of small probability. -/
theorem mean_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (φ : Ω → TorusConfiguration d m) (hφ : Measurable φ) (hLaw : μ.map φ = torusLaw d m)
    {S : Set Ω} (hS : MeasurableSet S) (B : Torus d m → Set Ω) {θ : ℝ} (hB : ∀ i, μ.real (B i) ≤ θ)
    (g E : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {W : Torus d m → ℝ} (hW0 : ∀ q, 0 ≤ W q) (hW1 : ∀ q, W q ≤ 1)
    {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hgood : ∀ᵐ ω ∂μ, ω ∈ S → ∃ T : Finset (Torus d m), (∀ i, i ∉ T → ω ∈ B i) ∧
      ((Fintype.card (Torus d m) : ℝ))⁻¹ * ∑ y, columnSum g E s W (φ ω) y ≤
        8 * (((Fintype.card (Torus d m) : ℝ))⁻¹ * lossSum (shiftedPotential g E (φ ω)) s T) +
          a * (((Fintype.card (Torus d m) : ℝ))⁻¹ * ∑ i, torusIm g E t (φ ω) i) + b) :
    ∫ ω, columnSum g E s W ω 0 ∂torusLaw d m ≤
      8 * (M * θ + ∫ ω, max 0 (torusIm g E s ω 0 - M) ∂torusLaw d m) +
        a * (∫ ω, torusIm g E t ω 0 ∂torusLaw d m) + b + μ.real Sᶜ / s := by
  classical
  have pull : ∀ f : TorusConfiguration d m → ℝ, Measurable f → ∫ ω, f ω ∂torusLaw d m = ∫ ω, f (φ ω) ∂μ := by
    intro f hf
    rw [← hLaw]
    exact integral_map hφ.aemeasurable hf.aestronglyMeasurable
  have pullI : ∀ f : TorusConfiguration d m → ℝ, Measurable f → Integrable f (torusLaw d m) →
      Integrable (fun ω => f (φ ω)) μ := by
    intro f hf hi
    rw [← hLaw] at hi
    exact (integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).1 hi
  set N : ℝ := (Fintype.card (Torus d m) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  let β : Torus d m → Ω → ℝ := fun i => (toMeasurable μ (B i)).indicator fun _ => 1
  have hβ0 : ∀ i ω, 0 ≤ β i ω := fun i ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω
  have hβi : ∀ i, Integrable (β i) μ := fun i =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_toMeasurable μ (B i))
  have hβm : ∀ i, ∫ ω, β i ω ∂μ ≤ θ := by
    intro i
    rw [integral_indicator_const _ (measurableSet_toMeasurable μ (B i)), smul_eq_mul, mul_one, Measure.real,
      measure_toMeasurable]
    exact hB i
  let e : TorusConfiguration d m → Torus d m → ℝ := fun ω i => max 0 (torusIm g E s ω i - M)
  have hem : ∀ i, Measurable fun ω => e ω i := fun i =>
    measurable_const.max ((torusIm_measurable g E s i).sub_const M)
  have hei : ∀ i, Integrable (fun ω => e ω i) (torusLaw d m) := fun i =>
    Integrable.of_bound (hem i).aestronglyMeasurable s⁻¹ (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (by positivity) ((sub_le_self _ hM).trans (torusIm_le g E hs ω i)))
  let Y : Ω → ℝ := fun ω => N⁻¹ * ∑ i, (M * β i ω + e (φ ω) i)
  let Z : Ω → ℝ := fun ω => N⁻¹ * ∑ i, torusIm g E t (φ ω) i
  let V : Ω → ℝ := Sᶜ.indicator fun _ => s⁻¹
  have hYi : ∀ i, Integrable (fun ω => M * β i ω + e (φ ω) i) μ := fun i =>
    ((hβi i).const_mul M).add (pullI _ (hem i) (hei i))
  have hZi : ∀ i, Integrable (fun ω => torusIm g E t (φ ω) i) μ := fun i =>
    pullI _ (torusIm_measurable g E t i) (torusIm_integrable g E ht i)
  have iY : Integrable Y μ := (integrable_finsetSum _ fun i _ => hYi i).const_mul _
  have iZ : Integrable Z μ := (integrable_finsetSum _ fun i _ => hZi i).const_mul _
  have iV : Integrable V μ := (integrable_const _).indicator hS.compl
  have bY : ∫ ω, Y ω ∂μ ≤ M * θ + ∫ ω, max 0 (torusIm g E s ω 0 - M) ∂torusLaw d m := by
    refine integral_site_mean μ _ hYi _ fun i => ?_
    rw [integral_add ((hβi i).const_mul M) (pullI _ (hem i) (hei i)), integral_const_mul, ← pull _ (hem i)]
    refine add_le_add (mul_le_mul_of_nonneg_left (hβm i) hM) (le_of_eq ?_)
    exact torusIm_root (fun x => max 0 (x - M)) g E s i
  have bZ : ∫ ω, Z ω ∂μ ≤ ∫ ω, torusIm g E t ω 0 ∂torusLaw d m := by
    refine integral_site_mean μ _ hZi _ fun i => ?_
    rw [← pull _ (torusIm_measurable g E t i)]
    exact (torusIm_root (fun x => x) g E t i).le
  have bV : ∫ ω, V ω ∂μ = μ.real Sᶜ / s := by
    rw [integral_indicator_const _ hS.compl, smul_eq_mul, div_eq_mul_inv]
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg hM (hβ0 i ω)) (le_max_left _ _))
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    torusIm_nonneg g E ht (φ ω) i)
  rw [columnSum_mean g E hs hW0 hW1]
  have hXm : Measurable fun ω : TorusConfiguration d m => N⁻¹ * ∑ y, columnSum g E s W ω y :=
    (Finset.measurable_sum _ fun y _ => columnSum_measurable g E s W y).const_mul _
  rw [pull _ hXm]
  have i1 : Integrable (fun ω => 8 * Y ω + a * Z ω) μ := (iY.const_mul 8).add (iZ.const_mul a)
  have i2 : Integrable (fun ω => 8 * Y ω + a * Z ω + b) μ := i1.add (integrable_const b)
  have iR : Integrable (fun ω => 8 * Y ω + a * Z ω + b + V ω) μ := i2.add iV
  have hle : ∫ ω, N⁻¹ * ∑ y, columnSum g E s W (φ ω) y ∂μ ≤ ∫ ω, (8 * Y ω + a * Z ω + b + V ω) ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) iR ?_
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => columnSum_nonneg g E hs hW0 _ y)
    filter_upwards [hgood] with ω hω
    by_cases hωS : ω ∈ S
    · obtain ⟨T, hT, hbound⟩ := hω hωS
      have hV : V ω = 0 := Set.indicator_of_notMem (show ω ∉ Sᶜ from fun h => h hωS) _
      have hl := loss_le g E s (φ ω) T hM (fun i => β i ω) (fun i => hβ0 i ω) fun i hi =>
        Set.indicator_of_mem (subset_toMeasurable μ (B i) (hT i hi)) _
      have hl2 : N⁻¹ * lossSum (shiftedPotential g E (φ ω)) s T ≤ Y ω :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      change _ ≤ 8 * Y ω + a * Z ω + b + V ω
      rw [hV]
      change _ ≤ 8 * (N⁻¹ * lossSum (shiftedPotential g E (φ ω)) s T) + a * Z ω + b at hbound
      linarith
    · have hV : V ω = s⁻¹ := Set.indicator_of_mem (show ω ∈ Sᶜ from hωS) _
      have h1 : N⁻¹ * ∑ y, columnSum g E s W (φ ω) y ≤ s⁻¹ := by
        rw [inv_mul_le_iff₀ hN0]
        refine (Finset.sum_le_sum fun y _ => (columnSum_le_im g E hs hW1 _ y).trans (torusIm_le g E hs _ y)).trans ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change _ ≤ 8 * Y ω + a * Z ω + b + V ω
      rw [hV]
      have := hY0 ω
      have := mul_nonneg ha (hZ0 ω)
      linarith
  refine hle.trans ?_
  have c1 : ∫ ω, 8 * Y ω ∂μ = 8 * ∫ ω, Y ω ∂μ := integral_const_mul _ _
  have c2 : ∫ ω, a * Z ω ∂μ = a * ∫ ω, Z ω ∂μ := integral_const_mul _ _
  rw [integral_add i2 iV, integral_add i1 (integrable_const b),
    integral_add (iY.const_mul 8) (iZ.const_mul a), c1, c2, bV]
  have hb' : ∫ _ω : Ω, b ∂μ = b := by simp
  rw [hb']
  have := mul_le_mul_of_nonneg_left bZ ha
  linarith

end AndersonDiffusion.Fixed
