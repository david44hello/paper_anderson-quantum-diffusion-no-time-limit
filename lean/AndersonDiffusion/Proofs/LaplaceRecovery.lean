-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# From exponential averages to a fixed time, Step 3 of the proof of Theorem 1.1

If all exponential averages of a bounded family of random functions tend to zero in mean, and the
functions are equicontinuous in mean to the right of the time one, then their values at the time
one tend to zero in mean.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace AndersonDiffusion.LaplaceRecovery

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private noncomputable def average (Y : ℝ → Ω → ℂ) (f : ℝ → ℝ) (ω : Ω) : ℂ :=
  ∫ t in Ioi (0 : ℝ), f t • Y t ω

section Estimates

variable {Y : ℝ → Ω → ℂ} {C : ℝ} {f : ℝ → ℝ}
  (hm : Measurable (Function.uncurry Y))
  (hb : ∀ t, 0 ≤ t → ∀ ω, ‖Y t ω‖ ≤ C)

include hm hb

private lemma integrable_section (hf : IntegrableOn f (Ioi 0)) (ω : Ω) :
    IntegrableOn (fun t ↦ f t • Y t ω) (Ioi 0) := by
  refine Integrable.smul_bdd hf C (hm.of_uncurry_right (y := ω)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact hb t (le_of_lt ht) ω

private lemma integrable_product (P : Measure Ω) [IsProbabilityMeasure P]
    (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun p : ℝ × Ω ↦ f p.1 • Y p.1 p.2)
      ((volume.restrict (Ioi 0)).prod P) := by
  refine (Integrable.comp_fst hf P).smul_bdd C hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))))] with p hp
  exact hb p.1 (le_of_lt hp) p.2

private lemma integrable_average (P : Measure Ω) [IsProbabilityMeasure P]
    (hf : IntegrableOn f (Ioi 0)) : Integrable (average Y f) P :=
  (integrable_product hm hb P hf).integral_prod_right

private lemma mean_norm_average_le (P : Measure Ω) [IsProbabilityMeasure P]
    (hf : IntegrableOn f (Ioi 0)) :
    ∫ ω, ‖average Y f ω‖ ∂P ≤ ∫ t in Ioi (0 : ℝ), |f t| * ∫ ω, ‖Y t ω‖ ∂P := by
  have hi := integrable_product hm hb P hf
  calc
    _ ≤ ∫ ω, (∫ t in Ioi (0 : ℝ), ‖f t • Y t ω‖) ∂P :=
      integral_mono hi.integral_prod_right.norm hi.integral_norm_prod_right
        (fun _ ↦ norm_integral_le_integral_norm _)
    _ = ∫ t in Ioi (0 : ℝ), ∫ ω, ‖f t • Y t ω‖ ∂P :=
      (integral_integral_swap (f := fun t ω ↦ ‖f t • Y t ω‖) hi.norm).symm
    _ = _ := by simp only [norm_smul, Real.norm_eq_abs, integral_const_mul]

end Estimates

omit [IsProbabilityMeasure P] in
private lemma mean_triangle {A B : Ω → ℂ} (hA : Integrable A P) (hB : Integrable B P) :
    ∫ ω, ‖A ω‖ ∂P ≤ (∫ ω, ‖B ω‖ ∂P) + ∫ ω, ‖A ω - B ω‖ ∂P := by
  rw [← integral_add hB.norm (hA.sub' hB).norm]
  exact integral_mono hA.norm (hB.norm.add (hA.sub' hB).norm)
    (fun _ ↦ norm_le_norm_add_norm_sub' _ _)

private lemma compare_weights (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℂ} {C : ℝ} (hm : Measurable (Function.uncurry Y))
    (hb : ∀ t, 0 ≤ t → ∀ ω, ‖Y t ω‖ ≤ C)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) :
    ∫ ω, ‖average Y f ω‖ ∂P ≤
      (∫ ω, ‖average Y g ω‖ ∂P) + (∫ t in Ioi (0 : ℝ), |f t - g t|) * C := by
  have hF := integrable_average hm hb P hf
  have hG := integrable_average hm hb P hg
  refine (mean_triangle hF hG).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∫ _ : Ω, ((∫ t in Ioi (0 : ℝ), |f t - g t|) * C) ∂P := by
      refine integral_mono (hF.sub hG).norm (integrable_const _) fun ω ↦ ?_
      change ‖average Y f ω - average Y g ω‖ ≤ _
      unfold average
      rw [← integral_sub (integrable_section hm hb hf ω) (integrable_section hm hb hg ω),
        ← integral_mul_const]
      refine norm_integral_le_of_norm_le ((hf.integrable.sub hg).abs.mul_const C) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb t (le_of_lt ht) ω) (abs_nonneg _)
    _ = _ := by simp

private noncomputable def kernel (α t : ℝ) : ℝ := Real.exp (-(α * t))

private lemma integrable_kernel {α : ℝ} (hα : 0 < α) :
    IntegrableOn (kernel α) (Ioi 0) := by
  unfold kernel
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0

private lemma mean_norm_sum_le (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : ℝ → Ω → ℂ} {C : ℝ} (hm : Measurable (Function.uncurry Y))
    (hb : ∀ t, 0 ≤ t → ∀ ω, ‖Y t ω‖ ≤ C)
    (s : Finset ℝ) (c : ℝ → ℝ) (hs : ∀ α ∈ s, 0 < α) :
    ∫ ω, ‖average Y (fun t ↦ ∑ α ∈ s, c α * kernel α t) ω‖ ∂P ≤
      ∑ α ∈ s, |c α| * ∫ ω, ‖average Y (kernel α) ω‖ ∂P := by
  have hsum (ω : Ω) : average Y (fun t ↦ ∑ α ∈ s, c α * kernel α t) ω =
      ∑ α ∈ s, c α • average Y (kernel α) ω := by
    unfold average
    simp only [Finset.sum_smul, mul_smul]
    rw [integral_finsetSum]
    · simp only [integral_smul]
    · intro α hα
      exact (integrable_section hm hb (integrable_kernel (hs α hα)) ω).integrable.smul (c α)
  have hi : ∀ α ∈ s, Integrable (fun ω ↦ |c α| * ‖average Y (kernel α) ω‖) P :=
    fun α hα ↦ (integrable_average hm hb P (integrable_kernel (hs α hα))).norm.const_mul _
  calc
    _ ≤ ∫ ω, ∑ α ∈ s, |c α| * ‖average Y (kernel α) ω‖ ∂P := by
      refine integral_mono_of_nonneg (ae_of_all _ (fun _ ↦ norm_nonneg _))
        (integrable_finsetSum s hi) (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [hsum]
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_sum_le s (fun α ↦ c α • average Y (kernel α) ω)
    _ = _ := by
      rw [integral_finsetSum s hi]
      simp only [integral_const_mul]

/-- If all exponential averages tend to zero in mean, so do the averages with every integrable
weight that sums of exponentials approximate in `L¹`. -/
private lemma tendsto_average {Y : ℕ → ℝ → Ω → ℂ} {C : ℝ}
    (hm : ∀ n, Measurable (Function.uncurry (Y n)))
    (hb : ∀ n t, 0 ≤ t → ∀ ω, ‖Y n t ω‖ ≤ C)
    (hlap : ∀ α : ℝ, 0 < α →
      Tendsto (fun n ↦ ∫ ω, ‖average (Y n) (kernel α) ω‖ ∂P) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (s : Finset ℝ) (c : ℝ → ℝ), (∀ α ∈ s, 0 < α) ∧
      ∫ t in Ioi (0 : ℝ), |f t - ∑ α ∈ s, c α * kernel α t| ≤ ε) :
    Tendsto (fun n ↦ ∫ ω, ‖average (Y n) f ω‖ ∂P) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (integral_nonneg fun _ ↦ norm_nonneg _), ?_⟩
  intro ε hε
  have hC : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨s, c, hs, herr⟩ := happrox _ (div_pos (half_pos hε) hC)
  let g := fun t ↦ ∑ α ∈ s, c α * kernel α t
  have hg : IntegrableOn g (Ioi 0) :=
    integrable_finsetSum s fun α hα ↦
      (integrable_kernel (hs α hα)).integrable.const_mul (c α)
  have hsum : Tendsto
      (fun n ↦ ∑ α ∈ s, |c α| * ∫ ω, ‖average (Y n) (kernel α) ω‖ ∂P)
      atTop (𝓝 (∑ _α ∈ s, (0 : ℝ))) := by
    refine tendsto_finsetSum s fun α hα ↦ ?_
    simpa only [mul_zero] using (hlap α (hs α hα)).const_mul |c α|
  rw [Finset.sum_const_zero] at hsum
  filter_upwards [hsum.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hb' : ∀ t, 0 ≤ t → ∀ ω, ‖Y n t ω‖ ≤ max C 1 :=
    fun t ht ω ↦ (hb n t ht ω).trans (le_max_left _ _)
  refine (compare_weights P (hm n) hb' hf hg).trans_lt ?_
  exact (add_lt_add_of_lt_of_le ((mean_norm_sum_le P (hm n) (hb n) s c hs).trans_lt hn)
    ((le_div_iff₀ hC).mp herr)).trans_eq (add_halves ε)

/-- For a nonnegative weight of mass one, the mean of `|Y 1|` is at most the mean of the weighted
average plus the mean oscillation on the support of the weight. -/
private lemma recover_estimate {Y : ℝ → Ω → ℂ} {C ε : ℝ}
    (hm : Measurable (Function.uncurry Y))
    (hb : ∀ t, 0 ≤ t → ∀ ω, ‖Y t ω‖ ≤ C)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hpos : ∀ t, 0 ≤ f t)
    (hmass : (∫ t in Ioi (0 : ℝ), f t) = 1)
    (hosc : ∀ t, f t ≠ 0 → ∫ ω, ‖Y t ω - Y 1 ω‖ ∂P ≤ ε) :
    ∫ ω, ‖Y 1 ω‖ ∂P ≤ (∫ ω, ‖average Y f ω‖ ∂P) + ε := by
  have hm₁ : Measurable (Y 1) := hm.of_uncurry_left
  have hi₁ : Integrable (Y 1) P := (integrable_const C).mono' hm₁.aestronglyMeasurable
    (ae_of_all _ (hb 1 zero_le_one))
  let Z := fun t ω ↦ Y t ω - Y 1 ω
  have hmZ : Measurable (Function.uncurry Z) := hm.sub (hm₁.comp measurable_snd)
  have hbZ : ∀ t, 0 ≤ t → ∀ ω, ‖Z t ω‖ ≤ C + C := fun t ht ω ↦
    (norm_sub_le _ _).trans (add_le_add (hb t ht ω) (hb 1 zero_le_one ω))
  have heq (ω : Ω) : ‖Y 1 ω - average Y f ω‖ = ‖average Z f ω‖ := by
    rw [norm_sub_rev]
    simp only [average, Z, smul_sub, integral_sub (integrable_section hm hb hf ω)
      (hf.integrable.smul_const (Y 1 ω)), integral_smul_const, hmass, one_smul]
  refine (mean_triangle hi₁ (integrable_average hm hb P hf)).trans (add_le_add le_rfl ?_)
  simp_rw [heq]
  refine (mean_norm_average_le hmZ hbZ P hf).trans ?_
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), f t * ε := by
      refine integral_mono_of_nonneg
        (ae_of_all _ fun t ↦ mul_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))
        (hf.integrable.mul_const ε) (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [abs_of_nonneg (hpos t)]
      by_cases ht : f t = 0
      · simp only [ht, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (hosc t ht) (hpos t)
    _ = ε := by rw [integral_mul_const, hmass, one_mul]

/-- On a probability space: if all exponential averages of the jointly measurable and uniformly bounded
functions `Y n` tend to zero in mean, and the `Y n` are equicontinuous in mean to the right of the time one,
then `Y n 1` tends to zero in mean. The hypothesis `hdense` is the density of the exponentials, which
`exponentials_dense_proof` proves. -/
theorem tendsto_of_laplace (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → ℝ → Ω → ℂ) {C : ℝ}
    (hdense : ∀ (φ : ℝ → ℝ), IntegrableOn φ (Set.Ioi 0) → ∀ ε : ℝ, 0 < ε →
      ∃ (s : Finset ℝ) (c : ℝ → ℝ), (∀ α ∈ s, 0 < α) ∧
        ∫ t in Set.Ioi (0 : ℝ), |φ t - ∑ α ∈ s, c α * Real.exp (-(α * t))| ≤ ε)
    (hm : ∀ n, Measurable (Function.uncurry (Y n)))
    (hb : ∀ n τ, 0 ≤ τ → ∀ ω, ‖Y n τ ω‖ ≤ C)
    (hequi : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ τ ∈ Set.Icc 1 (1 + δ),
      ∫ ω, ‖Y n τ ω - Y n 1 ω‖ ∂P ≤ ε)
    (hlap : ∀ α : ℝ, 0 < α → Tendsto (fun n ↦ ∫ ω, ‖∫ τ in Set.Ioi (0 : ℝ),
      (Real.exp (-(α * τ)) : ℂ) * Y n τ ω‖ ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, ‖Y n 1 ω‖ ∂P) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (integral_nonneg fun _ ↦ norm_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hosc⟩ := hequi _ (half_pos hε)
  let I := Icc (1 : ℝ) (1 + δ)
  let φ := I.indicator (fun _ ↦ δ⁻¹)
  have hI : I ⊆ Ioi (0 : ℝ) := fun _ ht ↦ zero_lt_one.trans_le ht.1
  have hφ : IntegrableOn φ (Ioi 0) := by
    have hi : IntegrableOn (fun _ ↦ δ⁻¹) I := integrableOn_const measure_Icc_lt_top.ne
    exact (hi.integrable_indicator measurableSet_Icc).integrableOn
  have hpos : ∀ t, 0 ≤ φ t := indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hδ.le)
  have hmass : (∫ t in Ioi (0 : ℝ), φ t) = 1 := by
    unfold φ I
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right hI,
      setIntegral_const, Real.volume_real_Icc_of_le (le_add_of_nonneg_right hδ.le),
      add_sub_cancel_left, smul_eq_mul, mul_inv_cancel₀ hδ.ne']
  have hker : ∀ α : ℝ, 0 < α →
      Tendsto (fun n ↦ ∫ ω, ‖average (Y n) (kernel α) ω‖ ∂P) atTop (𝓝 0) := by
    intro α hα
    simpa only [average, kernel, Complex.real_smul] using hlap α hα
  have havg := tendsto_average hm hb hker hφ (hdense φ hφ)
  filter_upwards [hosc, havg.eventually (gt_mem_nhds (half_pos hε))] with n hn hsmall
  have hrec := recover_estimate (hm n) (hb n) hφ hpos hmass
    (fun t ht ↦ hn t (mem_of_indicator_ne_zero ht))
  exact hrec.trans_lt ((add_lt_add_left hsmall _).trans_eq (add_halves ε))

end AndersonDiffusion.LaplaceRecovery
