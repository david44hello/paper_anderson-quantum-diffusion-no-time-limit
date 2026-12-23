-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Laws
public import AndersonDiffusion.Proofs.Basic
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Convergence of laws, density of exponentials and time averages

* `l1_levy`: random probability laws whose characteristic functions converge in mean converge weakly
  in mean. This is used in Step 4 of the proof of Theorem 1.1.
* `exponentials_dense_proof`: the span of the exponentials is dense in `L¹([0,∞))`, for Step 3 of
  that proof.
* `eq_4_5_truncation_proof`: the bound (4.5) for the tail of a law by its characteristic function.
* `thm_1_2_1_cesaro_proof`: the step from (1.8) to (1.9).
* `eq_6_1_of_bounds`: the bound (6.1), with the commutator bound for the filter and the Laplace
  bound for the phase seminorm as hypotheses.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexOrder

variable {d : ℕ}

/-! ## Convergence of random probability laws from their characteristic functions -/

/-- The mean of the laws which are `mu om` for `om ∈ S` and `nu` for the other `om`. -/
noncomputable def convergenceMix {Om : Type*} [MeasurableSpace Om] (P : Measure Om)
    (mu : Om → Measure (Vec d)) (hmeas : Measurable mu) (nu : Measure (Vec d)) (S : Set Om)
    (hS : MeasurableSet S) : Measure (Vec d) :=
  (ProbabilityTheory.Kernel.comp
    (⟨by classical exact S.piecewise mu fun _ => nu, by
      classical exact hmeas.piecewise hS measurable_const⟩ : ProbabilityTheory.Kernel Om (Vec d))
    (ProbabilityTheory.Kernel.const Unit P)) ()

section Mix

variable {Om : Type*} [MeasurableSpace Om] (P : Measure Om) [IsProbabilityMeasure P]
  (mu : Om → Measure (Vec d)) (hmeas : Measurable mu) (hprob : ∀ om, IsProbabilityMeasure (mu om))
  (nu : Measure (Vec d)) [IsProbabilityMeasure nu] (S : Set Om) (hS : MeasurableSet S)

include hprob in
theorem convergence_mix_prob : IsProbabilityMeasure (convergenceMix P mu hmeas nu S hS) := by
  classical
  have hk : ProbabilityTheory.IsMarkovKernel
      (⟨S.piecewise mu fun _ => nu, hmeas.piecewise hS measurable_const⟩ :
        ProbabilityTheory.Kernel Om (Vec d)) := by
    refine ⟨fun om => ?_⟩
    change IsProbabilityMeasure (S.piecewise mu (fun _ => nu) om)
    by_cases h : om ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ h]; exact hprob om
    · rw [Set.piecewise_eq_of_notMem _ _ _ h]; infer_instance
  unfold convergenceMix
  infer_instance

include hprob in
theorem convergence_mix_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Vec d → E)
    (hf : ∀ m : Measure (Vec d), IsProbabilityMeasure m → Integrable f m) :
    ∫ y, f y ∂convergenceMix P mu hmeas nu S hS - ∫ y, f y ∂nu =
      ∫ om in S, (∫ y, f y ∂mu om - ∫ y, f y ∂nu) ∂P := by
  classical
  have hint := hf _ (convergence_mix_prob P mu hmeas hprob nu S hS)
  have hint' := hint
  unfold convergenceMix at hint' ⊢
  have h1 := hint'.integral_comp
  rw [ProbabilityTheory.Kernel.integral_comp hint']
  simp only [ProbabilityTheory.Kernel.const_apply, ProbabilityTheory.Kernel.coe_mk] at h1 ⊢
  have h2 : ∫ y, f y ∂nu = ∫ _ : Om, (∫ y, f y ∂nu) ∂P := by simp
  conv_lhs => rw [h2]
  rw [← integral_sub h1 (integrable_const _), ← integral_indicator hS]
  refine integral_congr_ae (.of_forall fun om => ?_)
  by_cases h : om ∈ S <;> simp [h]

end Mix

/-- Continuity of random laws in mean: if the characteristic functions of the random probability
laws `mu n` converge to the one of `nu` in `L¹(P)`, pointwise in the frequency, then the integrals
of every bounded continuous function converge in `L¹(P)`. -/
theorem l1_levy {Om : Type*} [MeasurableSpace Om] (P : Measure Om) [IsProbabilityMeasure P]
    (mu : ℕ → Om → Measure (Vec d)) (nu : Measure (Vec d)) [IsProbabilityMeasure nu]
    (hprob : ∀ n om, IsProbabilityMeasure (mu n om)) (hmeas : ∀ n, Measurable (mu n))
    (hchar : ∀ xi, Tendsto (fun n => ∫ om, ‖charFun (mu n om) xi - charFun nu xi‖ ∂P) atTop (𝓝 0))
    (f : Vec d → ℝ) (hf : Continuous f) (hb : ∃ C, ∀ y, |f y| ≤ C) :
    Tendsto (fun n => ∫ om, |∫ y, f y ∂mu n om - ∫ y, f y ∂nu| ∂P) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC⟩ := hb
  let F : BoundedContinuousFunction (Vec d) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup f hf C hC
  have hfi : ∀ m : Measure (Vec d), IsProbabilityMeasure m → Integrable f m := fun m _ =>
    Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hei : ∀ (xi : Vec d) (m : Measure (Vec d)), IsProbabilityMeasure m →
      Integrable (fun x : Vec d => Complex.exp ((⟪x, xi⟫_ℝ : ℂ) * Complex.I)) m := fun xi m _ =>
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun x => by
      rw [Complex.norm_exp_ofReal_mul_I])
  -- measurability of the integrals in the parameter
  have hM : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Vec d → E)
      (_ : StronglyMeasurable h) (n : ℕ), AEStronglyMeasurable (fun om => ∫ y, h y ∂mu n om) P := by
    intro E _ _ h hh n
    have : ProbabilityTheory.IsMarkovKernel
        (⟨mu n, hmeas n⟩ : ProbabilityTheory.Kernel Om (Vec d)) := ⟨hprob n⟩
    exact (StronglyMeasurable.integral_kernel_prod_right (κ := ⟨mu n, hmeas n⟩)
      (f := fun _ => h) (hh.comp_measurable measurable_snd)).aestronglyMeasurable
  have hDi : ∀ n, Integrable (fun om => ∫ y, f y ∂mu n om - ∫ y, f y ∂nu) P := fun n => by
    refine Integrable.sub ?_ (integrable_const _)
    refine Integrable.of_bound (hM f hf.stronglyMeasurable n) C (.of_forall fun om => ?_)
    have := hprob n om
    simpa using norm_integral_le_of_norm_le_const (μ := mu n om) (f := f) (C := C)
      (.of_forall fun y => by simpa using hC y)
  have key : ∀ S : ℕ → Set Om, (∀ n, MeasurableSet (S n)) →
      Tendsto (fun n => ∫ om in S n, (∫ y, f y ∂mu n om - ∫ y, f y ∂nu) ∂P) atTop (𝓝 0) := by
    intro S hS
    let lam : ℕ → ProbabilityMeasure (Vec d) := fun n =>
      ⟨convergenceMix P (mu n) (hmeas n) nu (S n) (hS n),
        convergence_mix_prob P (mu n) (hmeas n) (hprob n) nu (S n) (hS n)⟩
    have hlam : Tendsto lam atTop (𝓝 (⟨nu, inferInstance⟩ : ProbabilityMeasure (Vec d))) := by
      refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun xi => ?_
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (hchar xi)
      have h1 := convergence_mix_integral P (mu n) (hmeas n) (hprob n) nu (S n) (hS n) _ (hei xi)
      change ‖charFun (convergenceMix P (mu n) (hmeas n) nu (S n) (hS n)) xi - charFun nu xi‖ ≤ _
      simp only [charFun_apply]
      rw [h1]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_le_integral ?_ (.of_forall fun _ => norm_nonneg _)
      refine Integrable.norm (Integrable.sub ?_ (integrable_const _))
      refine Integrable.of_bound (hM _ (Continuous.stronglyMeasurable (by fun_prop)) n) 1
        (.of_forall fun om => ?_)
      have := hprob n om
      simpa [charFun_apply] using norm_charFun_le_one (μ := mu n om) xi
    have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlam F).sub_const
      (∫ y, f y ∂nu)
    replace h2 : Tendsto (fun n => ∫ y, F y ∂(lam n : Measure (Vec d)) - ∫ y, f y ∂nu) atTop
        (𝓝 (∫ y, f y ∂nu - ∫ y, f y ∂nu)) := h2
    rw [sub_self] at h2
    refine h2.congr fun n => ?_
    exact convergence_mix_integral P (mu n) (hmeas n) (hprob n) nu (S n) (hS n) f hfi
  have hA : ∀ n, AEMeasurable (fun om => ∫ y, f y ∂mu n om - ∫ y, f y ∂nu) P := fun n =>
    (hDi n).aemeasurable
  have hDm : ∀ n, Measurable (fun om => ∫ y, f y ∂mu n om - ∫ y, f y ∂nu) := fun n => by
    have : ProbabilityTheory.IsMarkovKernel
        (⟨mu n, hmeas n⟩ : ProbabilityTheory.Kernel Om (Vec d)) := ⟨hprob n⟩
    exact ((StronglyMeasurable.integral_kernel_prod_right (κ := ⟨mu n, hmeas n⟩)
      (f := fun _ => f)
      (hf.stronglyMeasurable.comp_measurable measurable_snd)).measurable).sub_const _
  have hS : ∀ n, MeasurableSet {om | 0 ≤ ∫ y, f y ∂mu n om - ∫ y, f y ∂nu} := fun n =>
    measurableSet_le measurable_const (hDm n)
  have h4 := (key _ hS).sub (key _ fun n => (hS n).compl)
  rw [sub_zero] at h4
  refine h4.congr fun n => ?_
  rw [← integral_add_compl (hS n) (hDi n).abs, sub_eq_add_neg, ← integral_neg]
  congr 1
  · exact setIntegral_congr_fun (hS n) fun om hom => (abs_of_nonneg hom).symm
  · exact setIntegral_congr_fun (hS n).compl fun om hom =>
      (abs_of_neg (lt_of_not_ge fun h => hom h)).symm

/-! ## Density of the exponentials -/

/-- The density of the span of the exponentials `exp(-ατ)`, `α > 0`, in `L¹([0,∞))`. -/
theorem exponentials_dense_proof (φ : ℝ → ℝ) (hφ : IntegrableOn φ (Set.Ioi 0)) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (s : Finset ℝ) (c : ℝ → ℝ), (∀ α ∈ s, 0 < α) ∧
      ∫ t in Set.Ioi (0 : ℝ), |φ t - ∑ α ∈ s, c α * Real.exp (-(α * t))| ≤ ε := by
  obtain ⟨g, hgs, hg1, hgc, hgi⟩ := Integrable.exists_hasCompactSupport_integral_sub_le hφ
    (half_pos hε)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t, M < t → g t = 0 := by
    obtain ⟨M, hM⟩ := hgs.isCompact.bddAbove
    exact ⟨M, fun t ht => image_eq_zero_of_notMem_tsupport fun h => absurd (hM h) (not_le.2 ht)⟩
  let h : ℝ → ℝ := fun x => g (-Real.log x) / x
  have hh : Continuous h := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x = 0
    · subst hx
      have h0 : h =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.exp_pos (-M))] with x hx
        by_cases hx0 : x = 0
        · simp [h, hx0]
        · have h1 : |x| < Real.exp (-M) := by simpa using hx
          have h2 := (Real.log_lt_iff_lt_exp (abs_pos.2 hx0)).2 h1
          rw [Real.log_abs] at h2
          simp [h, hM (-Real.log x) (by linarith)]
      exact (continuousAt_const.congr h0.symm)
    · exact (hgc.continuousAt.comp (Real.continuousAt_log hx).neg).div continuousAt_id hx
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 h hh.continuousOn (ε / 2)
    (half_pos hε)
  refine ⟨(Finset.range (p.natDegree + 1)).image fun n : ℕ => (n : ℝ) + 1,
    fun α => p.coeff (⌊α⌋₊ - 1), ?_, ?_⟩
  · intro α hα
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hα
    positivity
  have hsum : ∀ t : ℝ, ∑ α ∈ (Finset.range (p.natDegree + 1)).image fun n : ℕ => (n : ℝ) + 1,
      p.coeff (⌊α⌋₊ - 1) * Real.exp (-(α * t)) = Real.exp (-t) * p.eval (Real.exp (-t)) := by
    intro t
    rw [Finset.sum_image fun a _ b _ hab => by exact_mod_cast add_right_cancel hab,
      Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
    rw [h1, Nat.add_sub_cancel, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hexp : IntegrableOn (fun t : ℝ => ε / 2 * Real.exp (-t)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).const_mul _
  have hbound : ∀ t ∈ Set.Ioi (0 : ℝ),
      |φ t - ∑ α ∈ (Finset.range (p.natDegree + 1)).image fun n : ℕ => (n : ℝ) + 1,
        p.coeff (⌊α⌋₊ - 1) * Real.exp (-(α * t))| ≤ ‖φ t - g t‖ + ε / 2 * Real.exp (-t) := by
    intro t ht
    rw [hsum]
    have h1 := (hp (Real.exp (-t)) ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by
      simpa using (Set.mem_Ioi.1 ht).le)⟩).le
    have h2 : g t = Real.exp (-t) * h (Real.exp (-t)) := by
      simp only [h, Real.log_exp, neg_neg]
      field_simp
    calc |φ t - Real.exp (-t) * p.eval (Real.exp (-t))|
        ≤ |φ t - g t| + |g t - Real.exp (-t) * p.eval (Real.exp (-t))| := abs_sub_le _ _ _
      _ = ‖φ t - g t‖ + |p.eval (Real.exp (-t)) - h (Real.exp (-t))| * Real.exp (-t) := by
          rw [h2, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm (h _),
            Real.norm_eq_abs, mul_comm (Real.exp (-t)) |_|]
      _ ≤ _ := by gcongr
  calc _ ≤ ∫ t in Set.Ioi (0 : ℝ), (‖φ t - g t‖ + ε / 2 * Real.exp (-t)) := by
        refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
          ((hφ.sub hgi).norm.add hexp) ?_
        exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hbound)
    _ = (∫ t in Set.Ioi (0 : ℝ), ‖φ t - g t‖) + ε / 2 := by
        have h1 : Integrable (fun t => ‖φ t - g t‖) (volume.restrict (Set.Ioi 0)) :=
          (hφ.sub hgi).norm
        rw [integral_add h1 hexp, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    _ ≤ ε := by linarith

/-! ## The truncation bound -/

theorem convergence_norm_symm_integral (G : ℝ → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hG : IntervalIntegrable G volume (-c) c) (hsymm : ∀ t, G (-t) = (starRingEnd ℂ) (G t))
    (hre : ∀ t, 0 ≤ (G t).re) :
    ‖∫ t in (-c)..c, G t‖ = ∫ t in (-c)..c, (G t).re := by
  have hcr : ∫ t in (-c)..c, (G t).re = (∫ t in (-c)..c, G t).re :=
    Complex.reCLM.intervalIntegral_comp_comm hG
  have hci : ∫ t in (-c)..c, (G t).im = (∫ t in (-c)..c, G t).im :=
    Complex.imCLM.intervalIntegral_comp_comm hG
  have hodd : ∫ t in (-c)..c, (G t).im = 0 := by
    have h1 := intervalIntegral.integral_comp_neg (a := -c) (b := c) fun t => (G t).im
    simp only [hsymm, Complex.conj_im, neg_neg, intervalIntegral.integral_neg] at h1
    linarith
  have h2 : 0 ≤ ∫ t in (-c)..c, (G t).re :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => hre t
  have h3 : ∫ t in (-c)..c, G t = ((∫ t in (-c)..c, (G t).re : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, hcr]
    · rw [Complex.ofReal_im, ← hci, hodd]
  rw [h3, Complex.norm_real, Real.norm_of_nonneg h2]

/-- The truncation bound for the maximum norm, for every probability measure on `ℝᵈ`. -/
theorem eq_4_5_truncation_proof (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (R : ℝ)
    (hR : 0 < R) :
    μ.real {x | R < ‖x.ofLp‖} ≤ 2 * ∑ j : Fin d, R / 4 * ∫ θ in (-(2 / R))..(2 / R),
      (1 - (∫ x, Complex.exp (Complex.I * (θ * x j : ℝ)) ∂μ).re) := by
  have hcoord : ∀ j : Fin d, μ.real {x | R < |x j|} ≤ 2 * (R / 4 * ∫ θ in (-(2 / R))..(2 / R),
      (1 - (∫ x, Complex.exp (Complex.I * (θ * x j : ℝ)) ∂μ).re)) := by
    intro j
    have h1 := measureReal_abs_inner_gt_le_integral_charFun (μ := μ)
      (a := EuclideanSpace.single j (1 : ℝ)) hR
    have h2 : ∀ t : ℝ, charFun μ (t • EuclideanSpace.single j (1 : ℝ)) =
        ∫ x, Complex.exp (Complex.I * (t * x j : ℝ)) ∂μ := by
      intro t
      rw [charFun_apply]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [inner_smul_right, EuclideanSpace.inner_single_right, mul_comm]
    have h3 : {x : Vec d | R < |⟪EuclideanSpace.single j (1 : ℝ), x⟫_ℝ|} = {x | R < |x j|} := by
      ext x
      simp [EuclideanSpace.inner_single_left]
    rw [h3, show -2 * R⁻¹ = -(2 / R) by ring, show 2 * R⁻¹ = 2 / R by ring,
      convergence_norm_symm_integral _ _ (by positivity) ?_ ?_ ?_] at h1
    · simp only [h2, Complex.sub_re, Complex.one_re] at h1
      linarith
    · refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.sub (continuous_charFun.comp (by fun_prop))
    · intro t
      rw [neg_smul, charFun_neg, map_sub, map_one]
    · intro t
      have := (Complex.re_le_norm _).trans
        (norm_charFun_le_one (μ := μ) (t • EuclideanSpace.single j (1 : ℝ)))
      rw [Complex.sub_re, Complex.one_re]
      linarith
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => hcoord j)
  refine le_trans (measureReal_mono (s₂ := ⋃ j : Fin d, {x : Vec d | R < |x j|}) ?_
    (measure_ne_top _ _)) (measureReal_iUnion_fintype_le _)
  intro x hx
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
  exact absurd hx (not_lt.2 ((pi_norm_le_iff_of_nonneg hR.le).2 hcon))

/-! ## Continuity of the wavepackets in the disorder and in time -/

theorem convergence_continuous_apply {X : Type*} [TopologicalSpace X] {T : X → Op d} {C : ℝ}
    (hC : ∀ x, ‖T x‖ ≤ C) (hT : ∀ ψ, Continuous fun x => T x ψ) {u : X → State d}
    (hu : Continuous u) : Continuous fun x => T x (u x) := by
  refine continuous_iff_continuousAt.2 fun x₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : Tendsto (fun x => C * ‖u x - u x₀‖ + ‖T x (u x₀) - T x₀ (u x₀)‖) (𝓝 x₀) (𝓝 0) := by
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 (hu.tendsto x₀)).const_mul C
    have h3 := tendsto_iff_norm_sub_tendsto_zero.1 ((hT (u x₀)).tendsto x₀)
    simpa using h2.add h3
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h1
  have h4 : T x (u x) - T x₀ (u x₀) = T x (u x - u x₀) + (T x (u x₀) - T x₀ (u x₀)) := by
    rw [map_sub]; abel
  rw [h4]
  exact (norm_add_le _ _).trans (add_le_add_left ((T x).le_of_opNorm_le (hC x) _) _)

theorem convergence_continuous_potential (ψ : State d) :
    Continuous fun ω : Disorder d => potentialOp ω ψ := by
  refine continuous_iff_continuousAt.2 fun ω₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 : ∀ ω : Disorder d, ‖potentialOp ω ψ - potentialOp ω₀ ψ‖ ^ 2 =
      ∑' x, |(ω x : ℝ) - (ω₀ x : ℝ)| ^ 2 * ‖ψ x‖ ^ 2 := by
    intro ω
    rw [norm_sq_eq_tsum]
    refine tsum_congr fun x => ?_
    have h2 : (potentialOp ω ψ - potentialOp ω₀ ψ) x =
        (((ω x : ℝ) - (ω₀ x : ℝ) : ℝ) : ℂ) * ψ x := by
      change ((ω x : ℝ) : ℂ) * ψ x - ((ω₀ x : ℝ) : ℂ) * ψ x = _
      push_cast
      ring
    rw [h2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  have h2 : Tendsto (fun ω : Disorder d => ∑' x, |(ω x : ℝ) - (ω₀ x : ℝ)| ^ 2 * ‖ψ x‖ ^ 2) (𝓝 ω₀)
      (𝓝 (∑' _ : Site d, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun x => 4 * ‖ψ x‖ ^ 2)
      ((summable_sq ψ).mul_left 4) (fun x => ?_) (.of_forall fun ω x => ?_)
    · have h3 : Continuous fun ω : Disorder d => |(ω x : ℝ) - (ω₀ x : ℝ)| ^ 2 * ‖ψ x‖ ^ 2 := by
        fun_prop
      simpa using h3.tendsto ω₀
    · rw [Real.norm_of_nonneg (by positivity)]
      have h3 : |(ω x : ℝ) - (ω₀ x : ℝ)| ≤ 2 := by
        have h4 := (ω x).2
        have h5 := (ω₀ x).2
        rw [abs_le]
        constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
      have h4 : |(ω x : ℝ) - (ω₀ x : ℝ)| ^ 2 ≤ 4 := by
        nlinarith [abs_nonneg ((ω x : ℝ) - (ω₀ x : ℝ))]
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
  rw [tsum_zero] at h2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  refine h3.congr fun ω => ?_
  rw [Function.comp_apply, ← h1, Real.sqrt_sq (norm_nonneg _)]

theorem convergence_continuous_hamiltonian (g : ℝ) (ψ : State d) :
    Continuous fun ω : Disorder d => hamiltonian g ω ψ :=
  (continuous_const (y := freeH d ψ)).add ((convergence_continuous_potential ψ).const_smul (g : ℂ))

theorem convergence_continuous_pow (g : ℝ) (n : ℕ) (ψ : State d) :
    Continuous fun ω : Disorder d => filterOp (fun u => (u : ℂ) ^ n) (hamiltonian g ω) ψ := by
  induction n with
  | zero =>
    have h : ∀ ω : Disorder d, filterOp (fun u => (u : ℂ) ^ 0) (hamiltonian g ω) = 1 := fun ω => by
      simpa using filterOp_one (hamiltonian_isSelfAdjoint g ω)
    simp only [h]
    exact continuous_const
  | succ n ih =>
    have h : ∀ ω : Disorder d, filterOp (fun u => (u : ℂ) ^ (n + 1)) (hamiltonian g ω) ψ =
        hamiltonian g ω (filterOp (fun u => (u : ℂ) ^ n) (hamiltonian g ω) ψ) := fun ω => by
      have h1 := filterOp_mul (hamiltonian_isSelfAdjoint g ω) (F := fun u : ℝ => (u : ℂ))
        (G := fun u : ℝ => (u : ℂ) ^ n) (by fun_prop) (by fun_prop)
      rw [filterOp_id (hamiltonian_isSelfAdjoint g ω)] at h1
      simp only [pow_succ', h1]
      rfl
    simp only [h]
    exact convergence_continuous_apply (norm_hamiltonian_le g)
      (convergence_continuous_hamiltonian g) ih

theorem convergence_continuous_polynomial (g : ℝ) (p : Polynomial ℝ) (ψ : State d) :
    Continuous fun ω : Disorder d =>
      filterOp (fun u => ((p.eval u : ℝ) : ℂ)) (hamiltonian g ω) ψ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : ∀ ω : Disorder d, filterOp (fun u => (((p + q).eval u : ℝ) : ℂ)) (hamiltonian g ω) ψ =
        filterOp (fun u => ((p.eval u : ℝ) : ℂ)) (hamiltonian g ω) ψ +
          filterOp (fun u => ((q.eval u : ℝ) : ℂ)) (hamiltonian g ω) ψ := fun ω => by
      have h1 := filterOp_add (hamiltonian_isSelfAdjoint g ω)
        (F := fun u => ((p.eval u : ℝ) : ℂ)) (G := fun u => ((q.eval u : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp p.continuous) (Complex.continuous_ofReal.comp q.continuous)
      simp only [Polynomial.eval_add, Complex.ofReal_add, h1]
      rfl
    simp only [h]
    exact hp.add hq
  | monomial n a =>
    have h : ∀ ω : Disorder d,
        filterOp (fun u => (((Polynomial.monomial n a).eval u : ℝ) : ℂ)) (hamiltonian g ω) ψ =
          (a : ℂ) • filterOp (fun u => (u : ℂ) ^ n) (hamiltonian g ω) ψ := fun ω => by
      simp only [Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [filterOp_const_mul (hamiltonian_isSelfAdjoint g ω) (a : ℂ) (by fun_prop)]
      rfl
    simp only [h]
    exact (convergence_continuous_pow g n ψ).const_smul (a : ℂ)

/-- For a continuous `F` the vector `F(H) ψ` depends continuously on the disorder in the product topology. -/
theorem convergence_continuous_filterOp (g : ℝ) {F : ℝ → ℂ} (hF : Continuous F) (ψ : State d) :
    Continuous fun ω : Disorder d => filterOp F (hamiltonian g ω) ψ := by
  refine continuous_of_uniform_approx_of_continuous fun V hV => ?_
  obtain ⟨ε, hε, hV⟩ := Metric.mem_uniformity_dist.1 hV
  have hψ : 0 < ‖ψ‖ + 1 := by positivity
  have hδ : 0 < ε / (2 * (‖ψ‖ + 1)) := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(2 * d + |g|)) (2 * d + |g|)
    (fun u => (F u).re) (Complex.continuous_re.comp hF).continuousOn _ hδ
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-(2 * d + |g|)) (2 * d + |g|)
    (fun u => (F u).im) (Complex.continuous_im.comp hF).continuousOn _ hδ
  have hpc : Continuous fun u : ℝ => ((p.eval u : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp p.continuous
  have hqc : Continuous fun u : ℝ => ((q.eval u : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp q.continuous
  refine ⟨fun ω => filterOp (fun u => ((p.eval u : ℝ) : ℂ)) (hamiltonian g ω) ψ +
    Complex.I • filterOp (fun u => ((q.eval u : ℝ) : ℂ)) (hamiltonian g ω) ψ,
    (convergence_continuous_polynomial g p ψ).add
      ((convergence_continuous_polynomial g q ψ).const_smul Complex.I), fun ω => hV ?_⟩
  have hA := hamiltonian_isSelfAdjoint g ω
  have h1 : filterOp F (hamiltonian g ω) ψ -
      (filterOp (fun u => ((p.eval u : ℝ) : ℂ)) (hamiltonian g ω) ψ +
        Complex.I • filterOp (fun u => ((q.eval u : ℝ) : ℂ)) (hamiltonian g ω) ψ) =
      filterOp (fun u => F u - (((p.eval u : ℝ) : ℂ) + Complex.I * ((q.eval u : ℝ) : ℂ)))
        (hamiltonian g ω) ψ := by
    have hIq : Continuous fun u : ℝ => Complex.I * ((q.eval u : ℝ) : ℂ) :=
      continuous_const.mul hqc
    have hpq : Continuous fun u : ℝ => ((p.eval u : ℝ) : ℂ) + Complex.I * ((q.eval u : ℝ) : ℂ) :=
      hpc.add hIq
    rw [filterOp_sub hA hF hpq, filterOp_add hA hpc hIq, filterOp_const_mul hA _ hqc]
    rfl
  rw [dist_eq_norm, h1]
  have h2 : ‖filterOp (fun u => F u - (((p.eval u : ℝ) : ℂ) + Complex.I * ((q.eval u : ℝ) : ℂ)))
      (hamiltonian g ω)‖ ≤ 2 * (ε / (2 * (‖ψ‖ + 1))) := by
    refine norm_filterOp_le hA _ (norm_hamiltonian_le g ω) (by positivity) fun u hu => ?_
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h3 := (hp u hu).le
    have h4 := (hq u hu).le
    rw [abs_sub_comm] at h3 h4
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im,
      zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
    linarith
  refine (ContinuousLinearMap.le_of_opNorm_le _ h2 ψ).trans_lt ?_
  have h3 : 2 * (ε / (2 * (‖ψ‖ + 1))) * ‖ψ‖ = ε * (‖ψ‖ / (‖ψ‖ + 1)) := by field_simp
  rw [h3]
  have h4 : ‖ψ‖ / (‖ψ‖ + 1) < 1 := (div_lt_one hψ).2 (by linarith)
  nlinarith

theorem convergence_continuous_evol (g t : ℝ) (ψ : State d) :
    Continuous fun ω : Disorder d => evol (hamiltonian g ω) t ψ := by
  simp only [fun ω : Disorder d => evol_eq_filterOp (hamiltonian_isSelfAdjoint g ω) t]
  exact convergence_continuous_filterOp g (by fun_prop) ψ

theorem convergence_norm_evol_le (g t : ℝ) (ω : Disorder d) : ‖evol (hamiltonian g ω) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
    rw [norm_evol_apply (hamiltonian_isSelfAdjoint g ω), one_mul]

theorem convergence_continuous_coord (x : Site d) : Continuous fun ψ : State d => ψ x :=
  (lp.lipschitzWith_one_eval (E := fun _ : Site d => ℂ) 2 x).continuous

theorem convergence_wave_continuous (g : ℝ) {F : ℝ → ℂ} (hF : Continuous F) (t : ℝ) :
    Continuous fun ω : Disorder d => wave g F t ω :=
  convergence_continuous_apply (convergence_norm_evol_le g t) (convergence_continuous_evol g t)
    (convergence_continuous_filterOp g hF (delta 0))

theorem convergence_wave_continuous_time (g : ℝ) (F : ℝ → ℂ) (ω : Disorder d) :
    Continuous fun t => wave g F t ω :=
  (continuous_evol (A := hamiltonian g ω)).clm_apply continuous_const

theorem convergence_norm_wave (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (ω : Disorder d) :
    ‖wave g F t ω‖ = ‖filterOp F (hamiltonian g ω) (delta 0)‖ :=
  norm_evol_apply (hamiltonian_isSelfAdjoint g ω) t _

theorem convergence_integrable {E : Type*} [NormedAddCommGroup E] {f : Disorder d → E}
    (hf : Continuous f) : Integrable f (disorder d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-! ## Exchange of sums over the sites and integrals -/

theorem convergence_hasSum {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : Site d → α → ℝ)
    (S : α → ℝ) (hf0 : ∀ x a, 0 ≤ f x a) (hfi : ∀ x, Integrable (f x) ν)
    (hS : ∀ a, HasSum (fun x => f x a) (S a)) (hSi : Integrable S ν) (c : Site d → ℝ)
    (hc : ∀ x, |c x| ≤ 1) :
    HasSum (fun x => c x * ∫ a, f x a ∂ν) (∫ a, ∑' x, c x * f x a ∂ν) := by
  have hs : Summable fun x => ∫ a, f x a ∂ν := by
    refine summable_of_sum_le (c := ∫ a, S a ∂ν) (fun x => integral_nonneg (hf0 x)) fun s => ?_
    rw [← integral_finsetSum _ fun x _ => hfi x]
    exact integral_mono (integrable_finsetSum _ fun x _ => hfi x) hSi fun a =>
      sum_le_hasSum s (fun x _ => hf0 x a) (hS a)
  have h := hasSum_integral_of_summable_integral_norm (F := fun x a => c x * f x a) (μ := ν)
    (fun x => (hfi x).const_mul _) (hs.of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun x =>
        integral_mono ((hfi x).const_mul _).norm (hfi x) fun a => ?_)
  · simpa only [integral_const_mul] using h
  · change ‖c x * f x a‖ ≤ f x a
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hf0 x a)]
    exact mul_le_of_le_one_left (hf0 x a) (hc x)

theorem convergence_hasSum_one {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (f : Site d → α → ℝ) (S : α → ℝ) (hf0 : ∀ x a, 0 ≤ f x a) (hfi : ∀ x, Integrable (f x) ν)
    (hS : ∀ a, HasSum (fun x => f x a) (S a)) (hSi : Integrable S ν) :
    HasSum (fun x => ∫ a, f x a ∂ν) (∫ a, S a ∂ν) := by
  have h := convergence_hasSum ν f S hf0 hfi hS hSi (fun _ => 1) (by simp)
  simpa only [one_mul, (hS _).tsum_eq] using h

theorem convergence_hasSum_sq (ψ : State d) : HasSum (fun x => ‖ψ x‖ ^ 2) (‖ψ‖ ^ 2) := by
  rw [norm_sq_eq_tsum]
  exact (summable_sq ψ).hasSum

theorem convergence_charZ_re (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (k : Vec d) (ω : Disorder d) :
    HasSum (fun x => Real.cos (dotSite k x) * ‖wave g F t ω x‖ ^ 2) (charZ g F t k ω).re := by
  have h1 : Summable fun x : Site d => Complex.exp (Complex.I * (dotSite k x : ℂ)) *
      ((‖wave g F t ω x‖ ^ 2 : ℝ) : ℂ) := by
    refine Summable.of_norm_bounded (summable_sq (wave g F t ω)) fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (norm_phase_le k x)
  have h2 := Complex.hasSum_re h1.hasSum
  refine h2.congr_fun fun x => ?_
  rw [Complex.re_mul_ofReal, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

theorem convergence_dotSite_zero_left (x : Site d) : dotSite 0 x = 0 := by simp [dotSite]

theorem convergence_charZ_zero (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (ω : Disorder d) :
    (charZ g F t 0 ω).re = ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 := by
  have h := convergence_charZ_re g F t 0 ω
  simp only [convergence_dotSite_zero_left, Real.cos_zero, one_mul] at h
  rw [h.unique (convergence_hasSum_sq _), convergence_norm_wave]

/-! ## The averaged position law -/

section Average

variable (g : ℝ) {F : ℝ → ℂ} (hF : Continuous F)
include hF

theorem convergence_wave_sq_integrable (t : ℝ) (x : Site d) :
    Integrable (fun ω : Disorder d => ‖wave g F t ω x‖ ^ 2) (disorder d) :=
  convergence_integrable
    (((convergence_continuous_coord x).comp (convergence_wave_continuous g hF t)).norm.pow 2)

theorem convergence_mass_integrable :
    Integrable (fun ω : Disorder d => ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2)
      (disorder d) :=
  convergence_integrable ((convergence_continuous_filterOp g hF (delta 0)).norm.pow 2)

omit hF in
theorem convergence_avgMass_nonneg : 0 ≤ avgMass d g F := integral_nonneg fun _ => by positivity

omit hF in
theorem convergence_avgLaw_nonneg (t : ℝ) (x : Site d) : 0 ≤ avgLaw g F t x :=
  mul_nonneg (inv_nonneg.2 (convergence_avgMass_nonneg g)) (integral_nonneg fun _ => by positivity)

theorem convergence_avgLaw_char (t : ℝ) (k : Vec d) :
    HasSum (fun x => Real.cos (dotSite k x) * avgLaw g F t x)
      ((avgMass d g F)⁻¹ * ∫ ω : Disorder d, (charZ g F t k ω).re ∂disorder d) := by
  have h := (convergence_hasSum (disorder d) (fun x ω => ‖wave g F t ω x‖ ^ 2)
    (fun ω => ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2) (fun _ _ => by positivity)
    (convergence_wave_sq_integrable g hF t)
    (fun ω => by rw [← convergence_norm_wave g F t ω]; exact convergence_hasSum_sq _)
    (convergence_mass_integrable g hF) (fun x => Real.cos (dotSite k x))
    fun x => Real.abs_cos_le_one _).mul_left (avgMass d g F)⁻¹
  simp only [(convergence_charZ_re g F t k _).tsum_eq] at h
  refine h.congr_fun fun x => ?_
  rw [avgLaw]
  ring

theorem convergence_avgLaw_hasSum (t : ℝ) :
    HasSum (fun x : Site d => avgLaw g F t x) ((avgMass d g F)⁻¹ * avgMass d g F) := by
  have h := convergence_avgLaw_char g hF t (0 : Vec d)
  simp only [convergence_dotSite_zero_left, Real.cos_zero, one_mul, convergence_charZ_zero] at h
  exact h

omit hF in
theorem convergence_inv_mul_le : (avgMass d g F)⁻¹ * avgMass d g F ≤ 1 := inv_mul_le_one

theorem convergence_avgLaw_le_one (t : ℝ) (x : Site d) : avgLaw g F t x ≤ 1 :=
  (le_hasSum (convergence_avgLaw_hasSum g hF t) x fun y _ => convergence_avgLaw_nonneg g t y).trans
    (convergence_inv_mul_le g)

theorem convergence_avgLaw_continuous (x : Site d) : Continuous fun t => avgLaw g F t x := by
  refine continuous_const.mul (continuous_of_dominated
    (bound := fun ω : Disorder d => ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2)
    (fun t => (convergence_wave_sq_integrable g hF t x).aestronglyMeasurable)
    (fun t => .of_forall fun ω => ?_) (convergence_mass_integrable g hF) (.of_forall fun ω => ?_))
  · rw [Real.norm_of_nonneg (by positivity), ← convergence_norm_wave g F t ω]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le _ x) 2
  · exact ((convergence_continuous_coord x).comp
      (convergence_wave_continuous_time g F ω)).norm.pow 2

end Average

/-! ## From the Abel averages to the Cesàro averages -/

section Average

variable (g : ℝ) {F : ℝ → ℂ} (hF : Continuous F)
include hF

theorem convergence_abel_integrable (η : ℝ) (hη : 0 < η) (x : Site d) :
    IntegrableOn (fun t => Real.exp (-(2 * η * t)) * avgLaw g F t x) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(2 * η * t))) (Set.Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -(2 * η)) (by linarith) 0
  refine Integrable.mono' h1 ?_ (.of_forall fun t => ?_)
  · exact ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(2 * η * t))).mul
      (convergence_avgLaw_continuous g hF x)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (convergence_avgLaw_nonneg g t x))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (convergence_avgLaw_le_one g hF t x)

omit hF in
theorem convergence_integral_exp (η : ℝ) (hη : 0 < η) :
    2 * η * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * η * t)) = 1 := by
  have h1 := integral_exp_mul_Ioi (a := -(2 * η)) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at h1
  rw [h1]
  field_simp

theorem convergence_abel_char (η : ℝ) (hη : 0 < η) (c : Site d → ℝ) (hc : ∀ x, |c x| ≤ 1) :
    HasSum (fun x => c x * abelLaw g F η x)
      (2 * η * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * η * t)) * ∑' x, c x * avgLaw g F t x) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(2 * η * t))) (Set.Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -(2 * η)) (by linarith) 0
  have h := (convergence_hasSum (volume.restrict (Set.Ioi (0 : ℝ)))
    (fun x t => Real.exp (-(2 * η * t)) * avgLaw g F t x)
    (fun t => Real.exp (-(2 * η * t)) * ((avgMass d g F)⁻¹ * avgMass d g F))
    (fun x t => mul_nonneg (Real.exp_pos _).le (convergence_avgLaw_nonneg g t x))
    (convergence_abel_integrable g hF η hη)
    (fun t => (convergence_avgLaw_hasSum g hF t).mul_left _) (h1.mul_const _) c hc).mul_left (2 * η)
  simp only [mul_left_comm (c _) (Real.exp _), tsum_mul_left] at h
  refine h.congr_fun fun x => ?_
  rw [abelLaw]
  ring

omit hF in
theorem convergence_abelLaw_nonneg (η : ℝ) (hη : 0 < η) (x : Site d) : 0 ≤ abelLaw g F η x :=
  mul_nonneg (by positivity) (integral_nonneg fun t =>
    mul_nonneg (Real.exp_pos _).le (convergence_avgLaw_nonneg g t x))

omit hF in
theorem convergence_cesaroLaw_nonneg (T : ℝ) (hT : 0 < T) (x : Site d) : 0 ≤ cesaroLaw g F T x :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT.le fun t _ =>
    convergence_avgLaw_nonneg g t x)

/-- The weight comparison `T⁻¹ 𝟏_{[0,T]}(t) ≤ (e²/2) · 2η exp(-2ηt)`, `η = 1/T`. -/
theorem convergence_cesaro_le_abel (T : ℝ) (hT : 0 < T) (x : Site d) :
    cesaroLaw g F T x ≤ Real.exp 2 / 2 * abelLaw g F T⁻¹ x := by
  have hi := convergence_abel_integrable g hF T⁻¹ (inv_pos.2 hT) x
  have hn : ∀ t, 0 ≤ Real.exp (-(2 * T⁻¹ * t)) * avgLaw g F t x := fun t =>
    mul_nonneg (Real.exp_pos _).le (convergence_avgLaw_nonneg g t x)
  have h1 : ∫ t in (0 : ℝ)..T, avgLaw g F t x ≤
      Real.exp 2 * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * T⁻¹ * t)) * avgLaw g F t x := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_const_mul]
    refine le_trans ?_ (setIntegral_mono_set (hi.const_mul _)
      (.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hn t))
      (ae_of_all _ fun t (ht : t ∈ Set.Ioc 0 T) => ht.1))
    refine setIntegral_mono_on
      (convergence_avgLaw_continuous g hF x).integrableOn_Ioc
      (IntegrableOn.mono_set (hi.const_mul _) Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
    rw [← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (convergence_avgLaw_nonneg g t x) (Real.one_le_exp ?_)
    have h2 : T⁻¹ * t ≤ 1 := by rw [inv_mul_le_one₀ hT]; exact ht.2
    linarith
  calc cesaroLaw g F T x ≤ T⁻¹ * (Real.exp 2 *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * T⁻¹ * t)) * avgLaw g F t x) :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.2 hT).le
    _ = _ := by rw [abelLaw]; ring

end Average

/-- The Abel averages control the Cesàro averages: the diffusive quantiles of the Abel averages
give those of the Cesàro averages. -/
theorem thm_1_2_1_cesaro_proof (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (habel : AbelQuantiles d g F) : CesaroQuantiles d g F := by
  intro ε hε
  have hFc : Continuous F := hF.smooth.continuous
  obtain ⟨a₀, ha₀, h⟩ := habel (ε / (Real.exp 2 / 2)) (by positivity)
  refine ⟨a₀, ha₀, fun a ha haa => ?_⟩
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually (h a ha haa), eventually_gt_atTop 0]
    with T hT hT0
  have hset : {x : Site d | ‖sitePoint x‖ / √T ∉ Set.Icc a a⁻¹} =
      {x | √T⁻¹ * ‖sitePoint x‖ ∉ Set.Icc a a⁻¹} := by
    simp only [Real.sqrt_inv, div_eq_inv_mul]
  rw [hset]
  set D : Set (Site d) := {x | √T⁻¹ * ‖sitePoint x‖ ∉ Set.Icc a a⁻¹}
  have hs : Summable fun x : Site d => abelLaw g F T⁻¹ x := by
    simpa only [one_mul] using
      (convergence_abel_char g hFc T⁻¹ (inv_pos.2 hT0) (fun _ => 1) (by simp)).summable
  have hle : ∀ x, D.indicator (cesaroLaw (d := d) g F T) x ≤
      Real.exp 2 / 2 * D.indicator (abelLaw (d := d) g F T⁻¹) x := fun x => by
    by_cases hx : x ∈ D
    · simpa only [Set.indicator_of_mem hx] using convergence_cesaro_le_abel g hFc T hT0 x
    · simp only [Set.indicator_of_notMem hx, mul_zero, le_refl]
  have hsD : Summable fun x => Real.exp 2 / 2 * D.indicator (abelLaw (d := d) g F T⁻¹) x :=
    (hs.indicator D).mul_left _
  have h0 : ∀ x, 0 ≤ D.indicator (cesaroLaw (d := d) g F T) x := fun x =>
    Set.indicator_nonneg (fun y _ => convergence_cesaroLaw_nonneg g T hT0 y) x
  calc siteMass (cesaroLaw (d := d) g F T) D
      ≤ ∑' x, Real.exp 2 / 2 * D.indicator (abelLaw (d := d) g F T⁻¹) x :=
        (hsD.of_nonneg_of_le h0 hle).tsum_le_tsum hle hsD
    _ = Real.exp 2 / 2 * siteMass (abelLaw (d := d) g F T⁻¹) D := by rw [tsum_mul_left]; rfl
    _ ≤ Real.exp 2 / 2 * (ε / (Real.exp 2 / 2)) := by gcongr
    _ = ε := by field_simp

/-! ## The characteristic function at a deterministic time -/

theorem convergence_phase_delta (k : Vec d) : phaseOp k (delta 0) = delta 0 := by
  refine lp.ext (funext fun x => ?_)
  rw [phaseOp_apply, delta_apply]
  by_cases hx : x = 0
  · simp [hx, dotSite]
  · simp [hx]

theorem convergence_phase_sub_wave (g : ℝ) (F : ℝ → ℂ) (t : ℝ) (k : Vec d) (ω : Disorder d) :
    phaseOp k (wave g F t ω) - wave g F t ω =
      comm (phaseOp k) (evol (hamiltonian g ω) t) (filterOp F (hamiltonian g ω) (delta 0)) +
        evol (hamiltonian g ω) t (comm (phaseOp k) (filterOp F (hamiltonian g ω)) (delta 0)) := by
  have h1 : ∀ (A B : Op d) (ψ : State d), comm A B ψ = A (B ψ) - B (A ψ) := fun _ _ _ => rfl
  rw [h1, h1, convergence_phase_delta, map_sub, wave]
  abel

theorem convergence_norm_phase_sub (k : Vec d) (ψ : State d) (z : ℝ)
    (hz : HasSum (fun x => Real.cos (dotSite k x) * ‖ψ x‖ ^ 2) z) :
    ‖phaseOp k ψ - ψ‖ ^ 2 = 2 * (‖ψ‖ ^ 2 - z) := by
  have h1 := ((convergence_hasSum_sq ψ).sub hz).mul_left 2
  refine (convergence_hasSum_sq (phaseOp k ψ - ψ)).unique (h1.congr_fun fun x => ?_)
  have h2 : (phaseOp k ψ - ψ) x = (Complex.exp ((dotSite k x : ℂ) * Complex.I) - 1) * ψ x := by
    change Complex.exp (Complex.I * (dotSite k x : ℂ)) * ψ x - ψ x = _
    rw [mul_comm Complex.I]
    ring
  rw [h2, norm_mul, mul_pow, Complex.sq_norm (Complex.exp _ - 1), Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Complex.one_re, Complex.one_im]
  linear_combination ‖ψ x‖ ^ 2 * Real.sin_sq_add_cos_sq (dotSite k x)

theorem convergence_continuous_comm (g : ℝ) {F : ℝ → ℂ} (hF : Continuous F) (t : ℝ) (k : Vec d) :
    Continuous fun ω : Disorder d => comm (phaseOp k) (evol (hamiltonian g ω) t)
      (filterOp F (hamiltonian g ω) (delta 0)) := by
  have h1 := convergence_continuous_filterOp g hF (delta (0 : Site d))
  exact ((phaseOp k).continuous.comp (convergence_wave_continuous g hF t)).sub
    (convergence_continuous_apply (convergence_norm_evol_le g t) (convergence_continuous_evol g t)
      ((phaseOp k).continuous.comp h1))

/-- For a continuous `F`: the decrease of the characteristic function at the time `t` is at most `ψ_k(t)² +
C²`, if `C` bounds the commutator of the phase with the filter for every disorder. -/
theorem convergence_mass_char_le (g : ℝ) {F : ℝ → ℂ} (hF : Continuous F) (t : ℝ) (k : Vec d)
    (C : ℝ)
    (hcomm : ∀ ω : Disorder d, ‖comm (phaseOp k) (filterOp F (hamiltonian g ω))‖ ≤ C) :
    2 * (avgMass d g F - ∫ ω : Disorder d, (charZ g F t k ω).re ∂disorder d) ≤
      2 * phaseSeminorm g F k t ^ 2 + 2 * C ^ 2 := by
  have hψ : phaseSeminorm g F k t ^ 2 = ∫ ω : Disorder d, ‖comm (phaseOp k)
      (evol (hamiltonian g ω) t) (filterOp F (hamiltonian g ω) (delta 0))‖ ^ 2 ∂disorder d :=
    Real.sq_sqrt (integral_nonneg fun _ => by positivity)
  have hid : ∀ ω : Disorder d, ‖phaseOp k (wave g F t ω) - wave g F t ω‖ ^ 2 =
      2 * (‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 - (charZ g F t k ω).re) := fun ω => by
    rw [convergence_norm_phase_sub k _ _ (convergence_charZ_re g F t k ω), convergence_norm_wave]
  have hWi : Integrable (fun ω : Disorder d => ‖phaseOp k (wave g F t ω) - wave g F t ω‖ ^ 2)
      (disorder d) := by
    have h1 := convergence_wave_continuous (d := d) g hF t
    exact convergence_integrable ((((phaseOp k).continuous.comp h1).sub h1).norm.pow 2)
  have hci : Integrable (fun ω : Disorder d => ‖comm (phaseOp k) (evol (hamiltonian g ω) t)
      (filterOp F (hamiltonian g ω) (delta 0))‖ ^ 2) (disorder d) :=
    convergence_integrable ((convergence_continuous_comm g hF t k).norm.pow 2)
  have hm := convergence_mass_integrable (d := d) g hF
  have hZi : Integrable (fun ω : Disorder d => (charZ g F t k ω).re) (disorder d) := by
    refine (hm.sub (hWi.const_mul 2⁻¹)).congr (.of_forall fun ω => ?_)
    change ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 - 2⁻¹ * _ = _
    rw [hid]
    ring
  calc 2 * (avgMass d g F - ∫ ω : Disorder d, (charZ g F t k ω).re ∂disorder d)
      = ∫ ω : Disorder d, ‖phaseOp k (wave g F t ω) - wave g F t ω‖ ^ 2 ∂disorder d := by
        simp only [hid]
        rw [integral_const_mul, integral_sub hm hZi, avgMass]
    _ ≤ ∫ ω : Disorder d, (2 * ‖comm (phaseOp k) (evol (hamiltonian g ω) t)
          (filterOp F (hamiltonian g ω) (delta 0))‖ ^ 2 + 2 * C ^ 2) ∂disorder d := by
        refine integral_mono hWi ((hci.const_mul 2).add (integrable_const _)) fun ω => ?_
        change ‖phaseOp k (wave g F t ω) - wave g F t ω‖ ^ 2 ≤ _
        rw [convergence_phase_sub_wave]
        have h1 : ‖evol (hamiltonian g ω) t
            (comm (phaseOp k) (filterOp F (hamiltonian g ω)) (delta 0))‖ ≤ C := by
          rw [norm_evol_apply (hamiltonian_isSelfAdjoint g ω)]
          simpa only [norm_delta, mul_one] using
            ContinuousLinearMap.le_of_opNorm_le _ (hcomm ω) (delta 0)
        have h2 := (norm_add_le (comm (phaseOp k) (evol (hamiltonian g ω) t)
          (filterOp F (hamiltonian g ω) (delta 0))) (evol (hamiltonian g ω) t
            (comm (phaseOp k) (filterOp F (hamiltonian g ω)) (delta 0)))).trans
              (add_le_add_right h1 _)
        refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
        nlinarith [sq_nonneg (‖comm (phaseOp k) (evol (hamiltonian g ω) t)
          (filterOp F (hamiltonian g ω) (delta 0))‖ - C)]
    _ = 2 * phaseSeminorm g F k t ^ 2 + 2 * C ^ 2 := by
        rw [integral_add (hci.const_mul 2) (integrable_const _), integral_const_mul, hψ]
        simp

/-- The Laplace average of the decrease of the characteristic function, in terms of the Abel
average of the position law. -/
theorem convergence_laplace_eq (g : ℝ) {F : ℝ → ℂ} (hF : Continuous F) (hm : 0 < avgMass d g F)
    (η : ℝ) (hη : 0 < η) (k : Vec d) :
    2 * η * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(2 * η * u)) *
        ∫ ω : Disorder d, ((charZ g F u 0 ω).re - (charZ g F u k ω).re) ∂disorder d =
      avgMass d g F * (1 - ∑' x : Site d, Real.cos (dotSite k x) * abelLaw g F η x) ∧
    0 ≤ avgMass d g F * (1 - ∑' x : Site d, Real.cos (dotSite k x) * abelLaw g F η x) := by
  let Φ : ℝ → ℝ := fun u => ∑' x : Site d, Real.cos (dotSite k x) * avgLaw g F u x
  have hone : ∀ u, HasSum (fun x : Site d => avgLaw g F u x) 1 := fun u => by
    have h := convergence_avgLaw_hasSum (d := d) g hF u
    rwa [inv_mul_cancel₀ hm.ne'] at h
  have hΦs : ∀ u, HasSum (fun x : Site d => Real.cos (dotSite k x) * avgLaw g F u x) (Φ u) :=
    fun u => (convergence_avgLaw_char g hF u k).summable.hasSum
  have hΦ1 : ∀ u, Φ u ≤ 1 := fun u => hasSum_le (fun x =>
    mul_le_of_le_one_left (convergence_avgLaw_nonneg g u x) (Real.cos_le_one _)) (hΦs u) (hone u)
  have hΦ2 : ∀ u, -1 ≤ Φ u := fun u => hasSum_le (fun x => by
    have h1 := convergence_avgLaw_nonneg (F := F) g u x
    have h2 := Real.neg_one_le_cos (dotSite k x)
    nlinarith) (hone u).neg (hΦs u)
  have hZi : ∀ u, Integrable (fun ω : Disorder d => (charZ g F u k ω).re) (disorder d) := by
    intro u
    have h1 := convergence_wave_continuous (d := d) g hF u
    have hWi : Integrable (fun ω : Disorder d => ‖phaseOp k (wave g F u ω) - wave g F u ω‖ ^ 2)
        (disorder d) :=
      convergence_integrable ((((phaseOp k).continuous.comp h1).sub h1).norm.pow 2)
    refine ((convergence_mass_integrable (d := d) g hF).sub (hWi.const_mul 2⁻¹)).congr
      (.of_forall fun ω => ?_)
    change ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 - 2⁻¹ * _ = _
    rw [convergence_norm_phase_sub k _ _ (convergence_charZ_re g F u k ω), convergence_norm_wave]
    ring
  have hJ : ∀ u, ∫ ω : Disorder d, ((charZ g F u 0 ω).re - (charZ g F u k ω).re) ∂disorder d =
      avgMass d g F * (1 - Φ u) := by
    intro u
    have h1 : Φ u = (avgMass d g F)⁻¹ * ∫ ω : Disorder d, (charZ g F u k ω).re ∂disorder d :=
      (convergence_avgLaw_char g hF u k).tsum_eq
    simp only [convergence_charZ_zero]
    rw [integral_sub (convergence_mass_integrable g hF) (hZi u), h1]
    change avgMass d g F - _ = _
    field_simp
  have he : IntegrableOn (fun t : ℝ => Real.exp (-(2 * η * t))) (Set.Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -(2 * η)) (by linarith) 0
  have hΦm : Measurable Φ := Measurable.tsum fun x =>
    ((convergence_avgLaw_continuous g hF x).const_mul _).measurable
  have hei : IntegrableOn (fun t : ℝ => Real.exp (-(2 * η * t)) * Φ t) (Set.Ioi 0) := by
    refine Integrable.mono' he ((by fun_prop : Measurable fun t : ℝ =>
      Real.exp (-(2 * η * t))).mul hΦm).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.2 ⟨hΦ2 t, hΦ1 t⟩)
  have hA := (convergence_abel_char g hF η hη (fun x => Real.cos (dotSite k x))
    fun x => Real.abs_cos_le_one _).tsum_eq
  have hmain : 2 * η * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(2 * η * u)) *
        ∫ ω : Disorder d, ((charZ g F u 0 ω).re - (charZ g F u k ω).re) ∂disorder d =
      avgMass d g F * (1 - ∑' x : Site d, Real.cos (dotSite k x) * abelLaw g F η x) := by
    have h1 : ∀ u : ℝ, Real.exp (-(2 * η * u)) * (avgMass d g F * (1 - Φ u)) =
        avgMass d g F * (Real.exp (-(2 * η * u)) - Real.exp (-(2 * η * u)) * Φ u) := fun u => by
      ring
    simp only [hJ, h1]
    rw [hA, integral_const_mul, integral_sub he hei]
    linear_combination avgMass d g F * convergence_integral_exp η hη
  refine ⟨hmain, ?_⟩
  rw [← hmain]
  refine mul_nonneg (by positivity) (integral_nonneg fun u => ?_)
  change 0 ≤ Real.exp (-(2 * η * u)) * _
  rw [hJ]
  exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hm.le (sub_nonneg.2 (hΦ1 u)))

/-- The bound of the characteristic function of the averaged position law at the deterministic
time `T` by the Abel average at the rate `1/T`, from the commutator bound for the filter (`hcomm`)
and the Laplace bound for the phase seminorm at `h = s = T` (`hlap`). -/
theorem eq_6_1_of_bounds (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (hmass : 0 < avgMass d g F) (T : ℝ) (hT : 0 < T) (k : Vec d)
    (hcomm : ∀ ω : Disorder d, ‖comm (phaseOp k) (filterOp F (hamiltonian g ω))‖ ≤
      2 * √d * fourierWeight F * ‖k‖)
    (hlap : phaseSeminorm g F k T ≤
      4 * Real.exp 1 * √(2 * (1 / (2 * T)) * ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(2 * (1 / (2 * T)) * u)) *
            ∫ ω, ((charZ g F u 0 ω).re - (charZ g F u k ω).re) ∂disorder d) +
        4 * (2 * √d * fourierWeight F) * ‖k‖) :
    1 - ∑' x : Site d, Real.cos (dotSite k x) * avgLaw g F T x ≤
      32 * Real.exp 1 ^ 2 *
          (1 - ∑' x : Site d, Real.cos (dotSite k x) * abelLaw g F (1 / (2 * T)) x) +
        (32 * (2 * √d * fourierWeight F) ^ 2 + (2 * √d * fourierWeight F) ^ 2) /
          avgMass d g F * ‖k‖ ^ 2 := by
  have hFc : Continuous F := hF.smooth.continuous
  obtain ⟨hL, hL0⟩ := convergence_laplace_eq g hFc hmass (1 / (2 * T)) (by positivity) k
  rw [hL] at hlap
  set m := avgMass d g F
  set C := 2 * √d * fourierWeight F
  set N := 1 - ∑' x : Site d, Real.cos (dotSite k x) * abelLaw g F (1 / (2 * T)) x
  have h1 := convergence_mass_char_le g hFc T k _ hcomm
  have h2 : ∑' x : Site d, Real.cos (dotSite k x) * avgLaw g F T x =
      m⁻¹ * ∫ ω : Disorder d, (charZ g F T k ω).re ∂disorder d :=
    (convergence_avgLaw_char g hFc T k).tsum_eq
  have hψ0 : 0 ≤ phaseSeminorm g F k T := Real.sqrt_nonneg _
  have h3 : phaseSeminorm g F k T ^ 2 ≤
      2 * (16 * Real.exp 1 ^ 2 * (m * N)) + 2 * (16 * C ^ 2 * ‖k‖ ^ 2) := by
    refine (pow_le_pow_left₀ hψ0 hlap 2).trans ?_
    have h4 := Real.sq_sqrt hL0
    nlinarith [sq_nonneg (4 * Real.exp 1 * √(m * N) - 4 * C * ‖k‖), h4,
      congrArg (fun y => Real.exp 1 ^ 2 * y) h4]
  rw [h2]
  have h5 : m * (1 - m⁻¹ * ∫ ω : Disorder d, (charZ g F T k ω).re ∂disorder d) ≤
      m * (32 * Real.exp 1 ^ 2 * N + (32 * C ^ 2 + C ^ 2) / m * ‖k‖ ^ 2) := by
    have h6 : m * (1 - m⁻¹ * ∫ ω : Disorder d, (charZ g F T k ω).re ∂disorder d) =
        m - ∫ ω : Disorder d, (charZ g F T k ω).re ∂disorder d := by field_simp
    have h7 : m * (32 * Real.exp 1 ^ 2 * N + (32 * C ^ 2 + C ^ 2) / m * ‖k‖ ^ 2) =
        32 * Real.exp 1 ^ 2 * (m * N) + (32 * C ^ 2 + C ^ 2) * ‖k‖ ^ 2 := by field_simp
    rw [h6, h7]
    nlinarith [h1, h3]
  exact le_of_mul_le_mul_left h5 hmass

end AndersonDiffusion
