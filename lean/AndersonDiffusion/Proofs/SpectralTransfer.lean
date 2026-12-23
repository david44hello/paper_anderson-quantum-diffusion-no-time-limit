-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Steps
public import AndersonDiffusion.Proofs.Random
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The energy integral of the resolvent rows, in Step 1 of the proof of Theorem 1.1

If the phase sums of the rows at `E + iη` converge in mean, uniformly for `E` in the support of the
filter, then their energy integral with the weight `|F(E)|²` converges in mean. The proof is
Fubini's theorem.
-/

@[expose] public section

namespace AndersonDiffusion.SpectralTransfer

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexOrder

variable {d : ℕ}

private theorem im_ne (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ((E : ℂ) + η * Complex.I).im ≠ 0 := by
  simpa using hη.ne'

private theorem continuous_resolvent {A : Op d} (hA : IsSelfAdjoint A) {η : ℝ} (hη : 0 < η) :
    Continuous (fun E : ℝ => resolventOp A (E + η * Complex.I)) := by
  have hc : Continuous (fun E : ℝ => A - ((E : ℂ) + η * Complex.I) • (1 : Op d)) := by
    fun_prop
  refine continuous_iff_continuousAt.mpr fun E => ?_
  let u : (Op d)ˣ := ⟨_, _, mul_resolventOp_cancel hA (im_ne E hη),
    resolventOp_mul_cancel hA (im_ne E hη)⟩
  exact (NormedRing.inverse_continuousAt u).tendsto.comp (hc.tendsto E)

private theorem measurable_green (g : ℝ) {η : ℝ} (hη : 0 < η) (x : Site d) :
    Measurable (fun p : ℝ × Disorder d =>
      green (hamiltonian g p.2) (p.1 + η * Complex.I) 0 x) := by
  refine measurable_uncurry_of_continuous_of_measurable
    (u := fun (E : ℝ) (ω : Disorder d) =>
      green (hamiltonian g ω) (E + η * Complex.I) 0 x) ?_ ?_
  · intro ω
    simp_rw [green, ← inner_delta_left]
    exact continuous_const.inner
      ((continuous_resolvent (hamiltonian_isSelfAdjoint g ω) hη).clm_apply continuous_const)
  · exact fun E => (random_resolventOp d g (im_ne E hη)).1.1 0 x

private noncomputable def row (g η : ℝ) (k : Vec d) (p : ℝ × Disorder d) : ℂ :=
  ∑' x : Site d, Complex.exp (Complex.I * (dotSite k x : ℂ)) *
    ((‖green (hamiltonian g p.2) (p.1 + η * Complex.I) 0 x‖ ^ 2 : ℝ) : ℂ)

private theorem measurable_row (g : ℝ) {η : ℝ} (hη : 0 < η) (k : Vec d) :
    Measurable (row g η k) := by
  unfold row
  exact Measurable.tsum fun x => measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp ((measurable_green g hη x).norm.pow_const 2))

private theorem norm_row_le (g : ℝ) {η : ℝ} (hη : 0 < η) (k : Vec d) (p : ℝ × Disorder d) :
    ‖row g η k p‖ ≤ η⁻¹ ^ 2 := by
  let z : ℂ := p.1 + η * Complex.I
  let R := resolventOp (hamiltonian g p.2) z
  have hz : z.im ≠ 0 := im_ne p.1 hη
  have hb : ‖R‖ ≤ η⁻¹ := by
    simpa [z, abs_of_pos hη] using norm_resolventOp_le (hamiltonian_isSelfAdjoint g p.2) hz
  calc
    ‖row g η k p‖ ≤ ‖R (delta 0)‖ ^ 2 := by
      rw [norm_sq_eq_tsum]
      unfold row
      refine tsum_of_norm_bounded (summable_sq (R (delta 0))).hasSum fun x => ?_
      rw [green_symm g p.2 z hz 0 x, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _), mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
        one_mul]
      exact le_rfl
    _ ≤ η⁻¹ ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (R.le_opNorm _).trans (by rw [norm_delta, mul_one]; exact hb)

private theorem weighted_row_integrable {μ : Measure ℝ} [SFinite μ] {W : ℝ → ℝ}
    (hW : Integrable W μ) (g : ℝ) {η : ℝ} (hη : 0 < η) (k : Vec d) :
    Integrable (fun p : ℝ × Disorder d => (W p.1 : ℂ) * row g η k p)
      (μ.prod (disorder d)) := by
  exact ((hW.ofReal (𝕜 := ℂ)).comp_fst (disorder d)).mul_bdd
    (measurable_row g hη k).aestronglyMeasurable (.of_forall (norm_row_le g hη k))

/-- If the mean error of `c R(E, ·)` is at most `ε` at every energy with `W E ≠ 0`, then the mean
error of the energy integral with the weight `W` is at most `ε ∫ W`. -/
private theorem weighted_error_le {μ : Measure ℝ} [SFinite μ] {W L : ℝ → ℝ}
    {R : ℝ × Disorder d → ℂ} {c : ℂ} {ε : ℝ}
    (hW : Integrable W μ) (hpos : ∀ E, 0 ≤ W E)
    (hL : Integrable (fun E => W E * L E) μ)
    (hR : Integrable (fun p => (W p.1 : ℂ) * R p) (μ.prod (disorder d)))
    (h : ∀ E, W E ≠ 0 → ∫ ω, ‖c * R (E, ω) - (L E : ℂ)‖ ∂disorder d ≤ ε) :
    ∫ ω, ‖c * (∫ E, (W E : ℂ) * R (E, ω) ∂μ) -
        ((∫ E, W E * L E ∂μ : ℝ) : ℂ)‖ ∂disorder d ≤ (∫ E, W E ∂μ) * ε := by
  let D (p : ℝ × Disorder d) : ℂ :=
    c * ((W p.1 : ℂ) * R p) - ((W p.1 * L p.1 : ℝ) : ℂ)
  have hLc : Integrable (fun E => ((W E * L E : ℝ) : ℂ)) μ := hL.ofReal (𝕜 := ℂ)
  have hD : Integrable D (μ.prod (disorder d)) :=
    (hR.const_mul c).sub (hLc.comp_fst (disorder d))
  have hfac (E : ℝ) (ω : Disorder d) :
      ‖D (E, ω)‖ = W E * ‖c * R (E, ω) - (L E : ℂ)‖ := by
    dsimp only [D]
    rw [Complex.ofReal_mul, mul_left_comm c, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hpos E)]
  calc
    _ ≤ ∫ ω, ∫ E, ‖D (E, ω)‖ ∂μ ∂disorder d := by
      have hi := ((hR.integral_prod_right.const_mul c).sub
        (integrable_const (μ := disorder d) ((∫ E, W E * L E ∂μ : ℝ) : ℂ))).norm
      refine integral_mono_ae hi hD.integral_norm_prod_right ?_
      filter_upwards [hR.prod_left_ae] with ω hω
      rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_sub (hω.const_mul c) hLc]
      exact norm_integral_le_integral_norm _
    _ = ∫ E, ∫ ω, ‖D (E, ω)‖ ∂disorder d ∂μ :=
      (integral_prod_symm _ hD.norm).symm.trans (integral_prod _ hD.norm)
    _ ≤ ∫ E, W E * ε ∂μ := by
      refine integral_mono hD.integral_norm_prod_left (hW.mul_const ε) fun E => ?_
      simp_rw [hfac, integral_const_mul]
      by_cases hE : W E = 0
      · simp [hE]
      exact mul_le_mul_of_nonneg_left (h E hE) (hpos E)
    _ = _ := integral_mul_const ε W

private theorem compact_band_closure (d : ℕ) (e₂ : ℝ) : IsCompact (closure (band d e₂)) := by
  unfold band
  split <;> exact (Metric.isBounded_Ioo _ _).isCompact_closure

private theorem weight_integrable {e₂ : ℝ} {F : ℝ → ℂ} (hF : IsFilter d e₂ F) :
    Integrable (fun E => ‖F E‖ ^ 2) (volume.restrict (band d e₂)) :=
  (ContinuousOn.integrableOn_compact (compact_band_closure d e₂)
    (hF.smooth.continuous.norm.pow 2).continuousOn).mono_set subset_closure

private theorem target_integrable {e₂ : ℝ} (hshell : ShellRegularity d e₂)
    {F : ℝ → ℂ} (hF : IsFilter d e₂ F) (ξ : Vec d) {α : ℝ} (hα : 0 < α) :
    Integrable (fun E => ‖F E‖ ^ 2 * (rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α)))
      (volume.restrict (band d e₂)) := by
  obtain ⟨U, _, hsub, _, hr, hρ, hD, hDpos, _⟩ := hshell
  have hc : ContinuousOn (rho0 d) U := by
    refine ((Complex.continuous_im.comp_continuousOn hr).div_const Real.pi).congr ?_
    intro E hE
    simp only [Function.comp_apply, (hρ E hE).1, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have hden : ContinuousOn (fun E => 1 + drude d E * ‖ξ‖ ^ 2 / α) U :=
    continuousOn_const.add ((hD.mul continuousOn_const).div_const _)
  have hn (E : ℝ) (hE : E ∈ U) : 1 + drude d E * ‖ξ‖ ^ 2 / α ≠ 0 := by
    have := hDpos E hE
    positivity
  exact (ContinuousOn.integrableOn_compact (compact_band_closure d e₂)
    ((hF.smooth.continuous.norm.pow 2).continuousOn.mul
      ((hc.div hden hn).mono hsub))).mono_set subset_closure

private theorem eventually_eta_pos {g T : ℕ → ℝ}
    (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n in atTop, 0 < α / (2 * T n) := by
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
  have ht : 0 < T n := pos_of_mul_pos_left hn (sq_nonneg _)
  positivity

set_option linter.unusedVariables false in
/-- For all large `n` the error of the energy integral is an integrable function of the disorder. -/
theorem eventually_integrable_spectral_error (hd : 3 ≤ d) (e₂ : ℝ)
    (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (hshell : ShellRegularity d e₂)
    (F : ℝ → ℂ) (hF : IsFilter d e₂ F) (g T : ℕ → ℝ) (hgpos : ∀ n, 0 < g n)
    (hg : Tendsto g atTop (𝓝 0)) (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop)
    (ξ : Vec d) (α : ℝ) (hα : 0 < α) :
    let η (n : ℕ) := α / (2 * T n)
    let k (n : ℕ) := (g n / √(T n)) • ξ
    ∀ᶠ n in atTop, Integrable (fun ω => ‖(η n / Real.pi : ℂ) *
        (∫ E in band d e₂, ((‖F E‖ ^ 2 : ℝ) : ℂ) * ∑' x : Site d,
          Complex.exp (Complex.I * (dotSite (k n) x : ℂ)) *
          ((‖green (hamiltonian (g n) ω) (E + η n * Complex.I) 0 x‖ ^ 2 : ℝ) : ℂ)) -
        ((∫ E in band d e₂, ‖F E‖ ^ 2 *
          (rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α)) : ℝ) : ℂ)‖) (disorder d) := by
  -- The height `η n` is positive for all large `n`.
  intro η k
  filter_upwards [eventually_eta_pos hT hα] with n hn
  have hi := weighted_row_integrable (weight_integrable hF) (g n) hn (k n)
  exact ((hi.integral_prod_right.const_mul (η n / Real.pi : ℂ)).sub
    (integrable_const (μ := disorder d) ((∫ E in band d e₂, ‖F E‖ ^ 2 *
      (rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α)) : ℝ) : ℂ))).norm

set_option linter.unusedVariables false in
/-- The mean error of the energy integral of the rows tends to zero, if the mean error of the rows
tends to zero uniformly on the support of the filter (hypothesis `hest`). -/
theorem tendsto_spectral_error (hd : 3 ≤ d) (e₂ : ℝ)
    (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (hshell : ShellRegularity d e₂)
    (F : ℝ → ℂ) (hF : IsFilter d e₂ F) (g T : ℕ → ℝ) (hgpos : ∀ n, 0 < g n)
    (hg : Tendsto g atTop (𝓝 0)) (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop)
    (ξ : Vec d) (α : ℝ) (hα : 0 < α)
    (hest :
      let η (n : ℕ) := α / (2 * T n)
      let k (n : ℕ) := (g n / √(T n)) • ξ
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ E ∈ tsupport F,
        ∫ ω, ‖(η n / Real.pi : ℂ) * (∑' x : Site d,
          Complex.exp (Complex.I * (dotSite (k n) x : ℂ)) *
          ((‖green (hamiltonian (g n) ω) (E + η n * Complex.I) 0 x‖ ^ 2 : ℝ) : ℂ)) -
          ((rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α) : ℝ) : ℂ)‖ ∂disorder d ≤ ε) :
    let η (n : ℕ) := α / (2 * T n)
    let k (n : ℕ) := (g n / √(T n)) • ξ
    Tendsto (fun n => ∫ ω, ‖(η n / Real.pi : ℂ) *
        (∫ E in band d e₂, ((‖F E‖ ^ 2 : ℝ) : ℂ) * ∑' x : Site d,
          Complex.exp (Complex.I * (dotSite (k n) x : ℂ)) *
          ((‖green (hamiltonian (g n) ω) (E + η n * Complex.I) 0 x‖ ^ 2 : ℝ) : ℂ)) -
        ((∫ E in band d e₂, ‖F E‖ ^ 2 *
          (rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α)) : ℝ) : ℂ)‖ ∂disorder d)
      atTop (𝓝 0) := by
  intro η k
  let M := ∫ E in band d e₂, ‖F E‖ ^ 2
  have hM : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (M + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hlt : M * δ < ε := by
    calc
      _ < (M + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε := mul_div_cancel₀ _ (by positivity : M + 1 ≠ 0)
  filter_upwards [eventually_eta_pos hT hα, hest δ hδ] with n hn hrow
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine lt_of_le_of_lt ?_ hlt
  refine weighted_error_le (R := row (g n) (η n) (k n)) (c := (η n / Real.pi : ℂ))
    (L := fun E => rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α))
    (weight_integrable hF) (fun _ => sq_nonneg _) (target_integrable hshell hF ξ hα)
    (weighted_row_integrable (weight_integrable hF) (g n) hn (k n)) ?_
  intro E hE
  apply hrow E
  apply subset_tsupport F
  intro hzero
  exact hE (by simp [hzero])

end AndersonDiffusion.SpectralTransfer
