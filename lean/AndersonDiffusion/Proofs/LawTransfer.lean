-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Convergence
public import AndersonDiffusion.Proofs.Equicontinuity
public import AndersonDiffusion.Proofs.FilterBounds
public import AndersonDiffusion.Proofs.GaussianLaw
public import AndersonDiffusion.Proofs.PacketLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# From the characteristic functions to the laws, Step 4 of the proof of Theorem 1.1

The masses of the wavepackets converge uniformly by Lemma 4.1(1). So the limit of the functions
`Z_{T,k}` in mean gives the limit of the characteristic functions of the position laws, and the
continuity theorem gives the convergence of the laws in the sense of (1.6) and in probability.
-/

@[expose] public section

namespace AndersonDiffusion.LawTransfer

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

private theorem free_mass_eq {e₂ : ℝ} {F : ℝ → ℂ}
    (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F) :
    (∫ q, ‖F (dispersion q)‖ ^ 2 ∂momentum d) = ∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E := by
  obtain ⟨_, _, _, _, _, _, _, _, hcoarea⟩ := hshell
  have hs : tsupport (fun E => ‖F E‖ ^ 2) ⊆ tsupport F := by
    apply closure_mono
    intro E hE
    exact fun hz => hE (by simp [hz])
  exact hcoarea (fun E => ‖F E‖ ^ 2) (hF.smooth.continuous.norm.pow 2)
    (hF.compact.of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans hF.support)

/-- With the regularity of the energy shells, and for `g n > 0` with `g n → 0`, the masses `‖F(H) e₀‖²` of a
filter `F` converge to `∫ |F|² ρ₀ dE`, uniformly in the disorder. -/
theorem tendstoUniformly_mass {e₂ : ℝ} {F : ℝ → ℂ} {g : ℕ → ℝ}
    (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (hgpos : ∀ n, 0 < g n) (hg : Tendsto g atTop (𝓝 0)) :
    TendstoUniformly (fun n (ω : Disorder d) => ‖filterOp F (hamiltonian (g n) ω) (delta 0)‖ ^ 2)
      (fun _ => ∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E) atTop := by
  rw [← free_mass_eq hshell hF]
  have hlim := (hg.const_mul (2 * supNorm F * fourierWeight F)).add
    ((hg.pow 2).const_mul (fourierWeight F ^ 2))
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hlim
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  intro ω
  rw [dist_comm, Real.dist_eq]
  exact (lemma_4_1_1_mass_proof F hF.toIsTestFunction (g n) (hgpos n) ω).trans_lt hn

private theorem integrable_charZ (g t : ℝ) {F : ℝ → ℂ} (hF : IsTestFunction F) (k : Vec d) :
    Integrable (charZ g F t k) (disorder d) := by
  obtain ⟨C, hC⟩ := Fields.wave_bounded d g hF
  refine Integrable.of_bound (Fields.char_meas g t hF k).aestronglyMeasurable (C ^ 2)
    (.of_forall fun ω => ?_)
  exact (Fields.char_norm g t F k ω).trans (pow_le_pow_left₀ (norm_nonneg _) (hC t ω) 2)

/-- If the characteristic functions of random probability laws converge in mean, then the integrals
of every bounded continuous function converge in mean and in probability. -/
private theorem tendsto_tests (μ : ℕ → Disorder d → Measure (Vec d)) (ν : Measure (Vec d))
    [IsProbabilityMeasure ν] (hprob : ∀ᶠ n in atTop, ∀ ω, IsProbabilityMeasure (μ n ω))
    (hmeas : ∀ n, Measurable (μ n))
    (hchar : ∀ ξ, Tendsto (fun n => ∫ ω, ‖charFun (μ n ω) ξ - charFun ν ξ‖ ∂disorder d)
      atTop (𝓝 0))
    (f : Vec d → ℝ) (hf : Continuous f) (hb : ∃ C, ∀ y, |f y| ≤ C) :
    Tendsto (fun n => ∫ ω, |∫ y, f y ∂μ n ω - ∫ y, f y ∂ν| ∂disorder d) atTop (𝓝 0) ∧
      TendstoInMeasure (disorder d) (fun n ω => ∫ y, f y ∂μ n ω) atTop
        fun _ => ∫ y, f y ∂ν := by
  have hL : Tendsto (fun n => ∫ ω, |∫ y, f y ∂μ n ω - ∫ y, f y ∂ν| ∂disorder d)
      atTop (𝓝 0) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hprob
    apply (tendsto_add_atTop_iff_nat N).mp
    exact l1_levy (disorder d) (fun n => μ (n + N)) ν
      (fun n => hN _ (Nat.le_add_left N n)) (fun n => hmeas (n + N))
      (fun ξ => (tendsto_add_atTop_iff_nat N).mpr (hchar ξ)) f hf hb
  refine ⟨hL, tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_⟩
  have hdiv := hL.div_const ε
  rw [zero_div] at hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (.of_forall fun _ => measureReal_nonneg) ?_
  obtain ⟨C, hC⟩ := hb
  filter_upwards [hprob] with n hn
  have hi : Integrable (fun ω => ∫ y, f y ∂μ n ω) (disorder d) := by
    have hm := hf.stronglyMeasurable.integral_kernel
      (κ := (⟨μ n, hmeas n⟩ : ProbabilityTheory.Kernel (Disorder d) (Vec d)))
    refine Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun ω => ?_)
    have := hn ω
    simpa using norm_integral_le_of_norm_le_const (μ := μ n ω) (f := f) (C := C)
      (.of_forall fun y => hC y)
  exact (le_div_iff₀' hε).mpr (mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (hi.sub (integrable_const (∫ y, f y ∂ν))).abs ε)

set_option linter.unusedVariables false in
/-- The conclusion of Theorem 1.1, if for every frequency `ξ` the function `Z_{T, gξ/√T}` converges
in mean to `∫ |F|² ρ₀ exp(-D₀|ξ|²) dE`. -/
theorem thm_1_1_of_charZ (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hshell : ShellRegularity d e₂) (F : ℝ → ℂ)
    (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) (g T : ℕ → ℝ) (hgpos : ∀ n, 0 < g n)
    (hg : Tendsto g atTop (𝓝 0)) (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop)
    (hstep : ∀ ξ : Vec d, Tendsto (fun n =>
      ∫ ω, ‖charZ (g n) F (T n) ((g n / √(T n)) • ξ) ω -
        ((∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E * Real.exp (-(drude d E * ‖ξ‖ ^ 2 * 1)) : ℝ) :
          ℂ)‖ ∂disorder d) atTop (𝓝 0)) :
    IsProbabilityMeasure (limitLaw d e₂ F) ∧
      (∀ᶠ n in atTop, ∀ ω : Disorder d, IsProbabilityMeasure (quenchedLaw (g n) F (T n) ω)) ∧
      ∀ f : Vec d → ℝ, Continuous f → (∃ C, ∀ y, |f y| ≤ C) →
        Tendsto (fun n => ∫ ω, |∫ y, f y ∂quenchedLaw (g n) F (T n) ω -
            ∫ y, f y ∂limitLaw d e₂ F| ∂disorder d) atTop (𝓝 0) ∧
          TendstoInMeasure (disorder d) (fun n ω => ∫ y, f y ∂quenchedLaw (g n) F (T n) ω) atTop
            fun _ => ∫ y, f y ∂limitLaw d e₂ F := by
  have hν := GaussianLaw.isProbabilityMeasure_limitLaw hshell hF hF0
  have hm := GaussianLaw.mass_pos hshell hF hF0
  have hu := tendstoUniformly_mass hshell hF hgpos hg
  have hp : ∀ᶠ n in atTop, ∀ ω : Disorder d, IsProbabilityMeasure (quenchedLaw (g n) F (T n) ω) := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hu _ hm] with n hn
    intro ω
    apply PacketLaw.isProbabilityMeasure_quenchedLaw
    have hω := hn ω
    rw [Real.dist_eq] at hω
    exact (sub_lt_self_iff _).mp ((le_abs_self _).trans_lt hω)
  refine ⟨hν, hp, tendsto_tests (fun n => quenchedLaw (g n) F (T n)) (limitLaw d e₂ F) hp
    (fun n => PacketLaw.measurable_quenchedLaw (g n) (T n) hF.toIsTestFunction) ?_⟩
  intro ξ
  simp_rw [PacketLaw.charFun_quenchedLaw, GaussianLaw.charFun_limitLaw hshell hF hF0]
  exact PacketLaw.tendsto_integral_norm_div hm
    (fun n => PacketLaw.measurable_mass (g n) hF.toIsTestFunction) hu
    (fun n => integrable_charZ (g n) (T n) hF.toIsTestFunction ((g n / √(T n)) • ξ)) (hstep ξ)

end AndersonDiffusion.LawTransfer
