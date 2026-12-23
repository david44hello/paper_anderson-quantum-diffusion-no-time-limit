-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.FixedTime
public import AndersonDiffusion.Proofs.LawTransfer

/-!
# Theorem 1.1, with the regularity of the energy shells and the limit (3.11) as hypotheses

The four steps of the proof in Section 4.3 are put together: the Laplace limit (4.4), the
equicontinuity in time, the limit at a fixed time and the convergence of the laws. `theorem_1_1` in
`Paper.Main` has neither of the two hypotheses.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace FixedTime
open Fields PhysicalLimit HeatProfile Set

variable {g T : ℕ → ℝ} {e₂ : ℝ} {F : ℝ → ℂ}

theorem error_meas (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (g T : ℕ → ℝ) (ξ : Vec d) (n : ℕ) :
    Measurable (Function.uncurry (error g T e₂ F ξ n)) := by
  apply measurable_uncurry_of_continuous_of_measurable
  · intro ω
    exact ((char_cont (g n) F (frequency g T ξ n) ω).comp
      (continuous_id.mul continuous_const)).sub
        (Complex.continuous_ofReal.comp (continuous_profile hshell hF ξ))
  · intro τ
    exact (char_meas (g n) _ hF.toIsTestFunction _).sub measurable_const

theorem error_bound (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (g T : ℕ → ℝ) (ξ : Vec d) :
    ∃ C, ∀ n τ, 0 ≤ τ → ∀ ω, ‖error g T e₂ F ξ n τ ω‖ ≤ C := by
  obtain ⟨M,_,hM⟩ := uniform_wave_bound d hF.toIsTestFunction
  refine ⟨M ^ 2 + profile d e₂ F ξ 0, fun n τ hτ ω => ?_⟩
  unfold error
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (char_norm _ _ _ _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hM _ _ _) _)
  · rw [Complex.norm_real, Real.norm_of_nonneg (profile_nonneg hshell _ _ _)]
    exact profile_le_profile_zero hshell hF ξ hτ

theorem error_cont (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (hg : Tendsto g atTop (𝓝 0)) (ht : Tendsto T atTop atTop)
    (hlap : laplaceConvergence d g T e₂ F) (ξ : Vec d) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ τ ∈ Icc 1 (1 + δ),
      (∫ ω, ‖error g T e₂ F ξ n τ ω - error g T e₂ F ξ n 1 ω‖ ∂disorder d) ≤ ε := by
  intro ε he
  obtain ⟨a,ha,hu⟩ := char_uniform hshell hF hg ht hlap ξ (half_pos he)
  obtain ⟨b,hb,hp⟩ := Metric.continuousAt_iff.mp
    ((continuous_profile hshell hF ξ).continuousAt (x := 1)) (ε/2) (half_pos he)
  refine ⟨min a (b/2), by positivity, ?_⟩
  filter_upwards [hu] with n hn
  intro τ hτ
  have hτ' : τ ∈ Icc 1 (1 + a) := ⟨hτ.1,hτ.2.trans
    (add_le_add le_rfl (min_le_left _ _))⟩
  have hdist : dist τ 1 < b := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
    linarith [hτ.2, min_le_right a (b/2)]
  have hp' := hp hdist
  rw [Real.dist_eq] at hp'
  let f := fun t => charZ (g n) F (t * T n) (frequency g T ξ n)
  have hi (t : ℝ) : Integrable (f t) (disorder d) := by
    obtain ⟨M,_,hM⟩ := uniform_wave_bound d hF.toIsTestFunction
    refine Integrable.of_bound
      (char_meas _ _ hF.toIsTestFunction _).aestronglyMeasurable (M^2) ?_
    exact .of_forall fun ω => (char_norm _ _ _ _ _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hM _ _ _) _)
  have his : Integrable (fun ω => ‖f τ ω - f 1 ω‖) (disorder d) :=
    ((hi τ).sub (hi 1)).norm
  calc
    _ ≤ ∫ ω, ‖f τ ω - f 1 ω‖ + ε / 2 ∂disorder d := by
      refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        (his.add (integrable_const _)) (.of_forall fun ω => ?_)
      change ‖f τ ω - (profile d e₂ F ξ τ : ℂ) - (f 1 ω - (profile d e₂ F ξ 1 : ℂ))‖ ≤
        ‖f τ ω - f 1 ω‖ + ε/2
      rw [sub_sub_sub_comm]
      apply (norm_sub_le _ _).trans
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add le_rfl hp'.le
    _ ≤ ε := by
      rw [integral_add his (integrable_const _), integral_const, probReal_univ, one_smul]
      exact (add_le_add (hn τ hτ') le_rfl).trans_eq (add_halves ε)

theorem deterministic (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (hg : Tendsto g atTop (𝓝 0)) (ht : Tendsto T atTop atTop)
    (hlap : laplaceConvergence d g T e₂ F) (ξ : Vec d) :
    Tendsto (fun n => ∫ ω, ‖charZ (g n) F (T n) ((g n / √(T n)) • ξ) ω -
        (profile d e₂ F ξ 1 : ℂ)‖ ∂disorder d) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := error_bound hshell hF g T ξ
  have h := LaplaceRecovery.tendsto_of_laplace (disorder d) (error g T e₂ F ξ)
    exponentials_dense_proof (error_meas hshell hF g T ξ) hC
    (error_cont hshell hF hg ht hlap ξ) (hlap ξ)
  simpa only [error, frequency, one_mul] using h

end FixedTime

theorem thm_1_1_proof (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hshell : ShellRegularity d e₂) (hrow : PhysicalRowLimit d e₂) (F : ℝ → ℂ)
    (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) (g T : ℕ → ℝ) (hgpos : ∀ n, 0 < g n)
    (hg : Tendsto g atTop (𝓝 0)) (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop) :
    IsProbabilityMeasure (limitLaw d e₂ F) ∧
      (∀ᶠ n in atTop, ∀ ω : Disorder d, IsProbabilityMeasure (quenchedLaw (g n) F (T n) ω)) ∧
      ∀ f : Vec d → ℝ, Continuous f → (∃ C, ∀ y, |f y| ≤ C) →
        Tendsto (fun n => ∫ ω, |∫ y, f y ∂quenchedLaw (g n) F (T n) ω -
            ∫ y, f y ∂limitLaw d e₂ F| ∂disorder d) atTop (𝓝 0) ∧
          TendstoInMeasure (disorder d) (fun n ω => ∫ y, f y ∂quenchedLaw (g n) F (T n) ω) atTop
            fun _ => ∫ y, f y ∂limitLaw d e₂ F := by
  have hlap : FixedTime.laplaceConvergence d g T e₂ F :=
    eq_4_4_laplace_proof hd e₂ he₂ hshell hrow F hF g T hgpos hg hT
  exact LawTransfer.thm_1_1_of_charZ hd e₂ he₂ hshell F hF hF0 g T hgpos hg hT
    (FixedTime.deterministic hshell hF hg (PhysicalLimit.time_diverges hg hT) hlap)

end AndersonDiffusion
