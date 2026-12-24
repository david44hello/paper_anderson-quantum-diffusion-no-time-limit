-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.LaplaceGap
public import AndersonDiffusion.Proofs.Plancherel
public import AndersonDiffusion.Proofs.RowAlignment
public import AndersonDiffusion.Proofs.SpectralTransfer

/-!
# The Laplace limit (4.4), Step 1 of the proof of Theorem 1.1

The filter replacement (4.2) writes the Laplace transform of `Z_{τT,k}` as an energy integral of the
resolvent rows, and the limit (3.11) gives the limit of the rows. The regularity of the energy
shells and (3.11) are hypotheses of `eq_4_4_laplace_proof`.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace PhysicalLimit
open HeatProfile Set Fields

variable {e₂ : ℝ} {F : ℝ → ℂ}

theorem time_diverges {g T : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop) : Tendsto T atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hg2 : Tendsto (fun n => g n ^ 2) atTop (𝓝 0) := by simpa using hg.pow 2
  filter_upwards [hg2.eventually (gt_mem_nhds zero_lt_one),
    hT.eventually (eventually_gt_atTop (max b 0))] with n hs hn
  have ht : 0 < T n := pos_of_mul_pos_left ((le_max_right _ _).trans_lt hn) (sq_nonneg _)
  exact (le_max_left b 0).trans (hn.le.trans (mul_le_of_le_one_right ht.le hs.le))

theorem uniform_wave_bound (d : ℕ) (hF : IsTestFunction F) :
    ∃ M ≥ 0, ∀ (g t : ℝ) (ω : Disorder d), ‖wave g F t ω‖ ≤ M := by
  obtain ⟨M,h⟩ := hF.compact.exists_bound_of_continuous hF.smooth.continuous
  have hn := (norm_nonneg _).trans (h 0)
  refine ⟨M,hn,fun g t ω => ?_⟩
  rw [wave_norm_eq]
  apply ((filterOp F (hamiltonian g ω)).le_opNorm _).trans
  rw [norm_delta, mul_one]
  exact norm_filterOp_le (hamiltonian_isSelfAdjoint g ω) F (norm_hamiltonian_le g ω)
    hn (fun u _ => h u)

def target (d : ℕ) (e₂ : ℝ) (F : ℝ → ℂ) (ξ : Vec d) (α : ℝ) : ℝ :=
  ∫ E in band d e₂, ‖F E‖ ^ 2 * (rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α))

def observed (g T α : ℝ) (F : ℝ → ℂ) (k : Vec d) (ω : Disorder d) :=
  ∫ τ in Ioi (0:ℝ), (Real.exp (-(α * τ)) : ℂ) * charZ g F (τ * T) k ω

def rowAverage (e₂ g η : ℝ) (F : ℝ → ℂ) (k : Vec d) (ω : Disorder d) : ℂ :=
  (η / Real.pi : ℂ) * ∫ E in band d e₂, ((‖F E‖ ^ 2 : ℝ) : ℂ) * ∑' x : Site d,
    Complex.exp (Complex.I * (dotSite k x : ℂ)) *
      ((‖green (hamiltonian g ω) (E + η * Complex.I) 0 x‖ ^ 2 : ℝ) : ℂ)

def replacementError (d : ℕ) (F : ℝ → ℂ) (η : ℝ) : ℝ :=
  let C := (2 * (2 * d + 2) * supNorm (deriv F) ^ 2 + 2 * supNorm F ^ 2) / Real.pi
  2 * supNorm F * √(C * η) + C * η

theorem observed_approx (hd : 3 ≤ d) (he₂ : e₂ ∈ Ioo (0:ℝ) (1/100))
    (hF : IsFilter d e₂ F) {g T α : ℝ} (hg : g ∈ Ioc (0:ℝ) 1)
    (hT : 0 < T) (hα : 0 < α) (k : Vec d) (ω : Disorder d) :
    ‖(α : ℂ) * observed g T α F k ω - rowAverage e₂ g (α/(2*T)) F k ω‖ ≤
      replacementError d F (α/(2*T)) := by
  let η := α/(2*T)
  have he : 2 * η = α/T := by unfold η; field_simp
  have hi := eq_4_2_filter_replacement_proof e₂ he₂ hd F hF g η hg
    (by unfold η; positivity) ω _ (norm_phase_le k)
  have hc : 2 * (η : ℂ) = ((α/T : ℝ) : ℂ) := by rw [← he]; push_cast; rfl
  rw [hc] at hi
  simp_rw [he] at hi
  unfold observed
  rw [← LaplaceGap.laplace_scale_complex (fun t => charZ g F t k ω) α hT]
  exact hi

theorem observed_integrable (hF : IsTestFunction F) (g T : ℝ)
    {α : ℝ} (hα : 0 < α) (k : Vec d) (ω : Disorder d) :
    IntegrableOn (fun τ => (Real.exp (-(α * τ)) : ℂ) * charZ g F (τ * T) k ω)
      (Ioi (0:ℝ)) := by
  obtain ⟨M,_,hm⟩ := uniform_wave_bound d hF
  have he : IntegrableOn (fun τ => Real.exp (-(α * τ))) (Ioi (0:ℝ)) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0
  refine (he.mul_const (M^2)).mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun τ => ?_)
  · exact Continuous.mul (by fun_prop)
      ((char_cont g F k ω).comp (continuous_id.mul continuous_const))
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left ((char_norm g _ F k ω).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hm _ _ _) 2)) (Real.exp_pos _).le

theorem transform_eq (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (g T : ℝ) {α : ℝ} (hα : 0 < α) (k ξ : Vec d) (ω : Disorder d) :
    α * ‖∫ τ in Ioi (0:ℝ), (Real.exp (-(α * τ)) : ℂ) *
        (charZ g F (τ * T) k ω - (profile d e₂ F ξ τ : ℂ))‖ =
      ‖(α : ℂ) * observed g T α F k ω - (target d e₂ F ξ α : ℂ)‖ := by
  have hp := integrableOn_laplace_profile hshell hF ξ hα
  have ht := observed_integrable hF.toIsTestFunction g T hα k ω
  have hc : IntegrableOn (fun τ => (Real.exp (-(α * τ)) : ℂ) *
      (profile d e₂ F ξ τ : ℂ)) (Ioi (0:ℝ)) := by
    simp_rw [← Complex.ofReal_mul]
    exact hp.ofReal (𝕜 := ℂ)
  unfold observed target
  simp_rw [mul_sub]
  rw [integral_sub ht hc, ← laplace_profile hshell hF ξ hα]
  simp_rw [← Complex.ofReal_mul (Real.exp _) _, integral_complex_ofReal,
    Complex.ofReal_mul α, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]

theorem transfer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {u v : ℕ → Ω → ℂ} {z : ℂ} {b : ℕ → ℝ}
    (hu : ∀ᶠ n in atTop, ∀ ω, ‖u n ω - v n ω‖ ≤ b n)
    (hb : Tendsto b atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, Integrable (fun ω => ‖v n ω - z‖) μ)
    (hv : Tendsto (fun n => ∫ ω, ‖v n ω - z‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ‖u n ω - z‖ ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun _ => norm_nonneg _)
    ?_ (show Tendsto (fun n => b n + ∫ ω, ‖v n ω - z‖ ∂μ) atTop (𝓝 0)
      from by simpa using hb.add hv)
  filter_upwards [hi,hu] with n hin hun
  calc
    _ ≤ ∫ ω, b n + ‖v n ω - z‖ ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        ((integrable_const _).add hin) (.of_forall fun ω => ?_)
      exact (norm_sub_le_norm_sub_add_norm_sub (u n ω) (v n ω) z).trans
        (add_le_add (hun ω) le_rfl)
    _ = _ := by rw [integral_add (integrable_const _) hin]; simp

end PhysicalLimit

open PhysicalLimit in
theorem eq_4_4_laplace_proof (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hshell : ShellRegularity d e₂) (hrow : PhysicalRowLimit d e₂) (F : ℝ → ℂ)
    (hF : IsFilter d e₂ F) (g T : ℕ → ℝ) (hgpos : ∀ n, 0 < g n) (hg : Tendsto g atTop (𝓝 0))
    (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop) (ξ : Vec d) (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n => ∫ ω, ‖∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-(α * τ)) : ℂ) *
        (charZ (g n) F (τ * T n) ((g n / √(T n)) • ξ) ω -
          ((∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E * Real.exp (-(drude d E * ‖ξ‖ ^ 2 * τ)) : ℝ) :
            ℂ))‖ ∂disorder d) atTop (𝓝 0) := by
  let η := fun n => α/(2*T n)
  let k := fun n => (g n / √(T n)) • ξ
  let u := fun n ω => (α : ℂ) * observed (g n) (T n) α F (k n) ω
  let v := fun n ω => rowAverage e₂ (g n) (η n) F (k n) ω
  have ht := time_diverges hg hT
  have heta : Tendsto η atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ht.const_mul_atTop zero_lt_two)
  have hb : Tendsto (fun n => replacementError d F (η n)) atTop (𝓝 0) := by
    have hc : Continuous (replacementError d F) := by unfold replacementError; fun_prop
    simpa [Function.comp_def, replacementError] using (hc.tendsto 0).comp heta
  have hu : ∀ᶠ n in atTop, ∀ ω, ‖u n ω - v n ω‖ ≤ replacementError d F (η n) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      hg.eventually (gt_mem_nhds zero_lt_one)] with n hn hgn
    exact observed_approx hd he₂ hF ⟨hgpos n,hgn.le⟩ hn hα (k n)
  have hv := SpectralTransfer.tendsto_spectral_error hd e₂ he₂ hshell F hF g T hgpos hg hT ξ α hα
    (RowAlignment.uniform_row_limit hd e₂ he₂ hshell hrow F hF g T hgpos hg hT ξ α hα)
  have hi := SpectralTransfer.eventually_integrable_spectral_error hd e₂ he₂ hshell F hF
    g T hgpos hg hT ξ α hα
  have h := transfer (disorder d) (z := (target d e₂ F ξ α : ℂ)) hu hb hi hv
  have he := h.div_const α
  rw [zero_div] at he
  refine he.congr fun n => ?_
  simp only [u, ← transform_eq hshell hF _ _ hα, integral_const_mul, mul_div_cancel_left₀ _ hα.ne']
  rfl

end AndersonDiffusion
