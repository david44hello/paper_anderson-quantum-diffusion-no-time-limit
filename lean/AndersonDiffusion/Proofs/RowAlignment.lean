-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Steps
public import AndersonDiffusion.Proofs.Elementary
public import AndersonDiffusion.Proofs.Random
public import AndersonDiffusion.Shells.Align

/-!
# The resolvent rows at the energies `E + iη`, in Step 1 of the proof of Theorem 1.1

The limit (3.11) is at the complex energies `E + η r_free(E)`. By the change of the energy as in
Lemma 4.3 it gives the limit of the rows at `E + iη`, uniformly for `E` in the support of the
filter.
-/

@[expose] public section

namespace AndersonDiffusion.RowAlignment

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- The phase sum of the squared row at a nonreal energy is a measurable function of the
disorder. -/
theorem measurable_row (g : ℝ) (k : Vec d) {z : ℂ} (hz : z.im ≠ 0) :
    Measurable fun ω : Disorder d => ∑' x : Site d,
      Complex.exp (Complex.I * (dotSite k x : ℂ)) *
        ((‖green (hamiltonian g ω) z 0 x‖ ^ 2 : ℝ) : ℂ) := by
  refine Measurable.tsum fun x => measurable_const.mul ?_
  exact Complex.continuous_ofReal.measurable.comp
    (((random_resolventOp d g hz).1.1 0 x).norm.pow_const 2)

/-- For `Im z ≠ 0` the phase sum of the squared row of `G(z)` is integrable over the disorder. -/
theorem integrable_row (g : ℝ) (k : Vec d) {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (fun ω : Disorder d => ∑' x : Site d,
      Complex.exp (Complex.I * (dotSite k x : ℂ)) *
        ((‖green (hamiltonian g ω) z 0 x‖ ^ 2 : ℝ) : ℂ)) (disorder d) := by
  refine Integrable.of_bound (measurable_row g k hz).aestronglyMeasurable (|z.im|⁻¹ ^ 2)
    (.of_forall fun ω => ?_)
  let v := resolventOp (hamiltonian g ω) z (delta 0)
  have hv : ‖v‖ ≤ |z.im|⁻¹ := by
    refine ((resolventOp (hamiltonian g ω) z).le_opNorm _).trans ?_
    rw [norm_delta, mul_one]
    exact norm_resolventOp_le (hamiltonian_isSelfAdjoint g ω) hz
  have hs := (summable_sq v).hasSum
  rw [← norm_sq_eq_tsum] at hs
  refine le_trans (tsum_of_norm_bounded hs fun x => ?_)
    (pow_le_pow_left₀ (norm_nonneg _) hv 2)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), green_symm g ω z hz]
  exact mul_le_of_le_one_left (sq_nonneg _) (norm_phase_le k x)

/-- For `ρ ≥ 0` the mean distance of `ρ f` from `c` is at most `ρ` times the mean distance of `f` from `b`,
plus `|ρ b - c|`. -/
private theorem rescale {f : Disorder d → ℂ} (hf : Integrable f (disorder d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (b c : ℝ) :
    (∫ ω, ‖(ρ : ℂ) * f ω - (c : ℂ)‖ ∂disorder d) ≤
      ρ * (∫ ω, ‖f ω - (b : ℂ)‖ ∂disorder d) + |ρ * b - c| := by
  have hi : Integrable (fun ω => ‖f ω - (b : ℂ)‖) (disorder d) :=
    (hf.sub (integrable_const (b : ℂ))).norm
  calc
    _ ≤ ∫ ω, ρ * ‖f ω - (b : ℂ)‖ + |ρ * b - c| ∂disorder d := by
      refine integral_mono (((hf.const_mul (ρ : ℂ)).sub (integrable_const _)).norm)
        ((hi.const_mul ρ).add (integrable_const _)) fun ω => ?_
      change ‖(ρ : ℂ) * f ω - (c : ℂ)‖ ≤ ρ * ‖f ω - (b : ℂ)‖ + |ρ * b - c|
      rw [show (ρ : ℂ) * f ω - (c : ℂ) =
        (ρ : ℂ) * (f ω - (b : ℂ)) + ((ρ * b - c : ℝ) : ℂ) by push_cast; ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ, Complex.norm_real, Real.norm_eq_abs]
    _ = _ := by
      rw [integral_add (hi.const_mul ρ) (integrable_const _), integral_const_mul]
      simp

/-- For `α, β > 0`: if `T n * g n ^ 2 → ∞`, then for all large `n` the height `α / (2 T n)` is positive and
smaller than `β g n ^ 2`. -/
private theorem small_scale {g T : ℕ → ℝ}
    (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᶠ n in atTop, 0 < T n ∧ 0 < α / (2 * T n) ∧ α / (2 * T n) < β * g n ^ 2 := by
  filter_upwards [hT.eventually (eventually_gt_atTop (α / (2 * β)))] with n hn
  change α / (2 * β) < T n * g n ^ 2 at hn
  have ht : 0 < T n := pos_of_mul_pos_left (lt_trans (by positivity) hn) (sq_nonneg (g n))
  refine ⟨ht, by positivity, (div_lt_iff₀ (by positivity)).2 ?_⟩
  exact ((div_lt_iff₀ (by positivity : 0 < 2 * β)).1 hn).trans_eq (by ring)

/-- The wave vector of (3.11) at the damping `α/(2tp)` is `g ξ / √t`. -/
private theorem frequency {α t p : ℝ} (hα : 0 < α) (ht : 0 < t) (hp : 0 < p) (g : ℝ) :
    g * √(2 * (α / (2 * t) / p) * p / α) = g / √t := by
  rw [show 2 * (α / (2 * t) / p) * p / α = t⁻¹ by field_simp, Real.sqrt_inv, div_eq_mul_inv]

set_option linter.unusedVariables false in
/-- The phase sum of the row at `E + iη`, `η = α/(2T n)`, times `η/π`, converges in mean to
`ρ₀(E) / (1 + D₀(E)|ξ|²/α)`, uniformly for `E` in the support of the filter. -/
theorem uniform_row_limit (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hshell : ShellRegularity d e₂) (hrow : PhysicalRowLimit d e₂) (F : ℝ → ℂ)
    (hF : IsFilter d e₂ F) (g T : ℕ → ℝ) (hgpos : ∀ n, 0 < g n) (hg : Tendsto g atTop (𝓝 0))
    (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop) (ξ : Vec d) (α : ℝ) (hα : 0 < α)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ E ∈ tsupport F,
      let η := α / (2 * T n)
      let k := (g n / √(T n)) • ξ
      ∫ ω, ‖(η / Real.pi : ℂ) * (∑' x : Site d,
          Complex.exp (Complex.I * (dotSite k x : ℂ)) *
            ((‖green (hamiltonian (g n) ω) (E + η * Complex.I) 0 x‖ ^ 2 : ℝ) : ℂ)) -
          ((rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α) : ℝ) : ℂ)‖ ∂disorder d ≤ ε := by
  obtain ⟨O, hO, hsub, _, hr, hp, hD, hDpos, _⟩ := hshell
  have hopen : IsOpen (band d e₂) := by unfold band; split <;> exact isOpen_Ioo
  have hc : IsCompact (closure (band d e₂)) := by
    unfold band
    split <;> exact (Metric.isBounded_Ioo _ _).isCompact_closure
  have hpos (E : ℝ) (hE : E ∈ O) : 0 < (rFree d E).im := by
    rw [(hp E hE).1]
    exact mul_pos Real.pi_pos (hp E hE).2
  obtain ⟨ηs, hηs, C, hC, halign⟩ :=
    Shells.align_energy (rFree d) (tsupport F) (band d e₂) O hF.compact hopen hF.support hc hsub hr hpos
  -- On the closed band the imaginary part stays positive and the density is bounded.
  have him : ContinuousOn (fun E => (rFree d E).im) O :=
    Complex.continuous_im.comp_continuousOn hr
  obtain ⟨p₀, hp₀, hpmin⟩ := hc.exists_forall_le' (him.mono hsub)
    (fun E hE => hpos E (hsub hE))
  have hρ : ContinuousOn (rho0 d) O := by
    refine (him.div_const Real.pi).congr fun E hE => ?_
    exact (eq_div_iff Real.pi_ne_zero).2 (by rw [(hp E hE).1, mul_comm])
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn (hρ.mono hsub)
  let B := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let L := fun E => rho0 d E / (1 + drude d E * ‖ξ‖ ^ 2 / α)
  have hL : ContinuousOn L O := by
    refine hρ.div (continuousOn_const.add ((hD.mul continuousOn_const).div_const α)) ?_
    intro E hE
    have := hDpos E hE
    positivity
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.1
    (hc.uniformContinuousOn_of_continuous (hL.mono hsub)) (ε / 2) (by positivity)
  obtain ⟨κ, hκ, hlim⟩ := hrow (ε / 2 / B) (by positivity) ‖ξ‖ α α hα
  -- All smallness conditions are chosen before the energy.
  let β := min (min ηs (δ / C)) (κ * p₀)
  have hβ : 0 < β := by unfold β; positivity
  filter_upwards [small_scale hT hα hβ, hg.eventually (gt_mem_nhds hκ),
    hg.eventually (gt_mem_nhds zero_lt_one)] with n hn hgκ hg1
  obtain ⟨ht, hη, hsmall⟩ := hn
  intro E' hE' η k
  change 0 < η at hη
  have hηβ : η < β := hsmall.trans_le
    (mul_le_of_le_one_right hβ.le (pow_le_one₀ (hgpos n).le hg1.le))
  have hsize := lt_min_iff.mp (lt_min_iff.mp hηβ).1
  obtain ⟨E, hE, hz, hdist⟩ := halign η hη hsize.1.le E' hE'
  have hEc : E ∈ closure (band d e₂) := subset_closure hE
  have hEO := hsub hEc
  have hpE := hpos E hEO
  set θ := η / (rFree d E).im
  have hθ : θ < κ * g n ^ 2 := by
    apply (div_lt_iff₀ hpE).2
    calc
      η < β * g n ^ 2 := hsmall
      _ ≤ (κ * (rFree d E).im) * g n ^ 2 := by
        exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
          (mul_le_mul_of_nonneg_left (hpmin E hEc) hκ.le)) (sq_nonneg _)
      _ = _ := by ring
  have hest := hlim (g n) θ E α ξ (hgpos n) hgκ (div_pos hη hpE) hθ hE
    le_rfl le_rfl le_rfl
  have hk : g n * √(2 * θ * (rFree d E).im / α) = g n / √(T n) :=
    frequency hα ht hpE (g n)
  simp only [hk, hz] at hest
  have hdif : |L E - L E'| ≤ ε / 2 := by
    rw [← Real.dist_eq]
    apply (hosc E hEc E' (subset_closure (hF.support hE')) _).le
    rw [Real.dist_eq]
    exact hdist.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hC).1 hsize.2)
  have hρE := (hp E hEO).2
  have hρB : rho0 d E ≤ B := (le_abs_self _).trans ((hM E hEc).trans (le_max_left _ _))
  have hscale : (η / Real.pi : ℂ) = (rho0 d E : ℂ) * (θ : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    unfold θ
    rw [(hp E hEO).1]
    field_simp
  have hne : ((E' : ℂ) + η * Complex.I).im ≠ 0 := by simpa using hη.ne'
  have hi := (integrable_row (g n) k hne).const_mul (θ : ℂ)
  simp_rw [hscale, mul_assoc (rho0 d E : ℂ) (θ : ℂ)]
  refine (rescale hi hρE.le (1 / (1 + drude d E * ‖ξ‖ ^ 2 / α)) (L E')).trans ?_
  rw [← mul_div_assoc, mul_one]
  refine (add_le_add (mul_le_mul_of_nonneg_left hest hρE.le) hdif).trans ?_
  calc
    _ ≤ B * (ε / 2 / B) + ε / 2 := by gcongr
    _ = ε := by rw [mul_div_cancel₀ _ hB.ne', add_halves]

end AndersonDiffusion.RowAlignment
