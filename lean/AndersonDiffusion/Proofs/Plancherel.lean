-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Laws
public import AndersonDiffusion.Proofs.Basic
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Lemma 4.2: the Plancherel identity and the replacement of the energy filter

The Laplace transform of the evolution is the resolvent,
`∫₀^∞ exp(i z t) U_t φ dt = -i G(z) φ` for `Im z > 0`. The Plancherel theorem for functions with
values in `ℓ²(ℤᵈ)` then turns an exponential time average into an integral over the energy:
`2η ∫₀^∞ exp(-2ηt) ⟨U_t φ, B U_t φ⟩ dt = (η/π) ∫ ⟨G(E+iη) φ, B G(E+iη) φ⟩ dE`.
In particular `(η/π) ∫ ‖G(E+iη) φ‖² dE = ‖φ‖²`.

For `φ = F(H) e₀` the vector `G(E+iη) F(H) e₀` is replaced by `F(E) G(E+iη) e₀` up to the error
`b_E = φ_E(H) e₀`, `φ_E(u) = (F(u) - F(E))/(u - E - iη)`, whose square integral over the energy is
bounded uniformly in `η`.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

/-! ## The Fourier transform of an integrable and square integrable function -/

section Fourier

open FourierTransform
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- The Fourier integral of an integrable function is continuous. -/
theorem plancherel_continuous_fourier {f : ℝ → X} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

/-- On integrable and square integrable functions the `L²` Fourier transform is given by the
Fourier integral. -/
theorem plancherel_fourier_toLp {f : ℝ → X} (h1 : Integrable f) (h2 : MemLp f 2) :
    ((𝓕 (h2.toLp f) : Lp (α := ℝ) X 2 volume) : ℝ → X) =ᵐ[volume] 𝓕 f := by
  have hF : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    (plancherel_continuous_fourier h1).locallyIntegrable ?_
  intro u hu hcu
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ u) := hcu.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ u) := by fun_prop
  let s : SchwartzMap ℝ ℂ := hg₁.toSchwartzMap hg₂
  have hs : ∀ x, s x = (u x : ℂ) := fun x => rfl
  have e1 : ∫ x, u x • ((𝓕 (h2.toLp f) : Lp (α := ℝ) X 2 volume) : ℝ → X) x =
      Lp.toTemperedDistribution (𝓕 (h2.toLp f) : Lp (α := ℝ) X 2 volume) s := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hs, Complex.coe_smul]
  have e2 : Lp.toTemperedDistribution (𝓕 (h2.toLp f) : Lp (α := ℝ) X 2 volume) s =
      ∫ x, (𝓕 s) x • f x := by
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
      Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx]
  have e3 : ∫ x, (𝓕 s) x • f x = ∫ x, s x • (𝓕 f) x := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
      (L := innerₗ ℝ) (f := (s : ℝ → ℂ)) (g := f) Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ s.integrable h1
    rw [flip_innerₗ] at h
    exact h
  rw [e1, e2, e3]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [hs, Complex.coe_smul]

/-- The Fourier integral of an integrable and square integrable function is square integrable. -/
theorem plancherel_memLp_fourier {f : ℝ → X} (h1 : Integrable f) (h2 : MemLp f 2) :
    MemLp (𝓕 f) 2 :=
  (Lp.memLp (𝓕 (h2.toLp f) : Lp (α := ℝ) X 2 volume)).ae_eq (plancherel_fourier_toLp h1 h2)

/-- The Plancherel theorem for the Fourier integral, with a bounded operator `B`. -/
theorem plancherel_integral_inner {f : ℝ → X} (h1 : Integrable f) (h2 : MemLp f 2)
    (B : X →L[ℂ] X) :
    ∫ ξ, ⟪(𝓕 f) ξ, B ((𝓕 f) ξ)⟫_ℂ = ∫ t, ⟪f t, B (f t)⟫_ℂ := by
  have k1 : Integrable (fun t => B (f t)) := B.integrable_comp h1
  have k2 : MemLp (fun t => B (f t)) 2 := B.comp_memLp' h2
  have hB : 𝓕 (fun t => B (f t)) = fun ξ => B ((𝓕 f) ξ) := by
    funext ξ
    have hi : Integrable (fun v : ℝ => (Real.fourierChar (-(v * ξ)) : ℂ) • f v) := by
      refine ((Real.fourierIntegral_convergent_iff (μ := volume) (f := f) ξ).2 h1).congr
        (.of_forall fun v => ?_)
      simp only [Circle.smul_def, RCLike.inner_apply, conj_trivial, mul_comm ξ v]
    simp only [Real.fourier_real_eq, Circle.smul_def]
    rw [← B.integral_comp_comm hi]
    simp only [map_smul]
  have h := Lp.inner_fourier_eq (h2.toLp f) (k2.toLp _)
  rw [L2.inner_def, L2.inner_def] at h
  calc ∫ ξ, ⟪(𝓕 f) ξ, B ((𝓕 f) ξ)⟫_ℂ
      = ∫ ξ, ⟪(𝓕 (h2.toLp f) : Lp (α := ℝ) X 2 volume) ξ,
          (𝓕 (k2.toLp _) : Lp (α := ℝ) X 2 volume) ξ⟫_ℂ := by
        refine integral_congr_ae ?_
        filter_upwards [plancherel_fourier_toLp h1 h2, plancherel_fourier_toLp k1 k2] with ξ a b
        rw [a, b, hB]
    _ = ∫ t, ⟪(h2.toLp f) t, (k2.toLp _) t⟫_ℂ := h
    _ = ∫ t, ⟪f t, B (f t)⟫_ℂ := by
        refine integral_congr_ae ?_
        filter_upwards [h2.coeFn_toLp, k2.coeFn_toLp] with t a b
        rw [a, b]

end Fourier

/-! ## The Laplace transform of the evolution -/

section Laplace

variable {d : ℕ} {A : Op d}

theorem plancherel_resolvent_im_ne {η : ℝ} (hη : 0 < η) (E : ℝ) :
    ((E : ℂ) + η * Complex.I).im ≠ 0 := by
  simpa using hη.ne'

theorem plancherel_norm_exp (η E t : ℝ) :
    ‖Complex.exp (Complex.I * (E + η * Complex.I) * t)‖ = Real.exp (-(η * t)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [mul_assoc]

theorem plancherel_continuous_evol_apply (φ : State d) : Continuous fun t => evol A t φ :=
  (continuous_evol (A := A)).clm_apply continuous_const

theorem plancherel_integrableOn (hA : IsSelfAdjoint A) {η : ℝ} (hη : 0 < η) (E : ℝ)
    (φ : State d) :
    IntegrableOn (fun t : ℝ => Complex.exp (Complex.I * (E + η * Complex.I) * t) • evol A t φ)
      (Set.Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hη).mul_const ‖φ‖) ?_
    (.of_forall fun t => ?_)
  · refine Continuous.aestronglyMeasurable ?_
    exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (Complex.I * (E + η * Complex.I) * t)).smul (plancherel_continuous_evol_apply φ)
  · rw [norm_smul, plancherel_norm_exp, norm_evol_apply hA, neg_mul]

theorem plancherel_evol_resolvent_comm (hA : IsSelfAdjoint A) (t : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Commute (evol A t) (resolventOp A z) := by
  rw [resolventOp_eq_filterOp hA hz]
  exact evol_filterOp_comm hA t _

/-- The Laplace transform of the evolution, for a self-adjoint operator and `η > 0`: `∫₀^∞ exp(i(E + iη)t) U_t
φ dt = -i G(E + iη) φ`. -/
theorem plancherel_laplace (hA : IsSelfAdjoint A) {η : ℝ} (hη : 0 < η) (E : ℝ) (φ : State d) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (E + η * Complex.I) * t) • evol A t φ =
      (-Complex.I) • resolventOp A (E + η * Complex.I) φ := by
  set z : ℂ := E + η * Complex.I with hzdef
  have hz : z.im ≠ 0 := plancherel_resolvent_im_ne hη E
  set ψ : State d := resolventOp A z φ with hψ
  have hφ : A ψ - z • ψ = φ := by
    have h := congrArg (fun T : Op d => T φ) (mul_resolventOp_cancel hA hz)
    simpa using h
  have hcomm : ∀ t, A (evol A t ψ) = evol A t (A ψ) := by
    intro t
    have h := (evol_filterOp_comm hA t (fun u => (u : ℂ))).eq
    rw [filterOp_id hA] at h
    exact (congrArg (fun T : Op d => T ψ) h).symm
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => Complex.I • Complex.exp (Complex.I * z * t) • evol A t ψ)
        (Complex.exp (Complex.I * z * t) • evol A t φ) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * z * t))
        (Complex.exp (Complex.I * z * t) * (Complex.I * z)) t := by
      have h0 : HasDerivAt (fun t : ℝ => Complex.I * z * (t : ℂ)) (Complex.I * z) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * z)
      exact h0.cexp
    have h2 : HasDerivAt (fun t : ℝ => evol A t ψ) ((-(Complex.I • (A * evol A t))) ψ) t :=
      ((ContinuousLinearMap.apply ℂ (State d) ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_evol (A := A) t)
    have h3 := (h1.smul h2).const_smul Complex.I
    refine h3.congr_deriv ?_
    have e1 : (-(Complex.I • (A * evol A t))) ψ = -(Complex.I • evol A t (A ψ)) := by
      rw [← hcomm t]; rfl
    rw [e1, ← hφ, map_sub, map_smul]
    have e2 : Complex.I * (Complex.I * z) = -z := by linear_combination z * Complex.I_sq
    simp only [smul_add, smul_neg, smul_sub, smul_smul]
    rw [show Complex.I * (Complex.exp (Complex.I * z * t) * Complex.I) =
        -Complex.exp (Complex.I * z * t) by
        linear_combination Complex.exp (Complex.I * z * t) * Complex.I_sq,
      show Complex.I * (Complex.exp (Complex.I * z * t) * (Complex.I * z)) =
        -(Complex.exp (Complex.I * z * t) * z) by
        linear_combination Complex.exp (Complex.I * z * t) * z * Complex.I_sq]
    module
  have hlim : Tendsto (fun t : ℝ => Complex.I • Complex.exp (Complex.I * z * t) • evol A t ψ)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : ∀ t : ℝ, ‖Complex.I • Complex.exp (Complex.I * z * t) • evol A t ψ‖ =
        Real.exp (-(η * t)) * ‖ψ‖ := by
      intro t
      rw [norm_smul, norm_smul, hzdef, plancherel_norm_exp, norm_evol_apply hA, Complex.norm_I,
        one_mul]
    simp_rw [h1]
    have h2 : Tendsto (fun t : ℝ => Real.exp (-(η * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hη)
    simpa using h2.mul_const ‖ψ‖
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (plancherel_integrableOn hA hη E φ) hlim]
  simp [evol_zero, neg_smul]

/-! ## The Plancherel identity -/

/-- The evolution with the factor `exp(-ηt)`, a damping for `η > 0`, cut off at negative times. -/
noncomputable def plancherelSignal (A : Op d) (η : ℝ) (φ : State d) : ℝ → State d :=
  (Set.Ioi (0 : ℝ)).indicator fun t => ((Real.exp (-(η * t)) : ℝ) : ℂ) • evol A t φ

theorem plancherel_signal_aux (η : ℝ) (φ : State d) (t : ℝ) :
    Complex.exp (Complex.I * ((0 : ℝ) + η * Complex.I) * t) • evol A t φ =
      ((Real.exp (-(η * t)) : ℝ) : ℂ) • evol A t φ := by
  congr 1
  push_cast
  congr 1
  linear_combination (η * t : ℂ) * Complex.I_sq

theorem plancherel_signal_integrable (hA : IsSelfAdjoint A) {η : ℝ} (hη : 0 < η) (φ : State d) :
    Integrable (plancherelSignal A η φ) := by
  rw [plancherelSignal, integrable_indicator_iff measurableSet_Ioi]
  exact (plancherel_integrableOn hA hη 0 φ).congr
    (.of_forall fun t => plancherel_signal_aux η φ t)

theorem plancherel_signal_memLp (hA : IsSelfAdjoint A) {η : ℝ} (hη : 0 < η) (φ : State d) :
    MemLp (plancherelSignal A η φ) 2 := by
  rw [memLp_two_iff_integrable_sq_norm
    (plancherel_signal_integrable hA hη φ).aestronglyMeasurable]
  have h : (fun t => ‖plancherelSignal A η φ t‖ ^ 2) =
      (Set.Ioi (0 : ℝ)).indicator fun t => Real.exp (-(2 * η) * t) * ‖φ‖ ^ 2 := by
    funext t
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp only [plancherelSignal, Set.indicator_of_mem ht, norm_smul, norm_evol_apply hA,
        Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    · simp [plancherelSignal, Set.indicator_of_notMem ht]
  rw [h, integrable_indicator_iff measurableSet_Ioi]
  exact (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 2 * η)).mul_const _

open FourierTransform in
theorem plancherel_fourier_signal (hA : IsSelfAdjoint A) {η : ℝ} (hη : 0 < η) (φ : State d)
    (ξ : ℝ) :
    (𝓕 (plancherelSignal A η φ)) ξ =
      (-Complex.I) • resolventOp A (((-2 * Real.pi) * ξ : ℝ) + η * Complex.I) φ := by
  rw [← plancherel_laplace hA hη, Real.fourier_real_eq_integral_exp_smul,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : t ∈ Set.Ioi (0 : ℝ)
  · simp only [plancherelSignal, Set.indicator_of_mem ht, smul_smul]
    congr 1
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(η * t : ℂ)) * Complex.I_sq
  · simp only [plancherelSignal, Set.indicator_of_notMem ht, smul_zero]

theorem plancherel_inner_smul_I (B : Op d) (v : State d) :
    ⟪(-Complex.I) • v, B ((-Complex.I) • v)⟫_ℂ = ⟪v, B v⟫_ℂ := by
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
  simp

/-- The Plancherel identity for a self-adjoint operator `A` and a bounded operator `B`. -/
theorem plancherel_identity (hA : IsSelfAdjoint A) {η : ℝ} (hη : 0 < η) (φ : State d)
    (B : Op d) :
    2 * (η : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(2 * η * t)) : ℂ) *
        ⟪evol A t φ, B (evol A t φ)⟫_ℂ =
      (η / Real.pi : ℂ) * ∫ E : ℝ,
        ⟪resolventOp A (E + η * Complex.I) φ, B (resolventOp A (E + η * Complex.I) φ)⟫_ℂ := by
  have h := plancherel_integral_inner (plancherel_signal_integrable hA hη φ)
    (plancherel_signal_memLp hA hη φ) B
  simp_rw [plancherel_fourier_signal hA hη, plancherel_inner_smul_I] at h
  rw [Measure.integral_comp_mul_left (fun E : ℝ => ⟪resolventOp A (E + η * Complex.I) φ,
    B (resolventOp A (E + η * Complex.I) φ)⟫_ℂ) (-2 * Real.pi)] at h
  have hr : ∫ t, ⟪plancherelSignal A η φ t, B (plancherelSignal A η φ t)⟫_ℂ =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(2 * η * t)) : ℂ) *
        ⟪evol A t φ, B (evol A t φ)⟫_ℂ := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun t => ?_)
    by_cases ht : t ∈ Set.Ioi (0 : ℝ)
    · simp only [plancherelSignal, Set.indicator_of_mem ht]
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Real.exp_add]
      congr 3
      ring
    · simp [plancherelSignal, Set.indicator_of_notMem ht]
  rw [← hr, ← h, abs_inv, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-- `E ↦ G(E + iη) φ` is square integrable, for a self-adjoint operator and `η > 0`. -/
theorem plancherel_memLp_resolvent (hA : IsSelfAdjoint A) {η : ℝ} (hη : 0 < η) (φ : State d) :
    MemLp (fun E : ℝ => resolventOp A (E + η * Complex.I) φ) 2 := by
  have h := (plancherel_memLp_fourier (plancherel_signal_integrable hA hη φ)
    (plancherel_signal_memLp hA hη φ)).const_smul Complex.I
  have h1 : (Complex.I • FourierTransform.fourier (plancherelSignal A η φ)) = fun ξ : ℝ =>
      resolventOp A (((-2 * Real.pi) * ξ : ℝ) + η * Complex.I) φ := by
    funext ξ
    rw [Pi.smul_apply, plancherel_fourier_signal hA hη, smul_smul]
    simp
  rw [h1] at h
  have hc : Continuous fun ξ : ℝ => resolventOp A (((-2 * Real.pi) * ξ : ℝ) + η * Complex.I) φ := by
    rw [← h1]
    exact (plancherel_continuous_fourier (plancherel_signal_integrable hA hη φ)).const_smul _
  have hpi : (-2 * Real.pi) ≠ 0 := by simp [Real.pi_ne_zero]
  have hc' : Continuous fun E : ℝ => resolventOp A (E + η * Complex.I) φ := by
    have h0 : Continuous fun E : ℝ => (-2 * Real.pi)⁻¹ * E := by fun_prop
    refine (hc.comp h0).congr fun E => ?_
    simp only [Function.comp_apply, mul_inv_cancel_left₀ hpi]
  rw [memLp_two_iff_integrable_sq_norm hc'.aestronglyMeasurable]
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable] at h
  exact (integrable_comp_mul_left_iff
    (fun E : ℝ => ‖resolventOp A (E + η * Complex.I) φ‖ ^ 2) hpi).1 h

/-- `(η/π) ∫ ‖G(E + iη) φ‖² dE = ‖φ‖²`, for a self-adjoint operator and `η > 0`. -/
theorem plancherel_norm_sq (hA : IsSelfAdjoint A) {η : ℝ} (hη : 0 < η) (φ : State d) :
    η / Real.pi * ∫ E : ℝ, ‖resolventOp A (E + η * Complex.I) φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  have h := plancherel_identity hA hη φ 1
  have hv : ∀ v : State d, ⟪v, (1 : Op d) v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h2 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * η * t)) = (2 * η)⁻¹ := by
    have h3 := integral_exp_mul_Ioi (a := -(2 * η)) (by linarith) 0
    simp only [neg_mul, mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, one_div] at h3
    exact h3
  simp only [hv, norm_evol_apply hA, ← Complex.ofReal_mul, integral_complex_ofReal] at h
  rw [integral_mul_const, h2] at h
  have h6 : 2 * η * ((2 * η)⁻¹ * ‖φ‖ ^ 2) =
      η / Real.pi * ∫ E : ℝ, ‖resolventOp A (E + η * Complex.I) φ‖ ^ 2 := by exact_mod_cast h
  rw [← h6, mul_inv_cancel_left₀ (by positivity)]

end Laplace

/-! ## The replacement of the filter by its value at the energy -/

section Remainder

variable {d : ℕ} {A : Op d}

theorem plancherel_continuous_resolvent_fun {z : ℂ} (hz : z.im ≠ 0) :
    Continuous fun u : ℝ => ((u : ℂ) - z)⁻¹ := by
  refine Continuous.inv₀ (by fun_prop) fun u hu => hz ?_
  have h := congrArg Complex.im (sub_eq_zero.1 hu)
  simpa using h.symm

/-- The remainder `G(z) (F(A) - c)` as a function of `A`. -/
theorem plancherel_remainder_eq (hA : IsSelfAdjoint A) {F : ℝ → ℂ} (hF : Continuous F) {z : ℂ}
    (hz : z.im ≠ 0) (c : ℂ) :
    resolventOp A z * filterOp F A - c • resolventOp A z =
      filterOp (fun u => ((u : ℂ) - z)⁻¹ * F u - c * ((u : ℂ) - z)⁻¹) A := by
  have hr := plancherel_continuous_resolvent_fun hz
  have h1 : Continuous fun u : ℝ => ((u : ℂ) - z)⁻¹ * F u := hr.mul hF
  have h2 : Continuous fun u : ℝ => c * ((u : ℂ) - z)⁻¹ := continuous_const.mul hr
  rw [filterOp_sub hA h1 h2, filterOp_mul hA hr hF,
    filterOp_const_mul hA c hr, resolventOp_eq_filterOp hA hz]

theorem plancherel_remainder_le (hA : IsSelfAdjoint A) {F : ℝ → ℂ} (hF : Continuous F) {z : ℂ}
    (hz : z.im ≠ 0) (c : ℂ) {M C : ℝ} (hM : ‖A‖ ≤ M) (hC : 0 ≤ C)
    (h : ∀ u ∈ Set.Icc (-M) M, ‖F u - c‖ ≤ C * ‖(u : ℂ) - z‖) (φ : State d) :
    ‖resolventOp A z (filterOp F A φ) - c • resolventOp A z φ‖ ≤ C * ‖φ‖ := by
  have hn : ‖filterOp (fun u => ((u : ℂ) - z)⁻¹ * F u - c * ((u : ℂ) - z)⁻¹) A‖ ≤ C := by
    refine norm_filterOp_le hA _ hM hC fun u hu => ?_
    have hne : 0 < ‖(u : ℂ) - z‖ := by
      refine norm_pos_iff.2 fun h0 => hz ?_
      have h := congrArg Complex.im (sub_eq_zero.1 h0)
      simpa using h.symm
    rw [mul_comm c, ← mul_sub, norm_mul, norm_inv, inv_mul_le_iff₀ hne, mul_comm]
    exact h u hu
  rw [← plancherel_remainder_eq hA hF hz c] at hn
  exact (ContinuousLinearMap.le_opNorm _ φ).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg φ))

/-- `∫_M^∞ (E - M + 1)⁻² dE = 1`. -/
theorem plancherel_tail (M : ℝ) :
    IntegrableOn (fun E : ℝ => ((E - M + 1) ^ 2)⁻¹) (Set.Ioi M) ∧
      ∫ E in Set.Ioi M, ((E - M + 1) ^ 2)⁻¹ = 1 := by
  have hd : ∀ E ∈ Set.Ici M, HasDerivAt (fun E : ℝ => -(E - M + 1)⁻¹) ((E - M + 1) ^ 2)⁻¹ E := by
    intro E hE
    have hE' : M ≤ E := hE
    have h1 : HasDerivAt (fun E : ℝ => E - M + 1) 1 E :=
      ((hasDerivAt_id E).sub_const M).add_const 1
    have h2 := (h1.inv (by linarith)).neg
    exact h2.congr_deriv (by rw [neg_div, neg_neg, one_div])
  have hp : ∀ E ∈ Set.Ioi M, 0 ≤ ((E - M + 1) ^ 2)⁻¹ := fun E _ => by positivity
  have ht : Tendsto (fun E : ℝ => -(E - M + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun E : ℝ => E - M + 1) atTop atTop := by
      have : (fun E : ℝ => E - M + 1) = fun E => E + (1 - M) := by funext E; ring
      rw [this]
      exact tendsto_atTop_add_const_right _ _ tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp ht]
  simp

/-- For `M ≥ 0`, an integrable function that is at most `K` on `[-M, M]` and at most `N (|E| - M + 1)⁻²`
outside has integral at most `2 M K + 2 N`. -/
theorem plancherel_integral_bound {h : ℝ → ℝ} (hi : Integrable h) {M K N : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ E, |E| ≤ M → h E ≤ K) (h2 : ∀ E, M < |E| → h E ≤ N * ((|E| - M + 1) ^ 2)⁻¹) :
    ∫ E, h E ≤ 2 * M * K + 2 * N := by
  obtain ⟨t1, t2⟩ := plancherel_tail M
  have hright : ∫ E in Set.Ioi M, h E ≤ N := by
    calc ∫ E in Set.Ioi M, h E ≤ ∫ E in Set.Ioi M, N * ((E - M + 1) ^ 2)⁻¹ := by
          refine setIntegral_mono_on hi.integrableOn (t1.const_mul N) measurableSet_Ioi
            fun E hE => ?_
          have hE' : M < E := hE
          have h3 := h2 E (by rwa [abs_of_pos (by linarith)])
          rwa [abs_of_pos (by linarith)] at h3
      _ = N := by rw [integral_const_mul, t2, mul_one]
  have hleft : ∫ E in Set.Iic (-M), h E ≤ N := by
    rw [← integral_comp_neg_Ioi]
    calc ∫ E in Set.Ioi M, h (-E) ≤ ∫ E in Set.Ioi M, N * ((E - M + 1) ^ 2)⁻¹ := by
          refine setIntegral_mono_on hi.comp_neg.integrableOn (t1.const_mul N)
            measurableSet_Ioi fun E hE => ?_
          have hE' : M < E := hE
          have h3 := h2 (-E) (by rwa [abs_neg, abs_of_pos (by linarith)])
          rwa [abs_neg, abs_of_pos (by linarith)] at h3
      _ = N := by rw [integral_const_mul, t2, mul_one]
  have hmid : ∫ E in Set.Ioc (-M) M, h E ≤ 2 * M * K := by
    calc ∫ E in Set.Ioc (-M) M, h E ≤ ∫ _ in Set.Ioc (-M) M, K := by
          refine setIntegral_mono_on hi.integrableOn (integrableOn_const (by simp))
            measurableSet_Ioc fun E hE => h1 E (abs_le.2 ⟨hE.1.le, hE.2⟩)
      _ = 2 * M * K := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
          ring
  rw [← intervalIntegral.integral_of_le (by linarith)] at hmid
  have e1 := intervalIntegral.integral_Iic_add_Ioi (b := -M) hi.integrableOn hi.integrableOn
  have e2 := intervalIntegral.integral_interval_add_Ioi (a := -M) (b := M)
    hi.integrableOn hi.integrableOn
  linarith

/-- Cauchy--Schwarz for the norms of two square integrable functions. -/
theorem plancherel_cauchy_schwarz {a b : ℝ → State d} (ha : MemLp a 2) (hb : MemLp b 2) :
    ∫ E, ‖a E‖ * ‖b E‖ ≤ √(∫ E, ‖a E‖ ^ 2) * √(∫ E, ‖b E‖ ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure ℝ))
    (p := 2) (q := 2) (by exact Real.HolderConjugate.two_two)
    (f := fun E => ‖a E‖) (g := fun E => ‖b E‖) (.of_forall fun _ => norm_nonneg _)
    (.of_forall fun _ => norm_nonneg _) (by simpa using ha.norm) (by simpa using hb.norm)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h

theorem plancherel_integrable_inner {a b : ℝ → State d} (ha : MemLp a 2) (hb : MemLp b 2)
    (B : Op d) : Integrable fun E => ⟪a E, B (b E)⟫_ℂ := by
  have hb' : MemLp (fun E => B (b E)) 2 := B.comp_memLp' hb
  refine (L2.integrable_inner (𝕜 := ℂ) (ha.toLp a) (hb'.toLp _)).congr ?_
  filter_upwards [ha.coeFn_toLp, hb'.coeFn_toLp] with E h1 h2
  rw [h1, h2]

/-- The difference of the quadratic forms of `a + b` and of `a`. -/
theorem plancherel_form_diff (B : Op d) (hB : ‖B‖ ≤ 1) (v a : State d) :
    ‖⟪v, B v⟫_ℂ - ⟪a, B a⟫_ℂ‖ ≤ 2 * (‖a‖ * ‖v - a‖) + ‖v - a‖ ^ 2 := by
  set b := v - a with hb
  have hv : v = a + b := by rw [hb]; abel
  have hBn : ∀ w : State d, ‖B w‖ ≤ ‖w‖ := fun w =>
    (B.le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg w) hB)
  have e : ⟪v, B v⟫_ℂ - ⟪a, B a⟫_ℂ = ⟪a, B b⟫_ℂ + ⟪b, B a⟫_ℂ + ⟪b, B b⟫_ℂ := by
    rw [hv, map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  have i : ∀ w w' : State d, ‖⟪w, B w'⟫_ℂ‖ ≤ ‖w‖ * ‖w'‖ := fun w w' =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hBn w') (norm_nonneg w))
  rw [e]
  calc ‖⟪a, B b⟫_ℂ + ⟪b, B a⟫_ℂ + ⟪b, B b⟫_ℂ‖ ≤ ‖⟪a, B b⟫_ℂ‖ + ‖⟪b, B a⟫_ℂ‖ + ‖⟪b, B b⟫_ℂ‖ :=
        norm_add₃_le
    _ ≤ ‖a‖ * ‖b‖ + ‖b‖ * ‖a‖ + ‖b‖ * ‖b‖ := by gcongr <;> exact i _ _
    _ = 2 * (‖a‖ * ‖b‖) + ‖b‖ ^ 2 := by ring

/-- The replacement of `G(E+iη) v` by square integrable vectors `a_E`. -/
theorem plancherel_replace (B : Op d) (hB : ‖B‖ ≤ 1) {v a : ℝ → State d} (hv : MemLp v 2)
    (ha : MemLp a 2) {κ N C : ℝ} (hκ : 0 ≤ κ) (hN : 0 ≤ N)
    (h1 : κ * ∫ E, ‖a E‖ ^ 2 ≤ N ^ 2) (h2 : ∫ E, ‖v E - a E‖ ^ 2 ≤ C) :
    ‖((κ : ℂ) * ∫ E, ⟪v E, B (v E)⟫_ℂ) - ((κ : ℂ) * ∫ E, ⟪a E, B (a E)⟫_ℂ)‖ ≤
      2 * N * √(κ * C) + κ * C := by
  have hb : MemLp (fun E => v E - a E) 2 := hv.sub ha
  have hb2 : Integrable fun E => ‖v E - a E‖ ^ 2 := hb.integrable_norm_pow (by norm_num)
  have hab : Integrable fun E => ‖a E‖ * ‖v E - a E‖ := by
    have := ha.norm.integrable_mul hb.norm
    exact this
  set P := ∫ E, ‖a E‖ ^ 2
  set Q := ∫ E, ‖v E - a E‖ ^ 2
  have hP : 0 ≤ P := integral_nonneg fun _ => sq_nonneg _
  have hQ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have k1 : ‖(∫ E, ⟪v E, B (v E)⟫_ℂ) - ∫ E, ⟪a E, B (a E)⟫_ℂ‖ ≤ 2 * (√P * √Q) + Q := by
    rw [← integral_sub (plancherel_integrable_inner hv hv B) (plancherel_integrable_inner ha ha B)]
    calc ‖∫ E, (⟪v E, B (v E)⟫_ℂ - ⟪a E, B (a E)⟫_ℂ)‖
        ≤ ∫ E, (2 * (‖a E‖ * ‖v E - a E‖) + ‖v E - a E‖ ^ 2) :=
          norm_integral_le_of_norm_le ((hab.const_mul 2).add hb2)
            (.of_forall fun E => plancherel_form_diff B hB (v E) (a E))
      _ = 2 * (∫ E, ‖a E‖ * ‖v E - a E‖) + Q := by
          rw [integral_add (hab.const_mul 2) hb2, integral_const_mul]
      _ ≤ 2 * (√P * √Q) + Q := by
          have := plancherel_cauchy_schwarz ha hb
          linarith
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ]
  have k2 : √(κ * P) ≤ N := (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hN)
  have k3 : √(κ * Q) ≤ √(κ * C) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 hκ)
  have k4 : κ * (√P * √Q) = √(κ * P) * √(κ * Q) := by
    rw [Real.sqrt_mul hκ, Real.sqrt_mul hκ]
    linear_combination (-(√P * √Q)) * Real.mul_self_sqrt hκ
  calc κ * ‖(∫ E, ⟪v E, B (v E)⟫_ℂ) - ∫ E, ⟪a E, B (a E)⟫_ℂ‖
      ≤ κ * (2 * (√P * √Q) + Q) := mul_le_mul_of_nonneg_left k1 hκ
    _ = 2 * (√(κ * P) * √(κ * Q)) + κ * Q := by rw [← k4]; ring
    _ ≤ 2 * (N * √(κ * C)) + κ * C := by
        have := mul_le_mul k2 k3 (Real.sqrt_nonneg _) hN
        have := mul_le_mul_of_nonneg_left h2 hκ
        linarith
    _ = 2 * N * √(κ * C) + κ * C := by ring

end Remainder

/-! ## The identities (4.1) and (4.2) -/

section Rows

variable {d : ℕ}

theorem plancherel_le_supNorm {F : ℝ → ℂ} (hF : Continuous F) (hc : HasCompactSupport F)
    (u : ℝ) : ‖F u‖ ≤ supNorm F := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hF
  exact le_ciSup (f := fun u => ‖F u‖) ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩ u

theorem plancherel_supNorm_nonneg (F : ℝ → ℂ) : 0 ≤ supNorm F :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem plancherel_band_subset {e₂ : ℝ} (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) {E : ℝ}
    (hE : E ∈ band d e₂) : |E| ≤ 2 * d + 2 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨h1, h2⟩ := he₂
  unfold band at hE
  split_ifs at hE with h
  · obtain ⟨a, b⟩ := hE
    subst h
    rw [abs_le]
    push_cast
    constructor <;> linarith
  · obtain ⟨a, b⟩ := hE
    rw [abs_le]
    constructor <;> linarith

/-- `∑ₓ f(x) |ψ(x)|² = ⟨ψ, f ψ⟩`. -/
theorem plancherel_tsum_mulOp (f : Site d → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ψ : State d) :
    ∑' x, f x * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, mulOp f hf ψ⟫_ℂ := by
  rw [← (lp.hasSum_inner (𝕜 := ℂ) ψ (mulOp f hf ψ)).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [mulOp_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- For a self-adjoint operator, a unit vector `φ` and a continuously differentiable `F` with compact support,
the square integral of the remainder `b_E` is bounded uniformly in `η > 0`. -/
theorem plancherel_remainder_integral {A : Op d} (hA : IsSelfAdjoint A) {F : ℝ → ℂ} {M : ℝ}
    (hM : ‖A‖ ≤ M - 1) (hFc : ContDiff ℝ 1 F) (hFs : HasCompactSupport F)
    (hF0 : ∀ E, M < |E| → F E = 0) {η : ℝ} (hη : 0 < η) (φ : State d) (hφ : ‖φ‖ = 1)
    (hv : MemLp (fun E : ℝ => resolventOp A (E + η * Complex.I) (filterOp F A φ) -
      F E • resolventOp A (E + η * Complex.I) φ) 2) :
    ∫ E : ℝ, ‖resolventOp A (E + η * Complex.I) (filterOp F A φ) -
      F E • resolventOp A (E + η * Complex.I) φ‖ ^ 2 ≤
        2 * M * supNorm (deriv F) ^ 2 + 2 * supNorm F ^ 2 := by
  have hM0 : 0 ≤ M := by linarith [norm_nonneg A]
  have hre : ∀ u E : ℝ, |u - E| ≤ ‖(u : ℂ) - (E + η * Complex.I)‖ := by
    intro u E
    refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    simp
  have hK := plancherel_supNorm_nonneg (deriv F)
  have hN := plancherel_supNorm_nonneg F
  refine plancherel_integral_bound (hv.integrable_norm_pow (by norm_num)) hM0 ?_ ?_
  · intro E _
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h := plancherel_remainder_le hA hFc.continuous (plancherel_resolvent_im_ne hη E) (F E)
      hM hK (fun u _ => ?_) φ
    · rwa [hφ, mul_one] at h
    · have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := F)
        (C := supNorm (deriv F)) (fun x _ => hFc.differentiable one_ne_zero x)
        (fun x _ => plancherel_le_supNorm (hFc.continuous_deriv le_rfl) hFs.deriv x)
        (Set.mem_univ E) (Set.mem_univ u)
      exact hmv.trans (mul_le_mul_of_nonneg_left (hre u E) hK)
  · intro E hE
    have hpos : 0 < |E| - M + 1 := by linarith
    have hC : 0 ≤ supNorm F * (|E| - M + 1)⁻¹ := by positivity
    have h := plancherel_remainder_le hA hFc.continuous (plancherel_resolvent_im_ne hη E) (F E)
      hM hC (fun u hu => ?_) φ
    · rw [hφ, mul_one] at h
      calc _ ≤ (supNorm F * (|E| - M + 1)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = _ := by rw [mul_pow, inv_pow]
    · rw [hF0 E hE, sub_zero]
      have h1 : |E| - M + 1 ≤ ‖(u : ℂ) - (E + η * Complex.I)‖ := by
        have h2 : |u| ≤ M - 1 := abs_le.2 hu
        have h3 := abs_sub_abs_le_abs_sub E u
        rw [abs_sub_comm] at h3
        linarith [hre u E]
      rw [mul_assoc]
      refine (plancherel_le_supNorm hFc.continuous hFs u).trans
        (le_mul_of_one_le_right hN ?_)
      rwa [← div_eq_inv_mul, one_le_div hpos]

/-- For a self-adjoint operator, a continuous `F` with compact support, `η > 0` and `‖φ‖ = 1`: `(η/π) ∫ ‖F(E)
G(E + iη) φ‖² dE ≤ ‖F‖_∞²`. -/
theorem plancherel_main_integral {A : Op d} (hA : IsSelfAdjoint A) {F : ℝ → ℂ}
    (hFc : Continuous F) (hFs : HasCompactSupport F) {η : ℝ} (hη : 0 < η) (φ : State d)
    (hφ : ‖φ‖ = 1) :
    MemLp (fun E : ℝ => F E • resolventOp A (E + η * Complex.I) φ) 2 ∧
      η / Real.pi * ∫ E : ℝ, ‖F E • resolventOp A (E + η * Complex.I) φ‖ ^ 2 ≤
        supNorm F ^ 2 := by
  have hG := plancherel_memLp_resolvent hA hη φ
  have hle : ∀ E : ℝ, ‖F E • resolventOp A (E + η * Complex.I) φ‖ ≤
      supNorm F * ‖resolventOp A (E + η * Complex.I) φ‖ := fun E => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (plancherel_le_supNorm hFc hFs E) (norm_nonneg _)
  have ha : MemLp (fun E : ℝ => F E • resolventOp A (E + η * Complex.I) φ) 2 :=
    hG.of_le_mul (hFc.aestronglyMeasurable.smul hG.aestronglyMeasurable) (.of_forall hle)
  refine ⟨ha, ?_⟩
  have hκ : 0 ≤ η / Real.pi := by positivity
  calc η / Real.pi * ∫ E : ℝ, ‖F E • resolventOp A (E + η * Complex.I) φ‖ ^ 2
      ≤ η / Real.pi * ∫ E : ℝ, supNorm F ^ 2 * ‖resolventOp A (E + η * Complex.I) φ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (integral_mono (ha.integrable_norm_pow (by norm_num))
          ((hG.integrable_norm_pow (by norm_num)).const_mul _) fun E => ?_) hκ
        have := pow_le_pow_left₀ (norm_nonneg _) (hle E) 2
        rwa [mul_pow] at this
    _ = supNorm F ^ 2 := by
        rw [integral_const_mul, mul_left_comm, plancherel_norm_sq hA hη, hφ, one_pow, mul_one]

/-- The Plancherel identity (4.1) for the Anderson Hamiltonian, every vector `φ` and every bounded
operator `B`. -/
theorem eq_4_1_plancherel_proof (g η : ℝ) (hη : 0 < η) (ω : Disorder d) (φ : State d)
    (B : Op d) :
    2 * (η : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(2 * η * t)) : ℂ) *
        ⟪evol (hamiltonian g ω) t φ, B (evol (hamiltonian g ω) t φ)⟫_ℂ =
      (η / Real.pi : ℂ) * ∫ E : ℝ,
        ⟪resolventOp (hamiltonian g ω) (E + η * Complex.I) φ,
          B (resolventOp (hamiltonian g ω) (E + η * Complex.I) φ)⟫_ℂ :=
  plancherel_identity (hamiltonian_isSelfAdjoint g ω) hη φ B

set_option linter.unusedVariables false in
/-- The filter replacement (4.2), for every multiplier `f` with `|f| ≤ 1`. -/
theorem eq_4_2_filter_replacement_proof (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (hd : 3 ≤ d)
    (F : ℝ → ℂ) (hF : IsFilter d e₂ F) (g η : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) 1) (hη : 0 < η)
    (ω : Disorder d) (f : Site d → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(2 * (η : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(2 * η * t)) : ℂ) *
          ∑' x, f x * ((‖wave g F t ω x‖ ^ 2 : ℝ) : ℂ)) -
        ((η / Real.pi : ℂ) * ∫ E in band d e₂, ((‖F E‖ ^ 2 : ℝ) : ℂ) *
          ∑' x, f x * ((‖green (hamiltonian g ω) (E + η * Complex.I) 0 x‖ ^ 2 : ℝ) : ℂ))‖ ≤
      2 * supNorm F * √((2 * (2 * d + 2) * supNorm (deriv F) ^ 2 + 2 * supNorm F ^ 2) /
          Real.pi * η) +
        (2 * (2 * d + 2) * supNorm (deriv F) ^ 2 + 2 * supNorm F ^ 2) / Real.pi * η := by
  have hA := hamiltonian_isSelfAdjoint g ω
  have hFc : ContDiff ℝ 1 F := hF.smooth.of_le (by exact_mod_cast le_top)
  have hFs := hF.compact
  have hF0 : ∀ E, E ∉ band d e₂ → F E = 0 := fun E hE =>
    image_eq_zero_of_notMem_tsupport fun h => hE (hF.support h)
  have hM : ‖hamiltonian g ω‖ ≤ (2 * (d : ℝ) + 2) - 1 := by
    have h1 := norm_hamiltonian_le g ω
    have h2 : |g| ≤ 1 := by rw [abs_of_pos hg.1]; exact hg.2
    linarith
  have hv := plancherel_memLp_resolvent hA hη (filterOp F (hamiltonian g ω) (delta 0))
  obtain ⟨ha, ha2⟩ := plancherel_main_integral hA hFc.continuous hFs hη (delta 0) (norm_delta 0)
  have hb := plancherel_remainder_integral hA hM hFc hFs
    (fun E hE => hF0 E fun h => absurd (plancherel_band_subset he₂ h) (not_le.2 hE)) hη (delta 0)
    (norm_delta 0) (hv.sub ha)
  have key := plancherel_replace (mulOp f hf) (norm_mulOp_le f hf) hv ha
    (by positivity : 0 ≤ η / Real.pi) (plancherel_supNorm_nonneg F) ha2 hb
  have e1 : (2 * (η : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(2 * η * t)) : ℂ) *
      ∑' x, f x * ((‖wave g F t ω x‖ ^ 2 : ℝ) : ℂ)) = ((η / Real.pi : ℝ) : ℂ) * ∫ E : ℝ,
        ⟪resolventOp (hamiltonian g ω) (E + η * Complex.I)
            (filterOp F (hamiltonian g ω) (delta 0)),
          mulOp f hf (resolventOp (hamiltonian g ω) (E + η * Complex.I)
            (filterOp F (hamiltonian g ω) (delta 0)))⟫_ℂ := by
    simp_rw [plancherel_tsum_mulOp f hf]
    rw [Complex.ofReal_div, ← plancherel_identity hA hη]
    rfl
  have e2 : ((η / Real.pi : ℂ) * ∫ E in band d e₂, ((‖F E‖ ^ 2 : ℝ) : ℂ) *
      ∑' x, f x * ((‖green (hamiltonian g ω) (E + η * Complex.I) 0 x‖ ^ 2 : ℝ) : ℂ)) =
      ((η / Real.pi : ℝ) : ℂ) * ∫ E : ℝ,
        ⟪F E • resolventOp (hamiltonian g ω) (E + η * Complex.I) (delta 0),
          mulOp f hf (F E • resolventOp (hamiltonian g ω) (E + η * Complex.I) (delta 0))⟫_ℂ := by
    rw [Complex.ofReal_div, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1
      refine integral_congr_ae (.of_forall fun E => ?_)
      have h1 : ∀ x, green (hamiltonian g ω) (E + η * Complex.I) 0 x =
          (resolventOp (hamiltonian g ω) (E + η * Complex.I) (delta 0)) x := fun x =>
        green_symm g ω _ (plancherel_resolvent_im_ne hη E) 0 x
      simp only [h1]
      rw [plancherel_tsum_mulOp f hf, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc,
        mul_comm ((starRingEnd ℂ) (F E)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro E hE
      simp [hF0 E hE]
  rw [e1, e2]
  refine key.trans_eq ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm η]

end Rows

end AndersonDiffusion
