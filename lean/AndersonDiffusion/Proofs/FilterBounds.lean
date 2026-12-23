-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Laws
public import AndersonDiffusion.Proofs.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Smooth functions of the Hamiltonian: Lemma 4.1 and the free spectral law

For a test function `F` and a self-adjoint operator `A`, `F(A)` is the Bochner integral
`(2π)⁻¹ ∫ F̂(ξ) exp(iξA) dξ`. With Duhamel's bound this gives, for every bounded `X`,
`‖X F(A) - F(B) X‖ ≤ C_F ‖X A - B X‖`, `C_F = (2π)⁻¹ ∫ |ξ| |F̂(ξ)| dξ`. The case `X = 1` compares
`F(H)` with `F(H₀)`, and the case `A = B = H`, `X = W_k` bounds the commutator `[W_k, F(H)]`.

The free operator `H₀` is the multiplication by the dispersion relation on the momentum cell
(Section 1.1). This is proved for polynomials by induction and extended to continuous functions by
Weierstrass' approximation theorem.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-! ## Algebraic identities -/

theorem filterbounds_algebra_duhamel {R : Type*} [Ring R] [Algebra ℂ R] (U V X A B : R) (c : ℂ) :
    c • (U * B) * X * V + U * X * -(c • (A * V)) = -(c • (U * (X * A - B * X) * V)) := by
  simp only [mul_sub, sub_mul, smul_sub, mul_assoc, smul_mul_assoc, mul_smul_comm, mul_neg]
  abel

theorem filterbounds_algebra_comm_sum {R ι : Type*} [Ring R] (s : Finset ι) (W : R) (S T : ι → R) :
    W * (-∑ j ∈ s, (S j + T j)) - (-∑ j ∈ s, (S j + T j)) * W =
      -∑ j ∈ s, ((W * S j - S j * W) + (W * T j - T j * W)) := by
  rw [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, ← neg_sub', neg_inj,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add, add_mul]
  abel

theorem filterbounds_algebra_comm_perturb {R : Type*} [Ring R] [Algebra ℂ R] (W S V : R) (c : ℂ)
    (h : W * V = V * W) : W * (S + c • V) - (S + c • V) * W = W * S - S * W := by
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h]
  abel

/-! ## Duhamel bounds -/

theorem filterbounds_norm_evol_le {A : Op d} (hA : IsSelfAdjoint A) (t : ℝ) : ‖evol A t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by
    rw [norm_evol_apply hA, one_mul]

/-- Duhamel's bound for an intertwiner: `‖X exp(-itA) - exp(-itB) X‖ ≤ |t| ‖X A - B X‖`. -/
theorem filterbounds_norm_intertwine_evol_le {A B : Op d} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (X : Op d) (t : ℝ) :
    ‖X * evol A t - evol B t * X‖ ≤ |t| * ‖X * A - B * X‖ := by
  have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => evol B (-s) * X * evol A s)
      (-(Complex.I • (evol B (-s) * (X * A - B * X) * evol A s))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => evol B (-s)) (Complex.I • (B * evol B (-s))) s := by
      have h := (hasDerivAt_evol (A := B) (-s)).scomp s (hasDerivAt_neg s)
      exact h.congr_deriv (by simp)
    have hcomm : B * evol B (-s) = evol B (-s) * B := by
      have h := evol_filterOp_comm hB (-s) (fun u => (u : ℂ))
      rw [filterOp_id hB] at h
      exact h.eq.symm
    have h2 := (h1.mul_const X).mul (hasDerivAt_evol (A := A) s)
    refine h2.congr_deriv ?_
    rw [hcomm]
    exact filterbounds_algebra_duhamel _ _ _ _ _ _
  have hbound : ∀ s : ℝ, ‖-(Complex.I • (evol B (-s) * (X * A - B * X) * evol A s))‖ ≤
      ‖X * A - B * X‖ := by
    intro s
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    calc ‖evol B (-s) * (X * A - B * X) * evol A s‖
        ≤ ‖evol B (-s)‖ * ‖X * A - B * X‖ * ‖evol A s‖ := norm_mul₃_le
      _ ≤ 1 * ‖X * A - B * X‖ * 1 := by
          gcongr
          · exact filterbounds_norm_evol_le hB _
          · exact filterbounds_norm_evol_le hA _
      _ = ‖X * A - B * X‖ := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => evol B (-s) * X * evol A s)
    (fun s _ => (hder s).hasDerivWithinAt) (fun s _ => hbound s) convex_univ
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  have hcancel : evol B t * evol B (-t) = 1 := by
    rw [← evol_add, add_neg_cancel, evol_zero]
  have heq : X * evol A t - evol B t * X =
      evol B t * (evol B (-t) * X * evol A t - evol B (-0) * X * evol A 0) := by
    rw [neg_zero, evol_zero, evol_zero, one_mul, mul_one, mul_sub, ← mul_assoc, ← mul_assoc,
      hcancel, one_mul]
  rw [heq]
  calc _ ≤ ‖evol B t‖ * ‖evol B (-t) * X * evol A t - evol B (-0) * X * evol A 0‖ :=
        norm_mul_le _ _
    _ ≤ 1 * (‖X * A - B * X‖ * ‖t - 0‖) :=
        mul_le_mul (filterbounds_norm_evol_le hB _) hmv (norm_nonneg _) zero_le_one
    _ = |t| * ‖X * A - B * X‖ := by rw [sub_zero, Real.norm_eq_abs]; ring

/-- Duhamel's bound `‖exp(-itA) - exp(-itB)‖ ≤ |t| ‖A - B‖`. -/
theorem filterbounds_norm_evol_sub_le {A B : Op d} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (t : ℝ) : ‖evol A t - evol B t‖ ≤ |t| * ‖A - B‖ := by
  simpa using filterbounds_norm_intertwine_evol_le hA hB 1 t

/-- Duhamel's bound for a commutator: `‖[X, exp(-itA)]‖ ≤ |t| ‖[X, A]‖`. -/
theorem filterbounds_norm_comm_evol_le {A : Op d} (hA : IsSelfAdjoint A) (X : Op d) (t : ℝ) :
    ‖comm X (evol A t)‖ ≤ |t| * ‖comm X A‖ :=
  filterbounds_norm_intertwine_evol_le hA hA X t

/-! ## The Fourier transform of a test function -/

/-- The Fourier transform `F̂(ξ) = ∫ F(u) exp(-iξu) du`. -/
noncomputable def filterboundsHat (F : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ u : ℝ, F u * Complex.exp (-(Complex.I * ξ * u))

open scoped FourierTransform in
theorem filterbounds_hat_eq (F : ℝ → ℂ) (ξ : ℝ) :
    filterboundsHat F ξ = 𝓕 F (ξ / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, filterboundsHat]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp

open scoped FourierTransform in
/-- The Fourier transform of a test function, in the standard normalization, as a Schwartz map. -/
theorem filterbounds_exists_schwartz {F : ℝ → ℂ} (hF : IsTestFunction F) :
    ∃ G : SchwartzMap ℝ ℂ, ∀ v, G v = 𝓕 F v :=
  ⟨𝓕 (hF.compact.toSchwartzMap hF.smooth), fun v => by
    rw [SchwartzMap.fourier_coe]; rfl⟩

theorem filterbounds_two_pi_ne : (2 * Real.pi) ≠ 0 := by positivity

theorem filterbounds_continuous_hat {F : ℝ → ℂ} (hF : IsTestFunction F) :
    Continuous (filterboundsHat F) := by
  obtain ⟨G, hG⟩ := filterbounds_exists_schwartz hF
  have h : filterboundsHat F = fun ξ => G (ξ / (2 * Real.pi)) :=
    funext fun ξ => by rw [filterbounds_hat_eq, hG]
  rw [h]
  exact G.continuous.comp (continuous_id.div_const _)

theorem filterbounds_integrable_hat {F : ℝ → ℂ} (hF : IsTestFunction F) :
    Integrable (filterboundsHat F) := by
  obtain ⟨G, hG⟩ := filterbounds_exists_schwartz hF
  have h : filterboundsHat F = fun ξ => G (ξ / (2 * Real.pi)) :=
    funext fun ξ => by rw [filterbounds_hat_eq, hG]
  rw [h]
  exact G.integrable.comp_div filterbounds_two_pi_ne

/-- The integral that defines the weight `C_F` converges. -/
theorem filterbounds_integrable_weight {F : ℝ → ℂ} (hF : IsTestFunction F) :
    Integrable fun ξ : ℝ => |ξ| * ‖filterboundsHat F ξ‖ := by
  obtain ⟨G, hG⟩ := filterbounds_exists_schwartz hF
  have h1 := ((G.integrable_pow_mul volume 1).comp_div filterbounds_two_pi_ne).const_mul
    (2 * Real.pi)
  refine h1.congr (Eventually.of_forall fun ξ => ?_)
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [pow_one, Real.norm_eq_abs, filterbounds_hat_eq, hG, abs_div, abs_of_pos hp]
  field_simp

theorem filterbounds_weight_eq (F : ℝ → ℂ) :
    fourierWeight F = (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, |ξ| * ‖filterboundsHat F ξ‖ := rfl

theorem filterbounds_weight_nonneg (F : ℝ → ℂ) : 0 ≤ fourierWeight F := by
  rw [filterbounds_weight_eq]
  have h : 0 ≤ ∫ ξ : ℝ, |ξ| * ‖filterboundsHat F ξ‖ :=
    integral_nonneg fun ξ => by positivity
  positivity

open scoped FourierTransform in
/-- Fourier inversion: `∫ F̂(ξ) exp(iξu) dξ = 2π F(u)`. -/
theorem filterbounds_inversion {F : ℝ → ℂ} (hF : IsTestFunction F) (u : ℝ) :
    ∫ ξ : ℝ, filterboundsHat F ξ * Complex.exp (Complex.I * ξ * u) = 2 * Real.pi * F u := by
  obtain ⟨G, hG⟩ := filterbounds_exists_schwartz hF
  have hGF : (𝓕 F : ℝ → ℂ) = G := funext fun v => (hG v).symm
  have hint : Integrable F := hF.smooth.continuous.integrable_of_hasCompactSupport hF.compact
  have hinv : 𝓕⁻ (𝓕 F) u = F u :=
    hint.fourierInv_fourier_eq (hGF ▸ G.integrable) hF.smooth.continuous.continuousAt
  rw [Real.fourierInv_eq'] at hinv
  have hscale := Measure.integral_comp_div
    (fun v : ℝ => 𝓕 F v * Complex.exp (Complex.I * (2 * Real.pi * v : ℝ) * u)) (2 * Real.pi)
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hleft : ∫ ξ : ℝ, filterboundsHat F ξ * Complex.exp (Complex.I * ξ * u) =
      ∫ ξ : ℝ, 𝓕 F (ξ / (2 * Real.pi)) *
        Complex.exp (Complex.I * (2 * Real.pi * (ξ / (2 * Real.pi)) : ℝ) * u) := by
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [filterbounds_hat_eq]
    rw [mul_div_cancel₀ _ filterbounds_two_pi_ne]
  rw [hleft, hscale, abs_of_pos hp, ← hinv, Complex.real_smul]
  push_cast
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-! ## The Fourier representation of `F(A)` -/

theorem filterbounds_integrable_hat_evol {F : ℝ → ℂ} (hF : IsTestFunction F) {A : Op d}
    (hA : IsSelfAdjoint A) : Integrable fun ξ : ℝ => filterboundsHat F ξ • evol A (-ξ) := by
  refine (filterbounds_integrable_hat hF).norm.mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact ((filterbounds_continuous_hat hF).smul
      (continuous_evol.comp continuous_neg)).aestronglyMeasurable
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (filterbounds_norm_evol_le hA _)

/-- The Fourier representation `F(A) = (2π)⁻¹ ∫ F̂(ξ) exp(iξA) dξ`. -/
theorem filterbounds_filterOp_eq_integral {F : ℝ → ℂ} (hF : IsTestFunction F) {A : Op d}
    (hA : IsSelfAdjoint A) :
    filterOp F A = ((2 * Real.pi : ℂ)⁻¹) • ∫ ξ : ℝ, filterboundsHat F ξ • evol A (-ξ) := by
  have hterm : ∀ ξ : ℝ, filterboundsHat F ξ • evol A (-ξ) =
      cfc (fun z : ℂ => filterboundsHat F ξ * Complex.exp (Complex.I * ξ * (z.re : ℂ))) A := by
    intro ξ
    have h := filterOp_const_mul hA (filterboundsHat F ξ)
      (F := fun u : ℝ => Complex.exp (Complex.I * ξ * u)) (by fun_prop)
    rw [evol_eq_filterOp hA]
    have h2 : (fun u : ℝ => Complex.exp (-(Complex.I * ((-ξ : ℝ) : ℂ) * u))) =
        fun u : ℝ => Complex.exp (Complex.I * ξ * u) := by
      funext u; push_cast; ring_nf
    rw [h2, ← h]
    rfl
  have hswap := cfc_integral (μ := (volume : Measure ℝ))
    (fun (ξ : ℝ) (z : ℂ) => filterboundsHat F ξ * Complex.exp (Complex.I * ξ * (z.re : ℂ)))
    (fun ξ => ‖filterboundsHat F ξ‖) A
    (by
      have hc := filterbounds_continuous_hat hF
      refine Continuous.continuousOn ?_
      simp only [Function.uncurry_def]
      fun_prop)
    (Eventually.of_forall fun ξ z _ => by
      rw [norm_mul, show Complex.I * (ξ : ℂ) * (z.re : ℂ) = ((ξ * z.re : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
    (filterbounds_integrable_hat hF).norm.2 hA.isStarNormal
  simp_rw [hterm]
  rw [← hswap]
  have h3 : (fun z : ℂ => ∫ ξ : ℝ, filterboundsHat F ξ * Complex.exp (Complex.I * ξ * (z.re : ℂ))) =
      fun z : ℂ => 2 * Real.pi * F z.re := funext fun z => filterbounds_inversion hF z.re
  rw [h3]
  have h4 := filterOp_const_mul hA (2 * Real.pi : ℂ) hF.smooth.continuous
  have h5 : cfc (fun z : ℂ => 2 * (Real.pi : ℂ) * F z.re) A = (2 * Real.pi : ℂ) • filterOp F A := h4
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast filterbounds_two_pi_ne
  rw [h5, smul_smul, inv_mul_cancel₀ hpi, one_smul]

/-- For a test function `F`, self-adjoint `A`, `B` and bounded `X`:
`‖X F(A) - F(B) X‖ ≤ C_F ‖X A - B X‖`. -/
theorem filterbounds_norm_intertwine_filterOp_le {F : ℝ → ℂ} (hF : IsTestFunction F) {A B : Op d}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (X : Op d) :
    ‖X * filterOp F A - filterOp F B * X‖ ≤ fourierWeight F * ‖X * A - B * X‖ := by
  have hiA := filterbounds_integrable_hat_evol hF hA
  have hiB := filterbounds_integrable_hat_evol hF hB
  have : IsScalarTower ℝ (Op d) (Op d) := ⟨fun _ _ _ => rfl⟩
  have : SMulCommClass ℝ (Op d) (Op d) :=
    ⟨fun r S T => ContinuousLinearMap.ext fun ψ => (S.map_smul_of_tower r (T ψ)).symm⟩
  have heq : X * filterOp F A - filterOp F B * X = ((2 * Real.pi : ℂ)⁻¹) •
      ∫ ξ : ℝ, filterboundsHat F ξ • (X * evol A (-ξ) - evol B (-ξ) * X) := by
    have hkey : ∫ ξ : ℝ, filterboundsHat F ξ • (X * evol A (-ξ) - evol B (-ξ) * X) =
        X * (∫ ξ : ℝ, filterboundsHat F ξ • evol A (-ξ)) -
          (∫ ξ : ℝ, filterboundsHat F ξ • evol B (-ξ)) * X := by
      rw [← integral_const_mul_of_integrable hiA, ← integral_mul_const_of_integrable hiB,
        ← integral_sub (hiA.const_mul X) (hiB.mul_const X)]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [hkey, filterbounds_filterOp_eq_integral hF hA, filterbounds_filterOp_eq_integral hF hB,
      mul_smul_comm, smul_mul_assoc]
    exact (smul_sub _ _ _).symm
  have hbound : ‖∫ ξ : ℝ, filterboundsHat F ξ • (X * evol A (-ξ) - evol B (-ξ) * X)‖ ≤
      ∫ ξ : ℝ, (|ξ| * ‖filterboundsHat F ξ‖) * ‖X * A - B * X‖ := by
    refine norm_integral_le_of_norm_le ((filterbounds_integrable_weight hF).mul_const _)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_smul]
    have h := filterbounds_norm_intertwine_evol_le hA hB X (-ξ)
    rw [abs_neg] at h
    calc ‖filterboundsHat F ξ‖ * ‖X * evol A (-ξ) - evol B (-ξ) * X‖
        ≤ ‖filterboundsHat F ξ‖ * (|ξ| * ‖X * A - B * X‖) :=
          mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn : ‖((2 * Real.pi : ℂ)⁻¹)‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  rw [heq, norm_smul, hn, filterbounds_weight_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hbound.trans_eq ?_) (by positivity)
  exact integral_mul_const _ _

/-- `‖F(A) - F(B)‖ ≤ C_F ‖A - B‖`. -/
theorem filterbounds_norm_filterOp_sub_le {F : ℝ → ℂ} (hF : IsTestFunction F) {A B : Op d}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    ‖filterOp F A - filterOp F B‖ ≤ fourierWeight F * ‖A - B‖ := by
  simpa using filterbounds_norm_intertwine_filterOp_le hF hA hB 1

/-- `‖[X, F(A)]‖ ≤ C_F ‖[X, A]‖`. -/
theorem filterbounds_norm_comm_filterOp_le {F : ℝ → ℂ} (hF : IsTestFunction F) {A : Op d}
    (hA : IsSelfAdjoint A) (X : Op d) :
    ‖comm X (filterOp F A)‖ ≤ fourierWeight F * ‖comm X A‖ :=
  filterbounds_norm_intertwine_filterOp_le hF hA hA X

/-- The bound `‖F(H) - F(H₀)‖ ≤ C_F g`, for a test function `F` and `g > 0`. -/
theorem lemma_4_1_1_operator_proof (F : ℝ → ℂ) (hF : IsTestFunction F)
    (g : ℝ) (hg : 0 < g) (ω : Disorder d) :
    ‖filterOp F (hamiltonian g ω) - filterOp F (freeH d)‖ ≤ fourierWeight F * g := by
  refine (filterbounds_norm_filterOp_sub_le hF (hamiltonian_isSelfAdjoint g ω)
    freeH_isSelfAdjoint).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (filterbounds_weight_nonneg F)
  simpa [abs_of_pos hg] using norm_hamiltonian_sub_freeH_le g ω

/-! ## The commutator of the Hamiltonian with a spatial phase -/

theorem filterbounds_dotSite_sub (k : Vec d) (x y : Site d) :
    dotSite k (x - y) = dotSite k x - dotSite k y := by
  simp [dotSite, mul_sub, Finset.sum_sub_distrib]

theorem filterbounds_dotSite_neg (k : Vec d) (y : Site d) : dotSite k (-y) = -dotSite k y := by
  simp [dotSite]

theorem filterbounds_dotSite_unitSite (k : Vec d) (j : Fin d) : dotSite k (unitSite j) = k j := by
  simp [dotSite, unitSite, Pi.single_apply]

theorem filterbounds_comm_phase_shift (k : Vec d) (y : Site d) :
    comm (phaseOp k) (shiftOp y) =
      (1 - Complex.exp (Complex.I * ((-dotSite k y : ℝ) : ℂ))) • (phaseOp k * shiftOp y) := by
  refine ContinuousLinearMap.ext fun ψ => lp.ext (funext fun x => ?_)
  change Complex.exp (Complex.I * (dotSite k x : ℂ)) * ψ (x - y) -
      Complex.exp (Complex.I * (dotSite k (x - y) : ℂ)) * ψ (x - y) =
    (1 - Complex.exp (Complex.I * ((-dotSite k y : ℝ) : ℂ))) *
      (Complex.exp (Complex.I * (dotSite k x : ℂ)) * ψ (x - y))
  have h : Complex.exp (Complex.I * (dotSite k (x - y) : ℂ)) =
      Complex.exp (Complex.I * ((-dotSite k y : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (dotSite k x : ℂ)) := by
    rw [← Complex.exp_add, filterbounds_dotSite_sub]
    congr 1
    push_cast
    ring
  rw [h]
  ring

theorem filterbounds_norm_phaseOp_le (k : Vec d) : ‖phaseOp k‖ ≤ 1 :=
  norm_mulOp_le _ _

theorem filterbounds_norm_comm_phase_shift_le (k : Vec d) (y : Site d) :
    ‖comm (phaseOp k) (shiftOp y)‖ ≤ |dotSite k y| := by
  rw [filterbounds_comm_phase_shift, norm_smul]
  have h1 : ‖1 - Complex.exp (Complex.I * ((-dotSite k y : ℝ) : ℂ))‖ ≤ |dotSite k y| := by
    rw [norm_sub_rev]
    simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := -dotSite k y)
  have h2 : ‖phaseOp k * shiftOp y‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul (filterbounds_norm_phaseOp_le k) (norm_shiftOp_le y)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  calc _ ≤ |dotSite k y| * 1 := mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)
    _ = _ := mul_one _

theorem filterbounds_comm_phase_potential (k : Vec d) (ω : Disorder d) :
    comm (phaseOp k) (potentialOp ω) = 0 := by
  refine ContinuousLinearMap.ext fun ψ => lp.ext (funext fun x => ?_)
  change Complex.exp (Complex.I * (dotSite k x : ℂ)) * (((ω x : ℝ) : ℂ) * ψ x) -
    ((ω x : ℝ) : ℂ) * (Complex.exp (Complex.I * (dotSite k x : ℂ)) * ψ x) = 0
  ring

theorem filterbounds_comm_phase_hamiltonian (g : ℝ) (ω : Disorder d) (k : Vec d) :
    comm (phaseOp k) (hamiltonian g ω) =
      -∑ j : Fin d, (comm (phaseOp k) (shiftOp (-unitSite j)) +
        comm (phaseOp k) (shiftOp (unitSite j))) := by
  have h0 : phaseOp k * potentialOp ω = potentialOp ω * phaseOp k :=
    sub_eq_zero.1 (filterbounds_comm_phase_potential k ω)
  exact (filterbounds_algebra_comm_perturb _ _ _ _ h0).trans
    (filterbounds_algebra_comm_sum _ _ _ _)

theorem filterbounds_sum_abs_le (k : Vec d) : ∑ j, |k j| ≤ √d * ‖k‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := fun j => |k j|)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.real_norm_sq_eq]
  simpa using h

/-- The bound `‖[W_k, H]‖ ≤ 2√d |k|`. -/
theorem filterbounds_norm_comm_phase_hamiltonian_le (g : ℝ) (ω : Disorder d) (k : Vec d) :
    ‖comm (phaseOp k) (hamiltonian g ω)‖ ≤ 2 * √d * ‖k‖ := by
  rw [filterbounds_comm_phase_hamiltonian, norm_neg]
  calc _ ≤ ∑ j : Fin d, (|k j| + |k j|) := by
        refine norm_sum_le_of_le _ fun j _ => (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · simpa [filterbounds_dotSite_neg, filterbounds_dotSite_unitSite] using
            filterbounds_norm_comm_phase_shift_le k (-unitSite j)
        · simpa [filterbounds_dotSite_unitSite] using
            filterbounds_norm_comm_phase_shift_le k (unitSite j)
    _ = 2 * ∑ j, |k j| := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 2 * (√d * ‖k‖) := by gcongr; exact filterbounds_sum_abs_le k
    _ = _ := by ring

/-- The bound `‖[W_k, exp(-itH)]‖ ≤ 2√d |k| |t|`. -/
theorem filterbounds_norm_comm_phase_evol_le (g : ℝ) (ω : Disorder d) (k : Vec d) (t : ℝ) :
    ‖comm (phaseOp k) (evol (hamiltonian g ω) t)‖ ≤ 2 * √d * ‖k‖ * |t| := by
  refine (filterbounds_norm_comm_evol_le (hamiltonian_isSelfAdjoint g ω) _ t).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (filterbounds_norm_comm_phase_hamiltonian_le g ω k)
    (abs_nonneg _)

/-- The commutator bound `‖[W_k, F(H)]‖ ≤ 2√d C_F |k|`. -/
theorem lemma_4_1_2_proof (F : ℝ → ℂ) (hF : IsTestFunction F)
    (g : ℝ) (ω : Disorder d) (k : Vec d) :
    ‖comm (phaseOp k) (filterOp F (hamiltonian g ω))‖ ≤ 2 * √d * fourierWeight F * ‖k‖ := by
  refine (filterbounds_norm_comm_filterOp_le hF (hamiltonian_isSelfAdjoint g ω) _).trans ?_
  calc _ ≤ fourierWeight F * (2 * √d * ‖k‖) :=
        mul_le_mul_of_nonneg_left (filterbounds_norm_comm_phase_hamiltonian_le g ω k)
          (filterbounds_weight_nonneg F)
    _ = _ := by ring

/-! ## The momentum cell -/

/-- The normalized Lebesgue measure on `[-π,π)`. -/
noncomputable def filterboundsCell : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ico (-Real.pi) Real.pi)

instance filterboundsCell_isProbabilityMeasure : IsProbabilityMeasure filterboundsCell := by
  constructor
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [filterboundsCell, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), sub_neg_eq_add, ← two_mul,
    inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one]

theorem filterbounds_momentum_eq : momentum d = Measure.pi fun _ : Fin d => filterboundsCell := rfl

theorem filterbounds_isProbabilityMeasure_momentum : IsProbabilityMeasure (momentum d) := by
  rw [filterbounds_momentum_eq]; infer_instance

theorem filterbounds_integral_cell (n : ℤ) :
    ∫ s, Complex.exp (Complex.I * ((s * (n : ℝ) : ℝ) : ℂ)) ∂filterboundsCell =
      if n = 0 then 1 else 0 := by
  split_ifs with hn
  · simp [hn]
  · rw [filterboundsCell, integral_smul_measure, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hc : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn)
    have h1 : ∀ s : ℝ, Complex.exp (Complex.I * ((s * (n : ℝ) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (n : ℂ) * s) := by
      intro s; congr 1; push_cast; ring
    simp_rw [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℝ)) =
        Complex.exp (Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n, by push_cast; ring⟩
    rw [h2, sub_self, zero_div, smul_zero]

/-- The character `q ↦ exp(i q·x)`. -/
noncomputable def filterboundsChar (x : Site d) (q : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * (∑ j, q j * (x j : ℝ) : ℝ))

theorem filterbounds_char_add (x y : Site d) (q : Fin d → ℝ) :
    filterboundsChar (x + y) q = filterboundsChar x q * filterboundsChar y q := by
  rw [filterboundsChar, filterboundsChar, filterboundsChar, ← Complex.exp_add, ← mul_add,
    ← Complex.ofReal_add, ← Finset.sum_add_distrib]
  congr 3
  exact Finset.sum_congr rfl fun j _ => by simp [mul_add]

theorem filterbounds_char_unitSite (j : Fin d) (q : Fin d → ℝ) :
    filterboundsChar (unitSite j) q = Complex.exp (q j * Complex.I) := by
  simp [filterboundsChar, unitSite, Pi.single_apply, mul_comm]

theorem filterbounds_char_neg_unitSite (j : Fin d) (q : Fin d → ℝ) :
    filterboundsChar (-unitSite j) q = Complex.exp (-(q j : ℂ) * Complex.I) := by
  simp [filterboundsChar, unitSite, Pi.single_apply, mul_comm]

theorem filterbounds_norm_char (x : Site d) (q : Fin d → ℝ) : ‖filterboundsChar x q‖ = 1 := by
  rw [filterboundsChar, mul_comm, Complex.norm_exp_ofReal_mul_I]

@[fun_prop]
theorem filterbounds_continuous_char (x : Site d) : Continuous (filterboundsChar x) := by
  unfold filterboundsChar; fun_prop

@[fun_prop]
theorem filterbounds_continuous_dispersion :
    Continuous (dispersion : (Fin d → ℝ) → ℝ) := by
  unfold dispersion; fun_prop

/-- The characters are orthonormal on the momentum cell. -/
theorem filterbounds_integral_char (x : Site d) :
    ∫ q, filterboundsChar x q ∂momentum d = if x = 0 then 1 else 0 := by
  have h1 : ∀ q : Fin d → ℝ, filterboundsChar x q =
      ∏ j, Complex.exp (Complex.I * ((q j * (x j : ℝ) : ℝ) : ℂ)) := by
    intro q
    rw [filterboundsChar, ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]
  simp_rw [h1]
  rw [filterbounds_momentum_eq, integral_fintype_prod_eq_prod
    (f := fun j (s : ℝ) => Complex.exp (Complex.I * ((s * (x j : ℝ) : ℝ) : ℂ)))]
  simp_rw [filterbounds_integral_cell]
  rw [Finset.prod_ite_zero]
  simp [funext_iff]

theorem filterbounds_abs_dispersion_le (q : Fin d → ℝ) : |dispersion q| ≤ 2 * d := by
  rw [dispersion, abs_mul]
  have h : |∑ j, Real.cos (q j)| ≤ d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
      _ = d := by simp
  calc _ ≤ |(-2 : ℝ)| * d := by gcongr
    _ = _ := by norm_num

theorem filterbounds_dispersion_mem (q : Fin d → ℝ) :
    dispersion q ∈ Set.Icc (-(2 * d : ℝ)) (2 * d) :=
  abs_le.1 (filterbounds_abs_dispersion_le q)

theorem filterbounds_dispersion_eq (q : Fin d → ℝ) :
    (dispersion q : ℂ) =
      -∑ j, (filterboundsChar (unitSite j) q + filterboundsChar (-unitSite j) q) := by
  simp only [filterbounds_char_unitSite, filterbounds_char_neg_unitSite, ← Complex.two_cos]
  rw [dispersion, ← Finset.mul_sum]
  push_cast
  ring

/-! ## The spectral law of the free operator -/

theorem filterbounds_integrable_momentum {f : ℝ → ℂ} (hf : Continuous f) (x : Site d) :
    Integrable (fun q => filterboundsChar x q * f (dispersion q)) (momentum d) := by
  have := filterbounds_isProbabilityMeasure_momentum (d := d)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(2 * d : ℝ)) (b := 2 * d)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.of_bound (by fun_prop) C (Eventually.of_forall fun q => ?_)
  rw [norm_mul, filterbounds_norm_char, one_mul]
  exact hC _ (filterbounds_dispersion_mem q)

/-- The spectral formula for a function `f`. -/
def FilterboundsSpectral (d : ℕ) (f : ℝ → ℂ) : Prop :=
  ∀ x : Site d, (filterOp f (freeH d) (delta 0)) x =
    ∫ q, filterboundsChar x q * f (dispersion q) ∂momentum d

theorem filterbounds_spectral_one : FilterboundsSpectral d fun _ => 1 := by
  intro x
  rw [filterOp_one freeH_isSelfAdjoint]
  simp only [mul_one, filterbounds_integral_char]
  exact delta_apply 0 x

theorem filterbounds_spectral_add {f h : ℝ → ℂ} (hf : Continuous f) (hh : Continuous h)
    (hSf : FilterboundsSpectral d f) (hSh : FilterboundsSpectral d h) :
    FilterboundsSpectral d fun u => f u + h u := by
  intro x
  rw [filterOp_add freeH_isSelfAdjoint hf hh]
  simp only [mul_add]
  rw [integral_add (filterbounds_integrable_momentum hf x) (filterbounds_integrable_momentum hh x),
    ← hSf x, ← hSh x]
  rfl

theorem filterbounds_spectral_const_mul (c : ℂ) {f : ℝ → ℂ} (hf : Continuous f)
    (hSf : FilterboundsSpectral d f) : FilterboundsSpectral d fun u => c * f u := by
  intro x
  rw [filterOp_const_mul freeH_isSelfAdjoint c hf]
  simp only [mul_left_comm _ c]
  rw [integral_const_mul, ← hSf x]
  rfl

theorem filterbounds_spectral_id_mul {f : ℝ → ℂ} (hf : Continuous f)
    (hSf : FilterboundsSpectral d f) : FilterboundsSpectral d fun u => (u : ℂ) * f u := by
  intro x
  rw [filterOp_mul freeH_isSelfAdjoint Complex.continuous_ofReal hf,
    filterOp_id freeH_isSelfAdjoint]
  change (freeH d (filterOp f (freeH d) (delta 0))) x = _
  rw [freeH_apply]
  simp only [hSf _]
  have h1 : ∀ j : Fin d, (∫ q, filterboundsChar (x + unitSite j) q * f (dispersion q) ∂momentum d) +
      ∫ q, filterboundsChar (x - unitSite j) q * f (dispersion q) ∂momentum d =
      ∫ q, (filterboundsChar (x + unitSite j) q * f (dispersion q) +
        filterboundsChar (x - unitSite j) q * f (dispersion q)) ∂momentum d := fun j =>
    (integral_add (filterbounds_integrable_momentum hf _)
      (filterbounds_integrable_momentum hf _)).symm
  have h2 : ∑ j : Fin d, ∫ q, (filterboundsChar (x + unitSite j) q * f (dispersion q) +
        filterboundsChar (x - unitSite j) q * f (dispersion q)) ∂momentum d =
      ∫ q, ∑ j : Fin d, (filterboundsChar (x + unitSite j) q * f (dispersion q) +
        filterboundsChar (x - unitSite j) q * f (dispersion q)) ∂momentum d :=
    (integral_finsetSum _ fun j _ => (filterbounds_integrable_momentum hf _).add
      (filterbounds_integrable_momentum hf _)).symm
  simp_rw [h1]
  rw [h2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [filterbounds_dispersion_eq, sub_eq_add_neg, filterbounds_char_add, neg_mul, mul_neg,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem filterbounds_spectral_pow (n : ℕ) : FilterboundsSpectral d fun u => (u : ℂ) ^ n := by
  induction n with
  | zero => simpa using filterbounds_spectral_one
  | succ n ih =>
    have h := filterbounds_spectral_id_mul (by fun_prop) ih
    simpa only [pow_succ'] using h

theorem filterbounds_spectral_polynomial (p : Polynomial ℝ) :
    FilterboundsSpectral d fun u => ((p.eval u : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simpa only [Polynomial.eval_add, Complex.ofReal_add] using
      filterbounds_spectral_add (by fun_prop) (by fun_prop) hp hr
  | monomial n a =>
    simpa only [Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow] using
      filterbounds_spectral_const_mul (a : ℂ) (by fun_prop) (filterbounds_spectral_pow (d := d) n)

theorem filterbounds_norm_filter_free_apply_le {f : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u ∈ Set.Icc (-(2 * d : ℝ)) (2 * d), ‖f u‖ ≤ C) (x : Site d) :
    ‖(filterOp f (freeH d) (delta 0)) x‖ ≤ C := by
  refine (norm_apply_le _ x).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  rw [norm_delta, mul_one]
  exact norm_filterOp_le freeH_isSelfAdjoint f norm_freeH_le hC h

theorem filterbounds_norm_integral_free_le {f : ℝ → ℂ} {C : ℝ}
    (h : ∀ u ∈ Set.Icc (-(2 * d : ℝ)) (2 * d), ‖f u‖ ≤ C) (x : Site d) :
    ‖∫ q, filterboundsChar x q * f (dispersion q) ∂momentum d‖ ≤ C := by
  have := filterbounds_isProbabilityMeasure_momentum (d := d)
  refine (norm_integral_le_of_norm_le_const (C := C) (Eventually.of_forall fun q => ?_)).trans ?_
  · rw [norm_mul, filterbounds_norm_char, one_mul]
    exact h _ (filterbounds_dispersion_mem q)
  · simp

theorem filterbounds_spectral_real {f : ℝ → ℝ} (hf : Continuous f) :
    FilterboundsSpectral d fun u => (f u : ℂ) := by
  intro x
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-(2 * d : ℝ)) (2 * d) f
    hf.continuousOn (ε / 2) (by positivity)
  have hpc : Continuous fun u : ℝ => ((p.eval u : ℝ) : ℂ) := by fun_prop
  have hfc : Continuous fun u : ℝ => (f u : ℂ) := by fun_prop
  have hsmall : ∀ u ∈ Set.Icc (-(2 * d : ℝ)) (2 * d), ‖(f u : ℂ) - ((p.eval u : ℝ) : ℂ)‖ ≤ ε / 2 := by
    intro u hu
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact (hp u hu).le
  have h1 := filterbounds_norm_filter_free_apply_le (d := d) (by positivity) hsmall x
  have h2 := filterbounds_norm_integral_free_le (d := d) hsmall x
  have h3 := filterbounds_spectral_polynomial (d := d) p x
  rw [filterOp_sub freeH_isSelfAdjoint hfc hpc] at h1
  have h1' : ‖(filterOp (fun u => (f u : ℂ)) (freeH d) (delta 0)) x -
      (filterOp (fun u => ((p.eval u : ℝ) : ℂ)) (freeH d) (delta 0)) x‖ ≤ ε / 2 := h1
  simp only [mul_sub] at h2
  rw [integral_sub (filterbounds_integrable_momentum hfc x)
    (filterbounds_integrable_momentum hpc x), ← h3] at h2
  rw [dist_eq_norm]
  calc _ = ‖((filterOp (fun u => (f u : ℂ)) (freeH d) (delta 0)) x -
          (filterOp (fun u => ((p.eval u : ℝ) : ℂ)) (freeH d) (delta 0)) x) -
        ((∫ q, filterboundsChar x q * (f (dispersion q) : ℂ) ∂momentum d) -
          (filterOp (fun u => ((p.eval u : ℝ) : ℂ)) (freeH d) (delta 0)) x)‖ := by
        congr 1; ring
    _ ≤ ε / 2 + ε / 2 := (norm_sub_le _ _).trans (add_le_add h1' h2)
    _ = ε := by ring

/-- The free operator is the multiplication by the dispersion relation on the momentum cell. -/
theorem free_spectral_proof (f : ℝ → ℂ) (hf : Continuous f) (x : Site d) :
    (filterOp f (freeH d) (delta 0)) x =
      ∫ q, Complex.exp (Complex.I * (∑ j, q j * (x j : ℝ) : ℝ)) * f (dispersion q) ∂momentum d := by
  have hre : Continuous fun u => ((f u).re : ℂ) := by fun_prop
  have him : Continuous fun u => ((f u).im : ℂ) := by fun_prop
  have h : FilterboundsSpectral d fun u => ((f u).re : ℂ) + Complex.I * ((f u).im : ℂ) :=
    filterbounds_spectral_add hre (by fun_prop)
      (filterbounds_spectral_real (d := d) (Complex.continuous_re.comp hf))
      (filterbounds_spectral_const_mul Complex.I him
        (filterbounds_spectral_real (d := d) (Complex.continuous_im.comp hf)))
  have hfe : (fun u => ((f u).re : ℂ) + Complex.I * ((f u).im : ℂ)) = f := by
    funext u
    rw [mul_comm]
    exact Complex.re_add_im (f u)
  rw [hfe] at h
  exact h x

/-! ## The mass bound -/

/-- `‖f(H₀) e₀‖² = ∫ |f(a(q))|² dq/(2π)ᵈ`. -/
theorem filterbounds_free_mass {f : ℝ → ℂ} (hf : Continuous f) :
    ‖filterOp f (freeH d) (delta 0)‖ ^ 2 = ∫ q, ‖f (dispersion q)‖ ^ 2 ∂momentum d := by
  have hcf : Continuous fun u => (starRingEnd ℂ) (f u) := Complex.continuous_conj.comp hf
  have h1 : ((‖filterOp f (freeH d) (delta 0)‖ ^ 2 : ℝ) : ℂ) =
      (filterOp (fun u => (starRingEnd ℂ) (f u) * f u) (freeH d) (delta 0)) 0 := by
    rw [filterOp_mul (F := fun u => (starRingEnd ℂ) (f u)) (G := f) freeH_isSelfAdjoint hcf hf,
      ← star_filterOp freeH_isSelfAdjoint,
      ← inner_delta_left, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h3 := h1.trans (free_spectral_proof (d := d) (fun u => (starRingEnd ℂ) (f u) * f u)
    (hcf.mul hf) 0)
  have h2 : ∀ q : Fin d → ℝ, Complex.exp (Complex.I *
      (∑ j, q j * (((0 : Site d) j : ℤ) : ℝ) : ℝ)) * ((starRingEnd ℂ) (f (dispersion q)) *
        f (dispersion q)) = ((‖f (dispersion q)‖ ^ 2 : ℝ) : ℂ) := by
    intro q
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp
  simp_rw [h2] at h3
  rw [integral_complex_ofReal] at h3
  exact_mod_cast h3

theorem filterbounds_norm_le_supNorm {F : ℝ → ℂ} (hF : IsTestFunction F) (u : ℝ) :
    ‖F u‖ ≤ supNorm F := by
  obtain ⟨C, hC⟩ := hF.compact.exists_bound_of_continuous hF.smooth.continuous
  exact le_ciSup (f := fun u => ‖F u‖) ⟨C, by rintro _ ⟨u, rfl⟩; exact hC u⟩ u

theorem filterbounds_norm_filterOp_le_supNorm {F : ℝ → ℂ} (hF : IsTestFunction F) {A : Op d}
    (hA : IsSelfAdjoint A) : ‖filterOp F A‖ ≤ supNorm F :=
  norm_filterOp_le hA F le_rfl ((norm_nonneg _).trans (filterbounds_norm_le_supNorm hF 0))
    fun u _ => filterbounds_norm_le_supNorm hF u

/-- The bound `|‖F(H) e₀‖² - ∫ |F(a(q))|² dq/(2π)ᵈ| ≤ 2 ‖F‖_∞ C_F g + C_F² g²`, for a test function `F` and `g
> 0`. -/
theorem lemma_4_1_1_mass_proof (F : ℝ → ℂ) (hF : IsTestFunction F)
    (g : ℝ) (hg : 0 < g) (ω : Disorder d) :
    |‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 - ∫ q, ‖F (dispersion q)‖ ^ 2 ∂momentum d| ≤
      2 * supNorm F * fourierWeight F * g + fourierWeight F ^ 2 * g ^ 2 := by
  rw [← filterbounds_free_mass hF.smooth.continuous]
  set a := ‖filterOp F (hamiltonian g ω) (delta 0)‖
  set b := ‖filterOp F (freeH d) (delta 0)‖
  have hab : |a - b| ≤ fourierWeight F * g := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_delta, mul_one]
    exact lemma_4_1_1_operator_proof F hF g hg ω
  have hb : b ≤ supNorm F := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_delta, mul_one]
    exact filterbounds_norm_filterOp_le_supNorm hF freeH_isSelfAdjoint
  have hb0 : 0 ≤ b := norm_nonneg _
  have ha0 : 0 ≤ a := norm_nonneg _
  have hε : 0 ≤ fourierWeight F * g := mul_nonneg (filterbounds_weight_nonneg F) hg.le
  have hsum : a + b ≤ 2 * supNorm F + fourierWeight F * g := by
    have := (abs_le.1 hab).2
    linarith
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0)]
  calc (a + b) * |a - b| ≤ (2 * supNorm F + fourierWeight F * g) * (fourierWeight F * g) :=
        mul_le_mul hsum hab (abs_nonneg _) ((add_nonneg ha0 hb0).trans hsum)
    _ = _ := by ring

end AndersonDiffusion
