-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Laws
public import AndersonDiffusion.Proofs.Basic
public import AndersonDiffusion.Proofs.Trace
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Second and fourth moments of the wavepackets, and Theorem 1.2(3), the zero Drude weight

The coordinate `x_l` is replaced by its truncations `max (-n) (min n x_l)`, whose multiplication
operators are bounded. The commutators of these operators with the Hamiltonian are hopping
operators of norm at most two, uniformly in the truncation. Differentiation along the evolution
gives the first two moments of `exp(-itH) φ`, and the Fourier integral of the filter transfers them
to `φ = F(H) e₀`.

The limit that Section 7 obtains from (7.2) follows from
`x_l U_t φ = U_t (x_l φ + ∫₀ᵗ U_{-s} v_l U_s φ ds)`: the averaged square of the time integral is a
double integral of traces, and each of the traces is an integral of the current--current spectral
measure.

The diagonal mass vanishes, which is (1.11), because a positive ballistic limit would force a fixed
fraction of the averaged mass to stay outside every diffusive ball.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-! ## Truncated coordinates and hopping operators -/

/-- The truncated coordinate `max (-n) (min n x_l)`. -/
noncomputable def drudeClip (l : Fin d) (n : ℕ) (x : Site d) : ℝ :=
  max (-(n : ℝ)) (min (n : ℝ) (x l : ℝ))

theorem drude_clip_abs_le (l : Fin d) (n : ℕ) (x : Site d) : |drudeClip l n x| ≤ n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem drude_clip_zero (l : Fin d) (n : ℕ) : drudeClip l n (0 : Site d) = 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp [drudeClip]

theorem drude_clip_eq (l : Fin d) (n : ℕ) (x : Site d) (h : |(x l : ℝ)| ≤ n) :
    drudeClip l n x = x l := by
  have h' := abs_le.1 h
  rw [drudeClip, min_eq_right h'.2, max_eq_right h'.1]

theorem drude_clip_lipschitz (l : Fin d) (n : ℕ) (x y : Site d) (h : |(x l : ℝ) - y l| ≤ 1) :
    |drudeClip l n x - drudeClip l n y| ≤ 1 := by
  refine le_trans ?_ h
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero]
  exact max_le (abs_nonneg _) le_rfl

theorem drude_clip_eventually (l : Fin d) (x : Site d) :
    ∀ᶠ n : ℕ in atTop, drudeClip l n x = x l := by
  obtain ⟨N, hN⟩ := exists_nat_ge |(x l : ℝ)|
  filter_upwards [eventually_ge_atTop N] with n hn
  exact drude_clip_eq l n x (hN.trans (by exact_mod_cast hn))

theorem drude_unit_same (l : Fin d) : (unitSite l : Site d) l = 1 := by simp [unitSite]

theorem drude_unit_ne {l j : Fin d} (h : j ≠ l) : (unitSite j : Site d) l = 0 := by
  simp [unitSite, h.symm]

/-- The forward difference of the truncated coordinate. -/
noncomputable def drudeUp (l : Fin d) (n : ℕ) (x : Site d) : ℝ :=
  drudeClip l n (x + unitSite l) - drudeClip l n x

/-- The backward difference of the truncated coordinate. -/
noncomputable def drudeDown (l : Fin d) (n : ℕ) (x : Site d) : ℝ :=
  drudeClip l n (x - unitSite l) - drudeClip l n x

theorem drude_up_abs_le (l : Fin d) (n : ℕ) (x : Site d) : |drudeUp l n x| ≤ 1 := by
  apply drude_clip_lipschitz
  simp [drude_unit_same]

theorem drude_down_abs_le (l : Fin d) (n : ℕ) (x : Site d) : |drudeDown l n x| ≤ 1 := by
  apply drude_clip_lipschitz
  simp [drude_unit_same]

theorem drude_up_eventually (l : Fin d) (x : Site d) :
    ∀ᶠ n : ℕ in atTop, drudeUp l n x = 1 := by
  filter_upwards [drude_clip_eventually l x, drude_clip_eventually l (x + unitSite l)] with n h₁ h₂
  rw [drudeUp, h₁, h₂]
  simp [drude_unit_same]

theorem drude_down_eventually (l : Fin d) (x : Site d) :
    ∀ᶠ n : ℕ in atTop, drudeDown l n x = -1 := by
  filter_upwards [drude_clip_eventually l x, drude_clip_eventually l (x - unitSite l)] with n h₁ h₂
  rw [drudeDown, h₁, h₂]
  simp [drude_unit_same]

theorem drude_ofReal_norm_le {f : Site d → ℝ} (hf : ∀ x, |f x| ≤ 1) (x : Site d) :
    ‖((f x : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact hf x

/-- The hopping operator `ψ ↦ -i (a(x) ψ(x + e_l) + b(x) ψ(x - e_l))`. -/
noncomputable def drudeHop (l : Fin d) (a b : Site d → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hb : ∀ x, |b x| ≤ 1) : Op d :=
  (-Complex.I) • (mulOp (fun x => ((a x : ℝ) : ℂ)) (drude_ofReal_norm_le ha) *
      shiftOp (-unitSite l) +
    mulOp (fun x => ((b x : ℝ) : ℂ)) (drude_ofReal_norm_le hb) * shiftOp (unitSite l))

theorem drude_hop_apply (l : Fin d) (a b : Site d → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hb : ∀ x, |b x| ≤ 1) (ψ : State d) (x : Site d) :
    (drudeHop l a b ha hb ψ) x =
      -Complex.I * (a x * ψ (x + unitSite l) + b x * ψ (x - unitSite l)) := by
  change -Complex.I * ((a x : ℂ) * ψ (x - -unitSite l) + (b x : ℂ) * ψ (x - unitSite l)) = _
  rw [sub_neg_eq_add]

theorem drude_norm_hop_le (l : Fin d) (a b : Site d → ℝ) (ha : ∀ x, |a x| ≤ 1)
    (hb : ∀ x, |b x| ≤ 1) : ‖drudeHop l a b ha hb‖ ≤ 2 := by
  have h1 (f : Site d → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (y : Site d) :
      ‖mulOp f hf * shiftOp y‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_mulOp_le f hf) (norm_shiftOp_le y)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [drudeHop, norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  linarith [h1 _ (drude_ofReal_norm_le ha) (-unitSite l),
    h1 _ (drude_ofReal_norm_le hb) (unitSite l)]

theorem drude_velocity_eq_hop (l : Fin d) :
    velocityOp l = drudeHop l (fun _ : Site d => 1) (fun _ => -1) (by simp) (by simp) := by
  refine ContinuousLinearMap.ext fun ψ => lp.ext (funext fun x => ?_)
  rw [drude_hop_apply]
  change -Complex.I * (ψ (x - -unitSite l) - ψ (x - unitSite l)) = _
  rw [sub_neg_eq_add]
  push_cast
  ring

theorem drude_norm_velocity_le (l : Fin d) : ‖(velocityOp l : Op d)‖ ≤ 2 := by
  rw [drude_velocity_eq_hop]
  exact drude_norm_hop_le _ _ _ _ _

/-- The multiplication by the truncated coordinate. -/
noncomputable def drudePos (l : Fin d) (n : ℕ) : Op d :=
  (n : ℂ) • mulOp (fun x : Site d => ((drudeClip l n x / n : ℝ) : ℂ))
    (drude_ofReal_norm_le fun x => by
      rw [abs_div, Nat.abs_cast]
      exact div_le_one_of_le₀ (drude_clip_abs_le l n x) (Nat.cast_nonneg n))

theorem drude_pos_apply (l : Fin d) (n : ℕ) (ψ : State d) (x : Site d) :
    (drudePos l n ψ) x = (drudeClip l n x : ℂ) * ψ x := by
  change (n : ℂ) * (((drudeClip l n x / n : ℝ) : ℂ) * ψ x) = _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : drudeClip l 0 x = 0 := by
      have := drude_clip_abs_le l 0 x
      simpa using this
    simp [h]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp

/-- The velocity of the truncated coordinate. -/
noncomputable def drudeVel (l : Fin d) (n : ℕ) : Op d :=
  drudeHop l (drudeUp l n) (drudeDown l n) (drude_up_abs_le l n) (drude_down_abs_le l n)

theorem drude_comm_hamiltonian (g : ℝ) (ω : Disorder d) (l : Fin d) (n : ℕ) :
    Complex.I • (hamiltonian g ω * drudePos l n - drudePos l n * hamiltonian g ω) =
      drudeVel l n := by
  refine ContinuousLinearMap.ext fun ψ => lp.ext (funext fun x => ?_)
  change Complex.I * ((hamiltonian g ω (drudePos l n ψ)) x -
    (drudePos l n (hamiltonian g ω ψ)) x) = _
  rw [drudeVel, drude_hop_apply, hamiltonian_apply, drude_pos_apply, drude_pos_apply,
    hamiltonian_apply]
  simp only [drude_pos_apply]
  have hsum : ∑ j, ((drudeClip l n (x + unitSite j) : ℂ) * ψ (x + unitSite j) +
        (drudeClip l n (x - unitSite j) : ℂ) * ψ (x - unitSite j)) -
      (drudeClip l n x : ℂ) * ∑ j, (ψ (x + unitSite j) + ψ (x - unitSite j)) =
      (drudeUp l n x : ℂ) * ψ (x + unitSite l) + (drudeDown l n x : ℂ) * ψ (x - unitSite l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single l]
    · rw [drudeUp, drudeDown]
      push_cast
      ring
    · intro j _ hj
      have h₁ : drudeClip l n (x + unitSite j) = drudeClip l n x := by
        simp [drudeClip, drude_unit_ne hj]
      have h₂ : drudeClip l n (x - unitSite j) = drudeClip l n x := by
        simp [drudeClip, drude_unit_ne hj]
      rw [h₁, h₂]
      ring
    · intro h
      exact absurd (Finset.mem_univ l) h
  linear_combination (-Complex.I) * hsum

theorem drude_comm_velocity (l : Fin d) (n : ℕ) :
    ‖(drudePos l n * drudeVel l n - drudeVel l n * drudePos l n : Op d)‖ ≤ 2 := by
  have hsq {f : Site d → ℝ} (hf : ∀ x, |f x| ≤ 1) (x : Site d) : |-(f x) ^ 2| ≤ 1 := by
    rw [abs_neg, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hf x)
  have h : (drudePos l n * drudeVel l n - drudeVel l n * drudePos l n : Op d) =
      drudeHop l (fun x => -(drudeUp l n x) ^ 2) (fun x => -(drudeDown l n x) ^ 2)
        (hsq (drude_up_abs_le l n)) (hsq (drude_down_abs_le l n)) := by
    refine ContinuousLinearMap.ext fun ψ => lp.ext (funext fun x => ?_)
    change (drudePos l n (drudeVel l n ψ)) x - (drudeVel l n (drudePos l n ψ)) x = _
    rw [drude_pos_apply, drudeVel, drude_hop_apply, drude_hop_apply, drude_hop_apply,
      drude_pos_apply, drude_pos_apply, drudeUp, drudeDown]
    push_cast
    ring
  rw [h]
  exact drude_norm_hop_le _ _ _ _ _

theorem drude_pos_delta (l : Fin d) (n : ℕ) : drudePos l n (delta (0 : Site d)) = 0 := by
  refine lp.ext (funext fun x => ?_)
  rw [drude_pos_apply, delta_apply]
  split_ifs with h
  · rw [h, drude_clip_zero]
    simp
  · simp

/-! ## Moments along the evolution -/

section Algebra

variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem drude_alg_conj (a m u v : R) :
    (Complex.I • (u * a)) * m * v + u * m * (-(Complex.I • (a * v))) =
      u * (Complex.I • (a * m - m * a)) * v := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_neg, mul_sub, sub_mul, smul_sub, mul_assoc]
  abel

theorem drude_alg_sq (a m : R) :
    Complex.I • (a * (m * m) - m * m * a) = (2 : ℂ) • ((Complex.I • (a * m - m * a)) * m) +
      (m * (Complex.I • (a * m - m * a)) - (Complex.I • (a * m - m * a)) * m) := by
  rw [two_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub, mul_assoc]
  abel

end Algebra

section Moments

variable {A M V : Op d}

theorem drude_commute_evol (hA : IsSelfAdjoint A) (t : ℝ) : A * evol A t = evol A t * A := by
  have h := evol_filterOp_comm hA t fun u => (u : ℂ)
  rw [filterOp_id hA] at h
  exact h.eq.symm

theorem drude_evol_neg_mul (t : ℝ) : evol A (-t) * evol A t = 1 := by
  rw [← evol_add, neg_add_cancel, evol_zero]

theorem drude_evol_mul_neg (t : ℝ) : evol A t * evol A (-t) = 1 := by
  rw [← evol_add, add_neg_cancel, evol_zero]

theorem drude_hasDerivAt_conj (hA : IsSelfAdjoint A) (M : Op d) (t : ℝ) :
    HasDerivAt (fun s => evol A (-s) * M * evol A s)
      (evol A (-t) * (Complex.I • (A * M - M * A)) * evol A t) t := by
  have h₁ : HasDerivAt (fun s => evol A (-s)) (Complex.I • (A * evol A (-t))) t := by
    have h := (hasDerivAt_evol (A := A) (-t)).scomp t (hasDerivAt_neg t)
    refine h.congr_deriv ?_
    rw [neg_one_smul, neg_neg]
  rw [drude_commute_evol hA (-t)] at h₁
  exact ((h₁.mul_const M).mul (hasDerivAt_evol (A := A) t)).congr_deriv
    (drude_alg_conj A M (evol A (-t)) (evol A t))

theorem drude_norm_conj_sub_le (hA : IsSelfAdjoint A) (M : Op d) (φ : State d) (t C : ℝ)
    (hC : ∀ s, |s| ≤ |t| → ‖(Complex.I • (A * M - M * A)) (evol A s φ)‖ ≤ C) :
    ‖M (evol A t φ)‖ ≤ ‖M φ‖ + C * |t| := by
  have hderiv (s : ℝ) : HasDerivAt (fun s => (evol A (-s) * M * evol A s) φ)
      ((evol A (-s) * (Complex.I • (A * M - M * A)) * evol A s) φ) s := by
    exact ((ContinuousLinearMap.apply ℂ (State d) φ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      s (drude_hasDerivAt_conj hA M s)
  have hbound := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (f := fun s => (evol A (-s) * M * evol A s) φ)
    (fun s _ => (hderiv s).hasDerivWithinAt) (fun s hs => ?_) Set.left_mem_uIcc Set.right_mem_uIcc
  · have e₀ : (evol A (-0) * M * evol A 0) φ = M φ := by
      rw [neg_zero, evol_zero, one_mul, mul_one]
    have e₁ : ‖(evol A (-t) * M * evol A t) φ‖ = ‖M (evol A t φ)‖ :=
      norm_evol_apply hA (-t) (M (evol A t φ))
    rw [e₀, sub_zero, Real.norm_eq_abs] at hbound
    rw [← e₁]
    linarith [norm_sub_norm_le ((evol A (-t) * M * evol A t) φ) (M φ)]
  · change ‖evol A (-s) ((Complex.I • (A * M - M * A)) (evol A s φ))‖ ≤ C
    rw [norm_evol_apply hA]
    apply hC
    have := Set.abs_sub_left_of_mem_uIcc hs
    simpa using this

theorem drude_first_moment (hA : IsSelfAdjoint A) (hV : Complex.I • (A * M - M * A) = V)
    (hV2 : ‖V‖ ≤ 2) (φ : State d) (t : ℝ) :
    ‖M (evol A t φ)‖ ≤ ‖M φ‖ + 2 * ‖φ‖ * |t| := by
  refine drude_norm_conj_sub_le hA M φ t _ fun s _ => ?_
  rw [hV]
  exact (V.le_of_opNorm_le hV2 _).trans_eq (by rw [norm_evol_apply hA])

theorem drude_second_moment (hA : IsSelfAdjoint A) (hV : Complex.I • (A * M - M * A) = V)
    (hV2 : ‖V‖ ≤ 2) (hMV : ‖M * V - V * M‖ ≤ 2) (φ : State d) (t : ℝ) :
    ‖M (M (evol A t φ))‖ ≤ ‖M (M φ)‖ + (4 * (‖M φ‖ + 2 * ‖φ‖ * |t|) + 2 * ‖φ‖) * |t| := by
  refine drude_norm_conj_sub_le hA (M * M) φ t _ fun s hs => ?_
  have hid : Complex.I • (A * (M * M) - M * M * A) = (2 : ℂ) • (V * M) + (M * V - V * M) := by
    rw [← hV]
    exact drude_alg_sq A M
  rw [hid]
  have h₁ : ‖V (M (evol A s φ))‖ ≤ 2 * (‖M φ‖ + 2 * ‖φ‖ * |t|) := by
    refine (V.le_of_opNorm_le hV2 _).trans ?_
    have := drude_first_moment hA hV hV2 φ s
    have h' : 2 * ‖φ‖ * |s| ≤ 2 * ‖φ‖ * |t| := by gcongr
    linarith
  have h₂ : ‖(M * V - V * M) (evol A s φ)‖ ≤ 2 * ‖φ‖ :=
    (ContinuousLinearMap.le_of_opNorm_le _ hMV _).trans_eq (by rw [norm_evol_apply hA])
  change ‖(2 : ℂ) • V (M (evol A s φ)) + (M * V - V * M) (evol A s φ)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_ofNat]
  linarith

end Moments

/-! ## The Fourier integral of the filter -/

open scoped FourierTransform in
theorem drude_fourier (F : ℝ → ℂ) (hF : IsTestFunction F) :
    ∃ c : ℝ → ℂ, Continuous c ∧ (∀ k : ℕ, Integrable fun ξ : ℝ => |ξ| ^ k * ‖c ξ‖) ∧
      ∀ u : ℝ, F u = ∫ ξ, c ξ * Complex.exp (-(Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * u)) := by
  let S : SchwartzMap ℝ ℂ := hF.compact.toSchwartzMap hF.smooth
  refine ⟨(𝓕⁻ S : SchwartzMap ℝ ℂ), (𝓕⁻ S : SchwartzMap ℝ ℂ).continuous, fun k => ?_, fun u => ?_⟩
  · exact (𝓕⁻ S : SchwartzMap ℝ ℂ).integrable_pow_mul volume k
  · have h : (𝓕 (𝓕⁻ S : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ) u = S u := by
      rw [FourierTransform.fourier_fourierInv_eq]
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul] at h
    change _ = F u at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    change Complex.exp _ * _ = _ * Complex.exp _
    rw [mul_comm]
    congr 2
    push_cast
    ring

theorem drude_filter_apply {F c : ℝ → ℂ} (hc : Continuous c) (hint : Integrable fun ξ => ‖c ξ‖)
    (hFc : ∀ u : ℝ, F u =
      ∫ ξ, c ξ * Complex.exp (-(Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * u)))
    {A : Op d} (hA : IsSelfAdjoint A) :
    Integrable (fun ξ => c ξ • evol A (2 * Real.pi * ξ)) ∧
      filterOp F A = ∫ ξ, c ξ • evol A (2 * Real.pi * ξ) := by
  let f : ℝ → ℂ → ℂ := fun ξ z =>
    c ξ * Complex.exp (-(Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (z.re : ℂ)))
  have hf : Continuous (Function.uncurry f) := by
    unfold f Function.uncurry
    fun_prop
  have hbound : ∀ᵐ ξ : ℝ, ∀ z ∈ spectrum ℂ A, ‖f ξ z‖ ≤ ‖c ξ‖ := by
    refine .of_forall fun ξ z _ => ?_
    have : -(Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (z.re : ℂ)) =
        ((-(2 * Real.pi * ξ * z.re) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    change ‖c ξ * _‖ ≤ _
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcfc (ξ : ℝ) : cfc (f ξ) A = c ξ • evol A (2 * Real.pi * ξ) := by
    rw [evol_eq_filterOp hA, ← filterOp_const_mul hA _ (by fun_prop)]
    rfl
  have hn : IsStarNormal A := hA.isStarNormal
  constructor
  · have h := integrable_cfc (μ := volume) f (fun ξ => ‖c ξ‖) A hf.continuousOn hbound
      hint.hasFiniteIntegral hn
    simpa only [hcfc] using h
  · have h := cfc_integral (μ := volume) f (fun ξ => ‖c ξ‖) A hf.continuousOn hbound
      hint.hasFiniteIntegral hn
    simp only [hcfc] at h
    rw [← h]
    unfold filterOp
    congr 1
    funext z
    exact hFc z.re

theorem drude_filter_bound {F c : ℝ → ℂ} (hc : Continuous c) (hint : Integrable fun ξ => ‖c ξ‖)
    (hFc : ∀ u : ℝ, F u =
      ∫ ξ, c ξ * Complex.exp (-(Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * u)))
    {A : Op d} (hA : IsSelfAdjoint A) (B : Op d) (φ : State d) (b : ℝ → ℝ)
    (hb : Integrable fun ξ => ‖c ξ‖ * b (2 * Real.pi * ξ)) (h : ∀ t, ‖B (evol A t φ)‖ ≤ b t) :
    ‖B (filterOp F A φ)‖ ≤ ∫ ξ, ‖c ξ‖ * b (2 * Real.pi * ξ) := by
  obtain ⟨hi, he⟩ := drude_filter_apply hc hint hFc hA
  let L : Op d →L[ℝ] State d :=
    (B.comp (ContinuousLinearMap.apply ℂ (State d) φ)).restrictScalars ℝ
  have h₁ : B (filterOp F A φ) = ∫ ξ, L (c ξ • evol A (2 * Real.pi * ξ)) := by
    rw [L.integral_comp_comm hi, ← he]
    rfl
  rw [h₁]
  refine norm_integral_le_of_norm_le hb (.of_forall fun ξ => ?_)
  have h₂ : L (c ξ • evol A (2 * Real.pi * ξ)) = c ξ • B (evol A (2 * Real.pi * ξ) φ) :=
    B.map_smul (c ξ) _
  rw [h₂, norm_smul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

/-- One constant bounds the norm and the first two truncated moments of `F(H) e₀`. -/
theorem drude_filter_moments (F : ℝ → ℂ) (hF : IsTestFunction F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A M V : Op d, IsSelfAdjoint A → Complex.I • (A * M - M * A) = V →
      ‖V‖ ≤ 2 → ‖M * V - V * M‖ ≤ 2 → M (delta 0) = 0 →
        ‖filterOp F A (delta 0)‖ ≤ K ∧ ‖M (filterOp F A (delta 0))‖ ≤ K ∧
          ‖M (M (filterOp F A (delta 0)))‖ ≤ K := by
  obtain ⟨c, hc, hk, hFc⟩ := drude_fourier F hF
  have hint : Integrable fun ξ => ‖c ξ‖ := by simpa using hk 0
  have h1 : Integrable fun ξ => ‖c ξ‖ * (2 * |2 * Real.pi * ξ|) := by
    refine ((hk 1).const_mul (2 * |2 * Real.pi|)).congr (.of_forall fun ξ => ?_)
    simp only [abs_mul, pow_one]
    ring
  have h2 : Integrable fun ξ => ‖c ξ‖ *
      ((4 * (2 * |2 * Real.pi * ξ|) + 2) * |2 * Real.pi * ξ|) := by
    refine (((hk 2).const_mul (8 * |2 * Real.pi| ^ 2)).add
      ((hk 1).const_mul (2 * |2 * Real.pi|))).congr (.of_forall fun ξ => ?_)
    simp only [Pi.add_apply, abs_mul, pow_one]
    ring
  have h0 : Integrable fun ξ => ‖c ξ‖ * 1 := by simpa using hint
  refine ⟨max (∫ ξ, ‖c ξ‖ * 1) (max (∫ ξ, ‖c ξ‖ * (2 * |2 * Real.pi * ξ|))
    (∫ ξ, ‖c ξ‖ * ((4 * (2 * |2 * Real.pi * ξ|) + 2) * |2 * Real.pi * ξ|))),
    le_max_of_le_left (integral_nonneg fun ξ => by positivity),
    fun A M V hA hV hV2 hMV hM => ⟨?_, ?_, ?_⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    refine drude_filter_bound hc hint hFc hA 1 (delta 0) (fun _ => 1) h0 fun t => ?_
    change ‖evol A t (delta 0)‖ ≤ 1
    rw [norm_evol_apply hA, norm_delta]
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    refine drude_filter_bound hc hint hFc hA M (delta 0) (fun t => 2 * |t|) h1 fun t => ?_
    have h := drude_first_moment hA hV hV2 (delta 0) t
    rwa [hM, norm_zero, norm_delta, zero_add, mul_one] at h
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    refine drude_filter_bound hc hint hFc hA (M * M) (delta 0)
      (fun t => (4 * (2 * |t|) + 2) * |t|) h2 fun t => ?_
    have h := drude_second_moment hA hV hV2 hMV (delta 0) t
    rw [hM, map_zero, norm_zero, norm_delta, zero_add, zero_add, mul_one] at h
    exact h

/-- The pointwise limit of a bounded sequence of `ℓ²(ℤᵈ)` is in `ℓ²(ℤᵈ)`, with the same bound. -/
theorem drude_fatou (w : ℕ → State d) (u : Site d → ℂ) (C : ℝ) (hw : ∀ n, ‖w n‖ ≤ C)
    (h : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (u x))) :
    (Summable fun x => ‖u x‖ ^ 2) ∧ ∑' x, ‖u x‖ ^ 2 ≤ C ^ 2 := by
  have hfin (s : Finset (Site d)) : ∑ x ∈ s, ‖u x‖ ^ 2 ≤ C ^ 2 := by
    refine le_of_tendsto (tendsto_finsetSum s fun x _ => ((h x).norm.pow 2))
      (.of_forall fun n => ?_)
    calc ∑ x ∈ s, ‖w n x‖ ^ 2 ≤ ∑' x, ‖w n x‖ ^ 2 :=
          (summable_sq (w n)).sum_le_tsum s fun x _ => sq_nonneg _
      _ = ‖w n‖ ^ 2 := (norm_sq_eq_tsum _).symm
      _ ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw n) 2
  have hs := summable_of_sum_le (fun x => sq_nonneg ‖u x‖) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

theorem drude_wave_bounds (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F) (l : Fin d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Disorder d) (n : ℕ),
      ‖filterOp F (hamiltonian g ω) (delta 0)‖ ≤ K ∧
        ‖drudePos l n (filterOp F (hamiltonian g ω) (delta 0))‖ ≤ K ∧
          ‖drudePos l n (drudePos l n (filterOp F (hamiltonian g ω) (delta 0)))‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := drude_filter_moments (d := d) F hF
  exact ⟨K, hK, fun ω n => h _ _ _ (hamiltonian_isSelfAdjoint g ω)
    (drude_comm_hamiltonian g ω l n) (drude_norm_hop_le _ _ _ _ _) (drude_comm_velocity l n)
    (drude_pos_delta l n)⟩

theorem fourth_moment_proof (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (l : Fin d) :
    ∃ C : ℝ, ∀ (ω : Disorder d) (t : ℝ),
      (Summable fun x : Site d => (x l : ℝ) ^ 4 * ‖wave g F t ω x‖ ^ 2) ∧
        ∑' x : Site d, (x l : ℝ) ^ 4 * ‖wave g F t ω x‖ ^ 2 ≤ C * (1 + |t|) ^ 4 := by
  obtain ⟨K, hK, h⟩ := drude_wave_bounds g F hF l
  refine ⟨(8 * K) ^ 2, fun ω t => ?_⟩
  have hA := hamiltonian_isSelfAdjoint g ω
  have hw (n : ℕ) : ‖drudePos l n (drudePos l n (wave g F t ω))‖ ≤ 8 * K * (1 + |t|) ^ 2 := by
    obtain ⟨h₀, h₁, h₂⟩ := h ω n
    refine (drude_second_moment hA (drude_comm_hamiltonian g ω l n) (drude_norm_hop_le _ _ _ _ _)
      (drude_comm_velocity l n) _ t).trans ?_
    calc _ ≤ K + (4 * (K + 2 * K * |t|) + 2 * K) * |t| := by gcongr
      _ ≤ 8 * K * (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, mul_nonneg hK (abs_nonneg t)]
  have hlim (x : Site d) : Tendsto (fun n => (drudePos l n (drudePos l n (wave g F t ω))) x) atTop
      (𝓝 (((x l : ℝ) : ℂ) ^ 2 * wave g F t ω x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [drude_clip_eventually l x] with n hn
    rw [drude_pos_apply, drude_pos_apply, hn]
    ring
  have hfun : (fun x : Site d => ‖((x l : ℝ) : ℂ) ^ 2 * wave g F t ω x‖ ^ 2) =
      fun x => (x l : ℝ) ^ 4 * ‖wave g F t ω x‖ ^ 2 := by
    funext x
    rw [norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hmain := drude_fatou _ _ _ hw hlim
  rw [hfun] at hmain
  exact ⟨hmain.1, hmain.2.trans_eq (by ring)⟩

/-! ## The position operator as a time integral of the velocity -/

theorem drude_mul_tendsto (a : ℕ → Site d → ℝ) (ha : ∀ n x, |a n x| ≤ 1) (b : Site d → ℝ)
    (hb : ∀ x, |b x| ≤ 1) (h : ∀ x, ∀ᶠ n in atTop, a n x = b x) (χ : State d) :
    Tendsto (fun n => mulOp (fun x => ((a n x : ℝ) : ℂ)) (drude_ofReal_norm_le (ha n)) χ) atTop
      (𝓝 (mulOp (fun x => ((b x : ℝ) : ℂ)) (drude_ofReal_norm_le hb) χ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n => ‖mulOp (fun x => ((a n x : ℝ) : ℂ)) (drude_ofReal_norm_le (ha n)) χ -
      mulOp (fun x => ((b x : ℝ) : ℂ)) (drude_ofReal_norm_le hb) χ‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [norm_sq_eq_tsum]
    rw [← tsum_zero (α := ℝ) (β := Site d)]
    refine tendsto_tsum_of_dominated_convergence (bound := fun x => 4 * ‖χ x‖ ^ 2)
      ((summable_sq χ).mul_left 4) (fun x => ?_) (.of_forall fun n x => ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h x] with n hn
      change 0 = ‖((a n x : ℝ) : ℂ) * χ x - ((b x : ℝ) : ℂ) * χ x‖ ^ 2
      rw [hn]
      simp
    · change ‖‖((a n x : ℝ) : ℂ) * χ x - ((b x : ℝ) : ℂ) * χ x‖ ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sub_mul, norm_mul, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h₁ : ‖((a n x : ℝ) : ℂ) - ((b x : ℝ) : ℂ)‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        linarith [drude_ofReal_norm_le (ha n) x, drude_ofReal_norm_le hb x]
      nlinarith [norm_nonneg (((a n x : ℝ) : ℂ) - ((b x : ℝ) : ℂ))]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

theorem drude_vel_tendsto (l : Fin d) (χ : State d) :
    Tendsto (fun n => drudeVel l n χ) atTop (𝓝 (velocityOp l χ)) := by
  rw [drude_velocity_eq_hop]
  exact ((drude_mul_tendsto _ (drude_up_abs_le l) (fun _ => 1) (by simp) (drude_up_eventually l)
    (shiftOp (-unitSite l) χ)).add (drude_mul_tendsto _ (drude_down_abs_le l) (fun _ => -1)
      (by simp) (drude_down_eventually l) (shiftOp (unitSite l) χ))).const_smul (-Complex.I)

theorem drude_flow_continuous (A V : Op d) (φ : State d) :
    Continuous fun s : ℝ => evol A (-s) (V (evol A s φ)) :=
  ((continuous_evol (A := A)).comp continuous_neg).clm_apply
    (V.continuous.comp ((continuous_evol (A := A)).clm_apply continuous_const))

theorem drude_duhamel {A M V : Op d} (hA : IsSelfAdjoint A)
    (hV : Complex.I • (A * M - M * A) = V) (φ : State d) (t : ℝ) :
    M (evol A t φ) = evol A t (M φ) +
      evol A t (∫ s in (0 : ℝ)..t, evol A (-s) (V (evol A s φ))) := by
  have hderiv (s : ℝ) : HasDerivAt (fun s => (evol A (-s) * M * evol A s) φ)
      (evol A (-s) (V (evol A s φ))) s := by
    have h := ((ContinuousLinearMap.apply ℂ (State d) φ).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt s (drude_hasDerivAt_conj hA M s)
    rw [hV] at h
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    ((drude_flow_continuous A V φ).intervalIntegrable _ _)]
  have e₀ : (evol A (-0) * M * evol A 0) φ = M φ := by
    rw [neg_zero, evol_zero, one_mul, mul_one]
  have e₁ : evol A t ((evol A (-t) * M * evol A t) φ) = M (evol A t φ) := by
    change (evol A t * evol A (-t)) (M (evol A t φ)) = _
    rw [drude_evol_mul_neg]
    rfl
  rw [e₀, map_sub, e₁, add_sub_cancel]

/-- If the norms `‖M_n φ‖` are at most `K` for all `n`, then the vector `x_l ψ(x)`, `ψ = U_t φ`, is in `ℓ²`,
and it differs from the time integral of the velocity by a vector of norm at most `K`. -/
theorem drude_position (g : ℝ) (ω : Disorder d) (l : Fin d) (φ : State d) (K t : ℝ)
    (hK : ∀ n, ‖drudePos l n φ‖ ≤ K) :
    ∃ y : State d, (∀ x, y x = ((x l : ℝ) : ℂ) * evol (hamiltonian g ω) t φ x) ∧
      ‖y - evol (hamiltonian g ω) t (∫ s in (0 : ℝ)..t, evol (hamiltonian g ω) (-s)
        (velocityOp l (evol (hamiltonian g ω) s φ)))‖ ≤ K := by
  set A := hamiltonian g ω with hAdef
  have hA : IsSelfAdjoint A := hamiltonian_isSelfAdjoint g ω
  set J : State d := ∫ s in (0 : ℝ)..t, evol A (-s) (velocityOp l (evol A s φ)) with hJ
  have hlim : Tendsto (fun n => ∫ s in (0 : ℝ)..t, evol A (-s) (drudeVel l n (evol A s φ))) atTop
      (𝓝 J) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * ‖φ‖)
      (.of_forall fun n => (drude_flow_continuous A _ φ).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun s _ => ?_) intervalIntegrable_const
      (.of_forall fun s _ => ?_)
    · rw [norm_evol_apply hA]
      refine (ContinuousLinearMap.le_of_opNorm_le _ (drude_norm_hop_le _ _ _ _ _) _).trans_eq ?_
      rw [norm_evol_apply hA]
    · exact ((evol A (-s)).continuous.tendsto _).comp (drude_vel_tendsto l _)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hlim2 := ((evol A t).continuous.tendsto _).comp hlim
  let w : ℕ → State d := fun n => evol A t (drudePos l n φ)
  have hw (n : ℕ) : ‖w n‖ ≤ K := by
    change ‖evol A t _‖ ≤ K
    rw [norm_evol_apply hA]
    exact hK n
  have hwx (x : Site d) : Tendsto (fun n => w n x) atTop
      (𝓝 (((x l : ℝ) : ℂ) * evol A t φ x - (evol A t J) x)) := by
    have hcoord := ((lp.lipschitzWith_one_eval (E := fun _ : Site d => ℂ) 2 x).continuous.tendsto
      (evol A t J)).comp hlim2
    have hfst : Tendsto (fun n => (drudePos l n (evol A t φ)) x) atTop
        (𝓝 (((x l : ℝ) : ℂ) * evol A t φ x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [drude_clip_eventually l x] with n hn
      rw [drude_pos_apply, hn]
    refine (hfst.sub hcoord).congr fun n => ?_
    have h := drude_duhamel hA (drude_comm_hamiltonian g ω l n) φ t
    change (drudePos l n (evol A t φ)) x - (evol A t (∫ s in (0 : ℝ)..t,
      evol A (-s) (drudeVel l n (evol A s φ)))) x = (evol A t (drudePos l n φ)) x
    rw [h]
    exact add_sub_cancel_right _ _
  obtain ⟨hs, hle⟩ := drude_fatou w _ K hw hwx
  let z : State d := ⟨fun x => ((x l : ℝ) : ℂ) * evol A t φ x - (evol A t J) x, by
    refine (memℓp_gen_iff (p := 2) (by norm_num)).2 ?_
    simpa using hs⟩
  refine ⟨z + evol A t J, fun x => ?_, ?_⟩
  · exact sub_add_cancel _ _
  · rw [add_sub_cancel_right]
    refine le_of_sq_le_sq ?_ hK0
    rw [norm_sq_eq_tsum]
    exact hle

/-- The time average `∫₀¹ U_{-ts} v_l U_{ts} φ ds` of the velocity. -/
noncomputable def drudeMean (A : Op d) (l : Fin d) (φ : State d) (t : ℝ) : State d :=
  ∫ s in Set.Ioc (0 : ℝ) 1, evol A (-(t * s)) (velocityOp l (evol A (t * s) φ))

theorem drude_norm_mean_le {A : Op d} (hA : IsSelfAdjoint A) (l : Fin d) (φ : State d) (t : ℝ) :
    ‖drudeMean A l φ t‖ ≤ 2 * ‖φ‖ := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc (0 : ℝ) 1)
    (f := fun s => evol A (-(t * s)) (velocityOp l (evol A (t * s) φ))) (C := 2 * ‖φ‖)
    (by simp) (fun s _ => ?_)
  · rw [drudeMean]
    simpa using h
  · rw [norm_evol_apply hA]
    refine (ContinuousLinearMap.le_of_opNorm_le _ (drude_norm_velocity_le l) _).trans_eq ?_
    rw [norm_evol_apply hA]

theorem drude_mean_eq (A : Op d) (l : Fin d) (φ : State d) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, evol A (-s) (velocityOp l (evol A s φ)) = t • drudeMean A l φ t := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun s => evol A (-s) (velocityOp l (evol A s φ))) t
  rw [mul_zero, mul_one] at h
  rw [← h, intervalIntegral.integral_of_le zero_le_one]
  rfl

theorem drude_second_vs_mean (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F) (l : Fin d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω : Disorder d) (t : ℝ),
      ‖filterOp F (hamiltonian g ω) (delta 0)‖ ≤ K ∧
      (Summable fun x : Site d => (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2) ∧
      (0 < t → |(t ^ 2)⁻¹ * ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2 -
        ‖drudeMean (hamiltonian g ω) l (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2| ≤
          K / t * (4 * K + K / t)) := by
  obtain ⟨K, hK, h⟩ := drude_wave_bounds g F hF l
  refine ⟨K, hK, fun ω t => ?_⟩
  have hA := hamiltonian_isSelfAdjoint g ω
  set φ := filterOp F (hamiltonian g ω) (delta 0) with hφ
  obtain ⟨y, hy, hyK⟩ := drude_position g ω l φ K t fun n => (h ω n).2.1
  have hterm : (fun x : Site d => (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2) =
      fun x => ‖y x‖ ^ 2 := by
    funext x
    rw [hy, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  rw [hterm, ← norm_sq_eq_tsum]
  refine ⟨(h ω 0).1, summable_sq y, fun ht => ?_⟩
  rw [drude_mean_eq] at hyK
  set b := drudeMean (hamiltonian g ω) l φ t with hb
  have hb2 : ‖b‖ ≤ 2 * K :=
    (drude_norm_mean_le hA l φ t).trans (by linarith [(h ω 0).1])
  have hn : ‖evol (hamiltonian g ω) t (t • b)‖ = t * ‖b‖ := by
    rw [norm_evol_apply hA, norm_smul, Real.norm_of_nonneg ht.le]
  have hdiff : |‖y‖ - t * ‖b‖| ≤ K := by
    rw [← hn]
    exact (abs_norm_sub_norm_le _ _).trans hyK
  have hfac : (t ^ 2)⁻¹ * ‖y‖ ^ 2 - ‖b‖ ^ 2 =
      ((‖y‖ - t * ‖b‖) / t) * (2 * ‖b‖ + (‖y‖ - t * ‖b‖) / t) := by
    field_simp
    ring
  have h₁ : |(‖y‖ - t * ‖b‖) / t| ≤ K / t := by
    rw [abs_div, abs_of_pos ht]
    gcongr
  rw [hfac, abs_mul]
  refine mul_le_mul h₁ ((abs_add_le _ _).trans (add_le_add ?_ h₁)) (abs_nonneg _) (by positivity)
  rw [abs_of_nonneg (by positivity)]
  linarith

/-! ## The traces of the velocity correlations -/

/-- A translation covariant, uniformly bounded random operator. -/
def DrudeField (B : Disorder d → Op d) : Prop :=
  Fields.Covariant Fields.transport 1 B ∧ ∃ C : ℝ, ∀ ω, ‖B ω‖ ≤ C

theorem DrudeField.mul {A B : Disorder d → Op d} (hA : DrudeField A) (hB : DrudeField B) :
    DrudeField fun ω => A ω * B ω := by
  obtain ⟨hA₁, C, hC⟩ := hA
  obtain ⟨hB₁, D, hD⟩ := hB
  refine ⟨by simpa only [one_mul] using hA₁.mul hB₁, C * D, fun ω => ?_⟩
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hC ω) (hD ω) (norm_nonneg _) ((norm_nonneg _).trans (hC ω)))

theorem DrudeField.bounded {A : Disorder d → Op d} (hA : DrudeField A) : IsBoundedRandom A :=
  ⟨fun x y => hA.1.meas_entry x y, hA.2⟩

theorem drude_field_trace {A B : Disorder d → Op d} (hA : DrudeField A) (hB : DrudeField B) :
    traceVol (fun ω => A ω * B ω) = traceVol fun ω => B ω * A ω :=
  trace_cyclic_proof A B hA.bounded hB.bounded (Fields.as_covariant hA.1) (Fields.as_covariant hB.1)

theorem drude_field_evol (g t : ℝ) : DrudeField fun ω : Disorder d => evol (hamiltonian g ω) t := by
  refine ⟨Fields.evolution d g t, 1, fun ω => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => ?_
  rw [norm_evol_apply (hamiltonian_isSelfAdjoint g ω), one_mul]

theorem drude_field_velocity (l : Fin d) : DrudeField fun _ : Disorder d => velocityOp l :=
  ⟨((Fields.translation (-unitSite l)).sub (Fields.translation (unitSite l))).smul (-Complex.I),
    2, fun _ => drude_norm_velocity_le l⟩

theorem drude_field_filter (g : ℝ) {F : ℝ → ℂ} (hF : Continuous F) {C : ℝ} (hC : ∀ u, ‖F u‖ ≤ C) :
    DrudeField fun ω : Disorder d => filterOp F (hamiltonian g ω) :=
  ⟨(Fields.hamiltonian_field d g).complex_filter (hamiltonian_isSelfAdjoint g) hF, C, fun ω =>
    norm_filterOp_le (hamiltonian_isSelfAdjoint g ω) F le_rfl ((norm_nonneg _).trans (hC 0))
      fun u _ => hC u⟩

theorem drude_alg_star {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] (a b : R)
    (ha : star a = b) (hb : star b = a) :
    star ((-Complex.I) • (a - b)) = (-Complex.I) • (a - b) := by
  have h : star (-Complex.I) = Complex.I := by
    rw [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  rw [star_smul, star_sub, ha, hb, h, neg_smul, ← smul_neg, neg_sub]

theorem drude_star_velocity (l : Fin d) : star (velocityOp l : Op d) = velocityOp l :=
  drude_alg_star _ _ (by rw [star_shiftOp, neg_neg]) (star_shiftOp _)

/-- A cutoff which is one on `[-N, N]`. -/
noncomputable def drudeCut (N u : ℝ) : ℝ := max 0 (min 1 (N + 1 - |u|))

theorem drude_cut_continuous (N : ℝ) : Continuous (drudeCut N) := by
  unfold drudeCut
  fun_prop

theorem drude_cut_nonneg (N u : ℝ) : 0 ≤ drudeCut N u := le_max_left _ _

theorem drude_cut_le_one (N u : ℝ) : drudeCut N u ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem drude_cut_eq_one {N u : ℝ} (h : |u| ≤ N) : drudeCut N u = 1 := by
  rw [drudeCut, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem drude_cut_support (N : ℝ) : HasCompactSupport (drudeCut N) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(N + 1)) (b := N + 1)) fun u hu => ?_
  have h : N + 1 < |u| := by
    by_contra hcon
    exact hu (abs_le.1 (not_lt.1 hcon))
  rw [drudeCut, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem drude_alg_trace {R : Type*} [Monoid R] (Ua Ub Va Vb v F G E₁ E₂ : R) (h₁ : Ua * Vb = E₁)
    (h₂ : Ub * Va = E₂) (hF : F * Va = Va * F) (hG : G * Va = Va * G) :
    (Ua * Vb * v * (Ub * F)) * (G * (Va * v)) = E₁ * v * (E₂ * (F * G) * v) := by
  calc (Ua * Vb * v * (Ub * F)) * (G * (Va * v))
      = Ua * Vb * v * (Ub * (F * (G * Va)) * v) := by simp only [mul_assoc]
    _ = Ua * Vb * v * (Ub * (F * Va * G) * v) := by rw [hG]; simp only [mul_assoc]
    _ = Ua * Vb * v * (Ub * Va * (F * G) * v) := by rw [hF]; simp only [mul_assoc]
    _ = _ := by rw [h₁, h₂]

/-- The phase `exp(-i c u)`. -/
noncomputable def drudePhase (c u : ℝ) : ℂ := Complex.exp (-(Complex.I * c * u))

theorem drude_phase_continuous (c : ℝ) : Continuous (drudePhase c) := by
  unfold drudePhase
  fun_prop

theorem drude_norm_phase (c u : ℝ) : ‖drudePhase c u‖ = 1 := by
  have h : -(Complex.I * c * u) = ((-(c * u) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [drudePhase, h, Complex.norm_exp_ofReal_mul_I]

theorem drude_evol_eq_phase {A : Op d} (hA : IsSelfAdjoint A) (c : ℝ) :
    evol A c = filterOp (drudePhase c) A := evol_eq_filterOp hA c

/-- The averaged correlation of two velocities is an integral of the current measure. -/
theorem drude_correlation (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F) (l : Fin d)
    (m : Measure (ℝ × ℝ)) (hm : IsCurrentMeasure (d := d) g l m) {N : ℝ}
    (hN : 2 * d + |g| ≤ N) (a b : ℝ) :
    ∫ ω, ⟪evol (hamiltonian g ω) (-a) (velocityOp l (evol (hamiltonian g ω) a
        (filterOp F (hamiltonian g ω) (delta 0)))),
      evol (hamiltonian g ω) (-b) (velocityOp l (evol (hamiltonian g ω) b
        (filterOp F (hamiltonian g ω) (delta 0))))⟫_ℂ ∂disorder d =
      ∫ p, ((drudeCut N p.1 : ℝ) : ℂ) * drudePhase (a - b) p.1 *
        (drudePhase (b - a) p.2 * (F p.2 * (starRingEnd ℂ) (F p.2))) ∂m := by
  have hFc : Continuous F := hF.smooth.continuous
  have hGc : Continuous fun u => (starRingEnd ℂ) (F u) := Complex.continuous_conj.comp hFc
  obtain ⟨C, hC⟩ := hFc.bounded_above_of_compact_support hF.compact
  let G : ℝ → ℂ := fun u => (starRingEnd ℂ) (F u)
  let X : Disorder d → Op d := fun ω => filterOp G (hamiltonian g ω) *
    (evol (hamiltonian g ω) (-a) * velocityOp l)
  let Y : Disorder d → Op d := fun ω => evol (hamiltonian g ω) a * evol (hamiltonian g ω) (-b) *
    velocityOp l * (evol (hamiltonian g ω) b * filterOp F (hamiltonian g ω))
  have hX : DrudeField X := (drude_field_filter g (F := G) hGc (C := C) fun u => by
    simpa [G] using hC u).mul ((drude_field_evol g (-a)).mul (drude_field_velocity l))
  have hY : DrudeField Y := (((drude_field_evol g a).mul (drude_field_evol g (-b))).mul
    (drude_field_velocity l)).mul ((drude_field_evol g b).mul (drude_field_filter g hFc hC))
  have hleft : ∫ ω, ⟪evol (hamiltonian g ω) (-a) (velocityOp l (evol (hamiltonian g ω) a
        (filterOp F (hamiltonian g ω) (delta 0)))),
      evol (hamiltonian g ω) (-b) (velocityOp l (evol (hamiltonian g ω) b
        (filterOp F (hamiltonian g ω) (delta 0))))⟫_ℂ ∂disorder d =
      traceVol fun ω => X ω * Y ω := by
    unfold traceVol
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have hA := hamiltonian_isSelfAdjoint g ω
    let T : Op d := evol (hamiltonian g ω) (-a) * (velocityOp l * (evol (hamiltonian g ω) a *
      filterOp F (hamiltonian g ω)))
    have hT : star T * evol (hamiltonian g ω) (-b) * velocityOp l *
        (evol (hamiltonian g ω) b * filterOp F (hamiltonian g ω)) = X ω * Y ω := by
      have hstar : star T = filterOp G (hamiltonian g ω) * evol (hamiltonian g ω) (-a) *
          velocityOp l * evol (hamiltonian g ω) a := by
        simp only [T, star_mul, star_evol hA, star_filterOp hA, drude_star_velocity, neg_neg]
        rfl
      rw [hstar]
      simp only [X, Y, mul_assoc]
    change ⟪T (delta 0), _⟫_ℂ = ⟪delta 0, (X ω * Y ω) (delta 0)⟫_ℂ
    rw [← hT, ← ContinuousLinearMap.adjoint_inner_right]
    rfl
  let f : ℝ → ℂ := fun u => ((drudeCut N u : ℝ) : ℂ) * drudePhase (a - b) u
  let h : ℝ → ℂ := fun u => drudePhase (b - a) u * (F u * G u)
  have hfc : Continuous f :=
    (Complex.continuous_ofReal.comp (drude_cut_continuous N)).mul (drude_phase_continuous _)
  have hhc : Continuous h := (drude_phase_continuous _).mul (hFc.mul hGc)
  have hfs : HasCompactSupport f := by
    refine HasCompactSupport.mul_right ?_
    exact (drude_cut_support N).comp_left (g := fun u : ℝ => (u : ℂ)) Complex.ofReal_zero
  have hhs : HasCompactSupport h := HasCompactSupport.mul_left hF.compact.mul_right
  have hright := hm.integral_eq f h hfc hfs hhc hhs
  rw [hleft, drude_field_trace hX hY]
  refine Eq.trans ?_ hright.symm
  congr 1
  funext ω
  have hA := hamiltonian_isSelfAdjoint g ω
  have hf : filterOp f (hamiltonian g ω) = evol (hamiltonian g ω) (a - b) := by
    rw [drude_evol_eq_phase hA]
    refine filterOp_congr hA ((norm_hamiltonian_le g ω).trans hN) fun u hu => ?_
    simp only [f, drude_cut_eq_one (abs_le.2 hu), Complex.ofReal_one, one_mul]
  have hh : filterOp h (hamiltonian g ω) = evol (hamiltonian g ω) (b - a) *
      (filterOp F (hamiltonian g ω) * filterOp G (hamiltonian g ω)) := by
    have hFG : Continuous fun u => F u * G u := hFc.mul hGc
    rw [drude_evol_eq_phase hA, ← filterOp_mul hA hFc hGc,
      ← filterOp_mul hA (drude_phase_continuous _) hFG]
  rw [hf, hh]
  refine drude_alg_trace _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [← evol_add, sub_eq_add_neg]
  · rw [← evol_add, sub_eq_add_neg]
  · exact (evol_filterOp_comm hA (-a) F).eq.symm
  · exact (evol_filterOp_comm hA (-a) G).eq.symm

/-! ## The averaged square of the time integral -/

theorem drude_norm_sq_integral {G : ℝ → State d} (hG : Continuous G) {C : ℝ}
    (hC : ∀ s, ‖G s‖ ≤ C) :
    Integrable (fun z : ℝ × ℝ => ⟪G z.1, G z.2⟫_ℂ) ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (0 : ℝ) 1))) ∧
      ((‖∫ s in Set.Ioc (0 : ℝ) 1, G s‖ ^ 2 : ℝ) : ℂ) =
        ∫ z, ⟪G z.1, G z.2⟫_ℂ ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hint : Integrable G (volume.restrict (Set.Ioc (0 : ℝ) 1)) := hG.integrableOn_Ioc
  have hQ : Integrable (fun z : ℝ × ℝ => ⟪G z.1, G z.2⟫_ℂ)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Integrable.of_bound ((hG.comp continuous_fst).inner
      (hG.comp continuous_snd)).aestronglyMeasurable (C * C) (.of_forall fun z => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hC _) (hC _) (norm_nonneg _) hC0)
  refine ⟨hQ, ?_⟩
  set b := ∫ s in Set.Ioc (0 : ℝ) 1, G s with hb
  rw [integral_prod _ hQ]
  have h₁ (s : ℝ) : ∫ r in Set.Ioc (0 : ℝ) 1, ⟪G s, G r⟫_ℂ = (starRingEnd ℂ) ⟪b, G s⟫_ℂ := by
    rw [integral_inner hint (G s), inner_conj_symm]
  simp only [h₁]
  rw [integral_conj, integral_inner hint b, inner_self_eq_norm_sq_to_K]
  simp

/-- The kernel `∫₀¹ exp(-i c s) ds`. -/
noncomputable def drudeKernel (c : ℝ) : ℂ := ∫ s in Set.Ioc (0 : ℝ) 1, drudePhase c s

theorem drude_kernel_zero : drudeKernel 0 = 1 := by
  simp [drudeKernel, drudePhase]

theorem drude_norm_kernel_le_one (c : ℝ) : ‖drudeKernel c‖ ≤ 1 := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc (0 : ℝ) 1)
    (f := drudePhase c) (C := 1) (by simp) (fun s _ => (drude_norm_phase c s).le)
  rw [drudeKernel]
  simpa using h

theorem drude_norm_kernel_le {c : ℝ} (hc : c ≠ 0) : ‖drudeKernel c‖ ≤ 2 / |c| := by
  have hc' : -(Complex.I * c) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hc))
  have h : drudeKernel c = (drudePhase c 1 - drudePhase c 0) / (-(Complex.I * c)) := by
    rw [drudeKernel, ← intervalIntegral.integral_of_le zero_le_one]
    have h := integral_exp_mul_complex (a := 0) (b := 1) hc'
    simp only [drudePhase, ← neg_mul] at h ⊢
    exact h
  rw [h, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [drude_norm_phase, drude_norm_phase]
  norm_num

theorem drude_inner_measurable (G : Disorder d → ℝ → State d) (hG : ∀ ω, Continuous (G ω))
    (hm : ∀ s x, Measurable fun ω => G ω s x) :
    StronglyMeasurable (Function.uncurry
      fun (ω : Disorder d) (z : ℝ × ℝ) => ⟪G ω z.1, G ω z.2⟫_ℂ) := by
  have hz (z : ℝ × ℝ) : StronglyMeasurable fun ω : Disorder d => ⟪G ω z.1, G ω z.2⟫_ℂ := by
    refine Measurable.stronglyMeasurable ?_
    simp_rw [lp.inner_eq_tsum, RCLike.inner_apply]
    exact Measurable.tsum fun x => (hm z.2 x).mul
      (Complex.continuous_conj.measurable.comp (hm z.1 x))
  have h := stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := fun (z : ℝ × ℝ) (ω : Disorder d) => ⟪G ω z.1, G ω z.2⟫_ℂ)
    (fun ω => ((hG ω).comp continuous_fst).inner ((hG ω).comp continuous_snd)) hz
  exact h.comp_measurable measurable_swap

section Mean

variable (g : ℝ) (F : ℝ → ℂ) (l : Fin d) (t : ℝ)

/-- The integrand `U_{-ts} v_l U_{ts} F(H) e₀` of the time average. -/
noncomputable def drudeFlow (ω : Disorder d) (s : ℝ) : State d :=
  evol (hamiltonian g ω) (-(t * s)) (velocityOp l (evol (hamiltonian g ω) (t * s)
    (filterOp F (hamiltonian g ω) (delta 0))))

theorem drude_flow_cont (ω : Disorder d) : Continuous (drudeFlow g F l t ω) :=
  (drude_flow_continuous (hamiltonian g ω) (velocityOp l)
    (filterOp F (hamiltonian g ω) (delta 0))).comp (continuous_const.mul continuous_id)

variable {F} (hF : IsTestFunction F)
include hF

theorem drude_wave_field : DrudeField fun ω : Disorder d =>
    evol (hamiltonian g ω) t * filterOp F (hamiltonian g ω) := by
  obtain ⟨C, hC⟩ := hF.smooth.continuous.bounded_above_of_compact_support hF.compact
  exact (drude_field_evol g t).mul (drude_field_filter g hF.smooth.continuous hC)

theorem drude_wave_measurable (x : Site d) : Measurable fun ω => wave g F t ω x :=
  (drude_wave_field g t hF).1.meas_entry x 0

theorem drude_flow_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω s, ‖drudeFlow g F l t ω s‖ ≤ C := by
  obtain ⟨K, hK, h⟩ := drude_wave_bounds g F hF l
  refine ⟨2 * K, by positivity, fun ω s => ?_⟩
  have hA := hamiltonian_isSelfAdjoint g ω
  rw [drudeFlow, norm_evol_apply hA]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (drude_norm_velocity_le l) _).trans ?_
  rw [norm_evol_apply hA]
  linarith [(h ω 0).1]

theorem drude_flow_measurable (s : ℝ) (x : Site d) :
    Measurable fun ω => drudeFlow g F l t ω s x :=
  ((drude_field_evol g (-(t * s))).mul
    ((drude_field_velocity l).mul (drude_wave_field g (t * s) hF))).1.meas_entry x 0

theorem drude_corr_measurable : StronglyMeasurable (Function.uncurry
    fun (ω : Disorder d) (z : ℝ × ℝ) => ⟪drudeFlow g F l t ω z.1, drudeFlow g F l t ω z.2⟫_ℂ) :=
  drude_inner_measurable (drudeFlow g F l t) (drude_flow_cont g F l t)
    (drude_flow_measurable g l t hF)

theorem drude_mean_sq_eq (ω : Disorder d) :
    ((‖drudeMean (hamiltonian g ω) l (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2 : ℝ) : ℂ) =
      ∫ z, ⟪drudeFlow g F l t ω z.1, drudeFlow g F l t ω z.2⟫_ℂ
        ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  obtain ⟨C, _, hC⟩ := drude_flow_bound g l t hF
  exact (drude_norm_sq_integral (drude_flow_cont g F l t ω) (hC ω)).2

theorem drude_mean_sq_measurable : Measurable fun ω : Disorder d =>
    ‖drudeMean (hamiltonian g ω) l (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2 := by
  have h := (drude_corr_measurable g l t hF).integral_prod_right
    (ν := (volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)))
  have he : (fun ω : Disorder d =>
      ‖drudeMean (hamiltonian g ω) l (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2) =
      fun ω => (∫ z, ⟪drudeFlow g F l t ω z.1, drudeFlow g F l t ω z.2⟫_ℂ
        ∂((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioc (0 : ℝ) 1)))).re := by
    funext ω
    rw [← drude_mean_sq_eq g l t hF ω, Complex.ofReal_re]
  rw [he]
  exact Complex.measurable_re.comp h.measurable

/-- The averaged square of the time average, as an integral of the current measure. -/
theorem drude_mean_sq_integral (m : Measure (ℝ × ℝ)) (hm : IsCurrentMeasure (d := d) g l m) {N : ℝ}
    (hN : 2 * d + |g| ≤ N) :
    ∫ ω, ‖drudeMean (hamiltonian g ω) l (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2
        ∂disorder d =
      ∫ p, drudeCut N p.1 * ‖F p.2‖ ^ 2 * ‖drudeKernel (t * (p.1 - p.2))‖ ^ 2 ∂m := by
  have hmf : IsFiniteMeasure m := hm.finite
  have hFc : Continuous F := hF.smooth.continuous
  obtain ⟨C, hC0, hC⟩ := drude_flow_bound g l t hF
  obtain ⟨CF, hCF⟩ := hFc.bounded_above_of_compact_support hF.compact
  have hCF0 : 0 ≤ CF := (norm_nonneg _).trans (hCF 0)
  set ρ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1) with hρ
  have hint : Integrable (Function.uncurry fun (ω : Disorder d) (z : ℝ × ℝ) =>
      ⟪drudeFlow g F l t ω z.1, drudeFlow g F l t ω z.2⟫_ℂ) ((disorder d).prod (ρ.prod ρ)) := by
    refine Integrable.of_bound (drude_corr_measurable g l t hF).aestronglyMeasurable (C * C)
      (.of_forall fun q => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hC _ _) (hC _ _) (norm_nonneg _) hC0)
  let Φ : ℝ × ℝ → ℝ × ℝ → ℂ := fun z p => ((drudeCut N p.1 : ℝ) : ℂ) *
    drudePhase (t * z.1 - t * z.2) p.1 *
      (drudePhase (t * z.2 - t * z.1) p.2 * (F p.2 * (starRingEnd ℂ) (F p.2)))
  have hΦc : Continuous (Function.uncurry Φ) := by
    have h₁ : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => ((drudeCut N q.2.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((drude_cut_continuous N).comp (by fun_prop))
    have h₂ : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => F q.2.2 := hFc.comp (by fun_prop)
    have h₃ : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) => (starRingEnd ℂ) (F q.2.2) :=
      Complex.continuous_conj.comp h₂
    unfold Φ Function.uncurry drudePhase
    fun_prop
  have hΦi : Integrable (Function.uncurry Φ) ((ρ.prod ρ).prod m) := by
    refine Integrable.of_bound hΦc.aestronglyMeasurable (CF * CF) (.of_forall fun q => ?_)
    change ‖((drudeCut N q.2.1 : ℝ) : ℂ) * _ * (_ * (F q.2.2 * (starRingEnd ℂ) (F q.2.2)))‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, norm_mul, drude_norm_phase, drude_norm_phase,
      RCLike.norm_conj, mul_one, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (drude_cut_nonneg _ _)]
    refine (mul_le_of_le_one_left (by positivity) (drude_cut_le_one _ _)).trans ?_
    exact mul_le_mul (hCF _) (hCF _) (norm_nonneg _) hCF0
  have hker (p : ℝ × ℝ) : ∫ z, Φ z p ∂(ρ.prod ρ) =
      ((drudeCut N p.1 * ‖F p.2‖ ^ 2 * ‖drudeKernel (t * (p.1 - p.2))‖ ^ 2 : ℝ) : ℂ) := by
    have h₁ (z : ℝ × ℝ) : Φ z p = (((drudeCut N p.1 * ‖F p.2‖ ^ 2 : ℝ) : ℂ) *
        drudePhase (t * (p.1 - p.2)) z.1) *
          (starRingEnd ℂ) (drudePhase (t * (p.1 - p.2)) z.2) := by
      have hc : (starRingEnd ℂ) (drudePhase (t * (p.1 - p.2)) z.2) =
          drudePhase (-(t * (p.1 - p.2))) z.2 := by
        rw [drudePhase, drudePhase, ← Complex.exp_conj]
        simp
      have he : drudePhase (t * z.1 - t * z.2) p.1 * drudePhase (t * z.2 - t * z.1) p.2 =
          drudePhase (t * (p.1 - p.2)) z.1 * drudePhase (-(t * (p.1 - p.2))) z.2 := by
        simp only [drudePhase, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hf : F p.2 * (starRingEnd ℂ) (F p.2) = ((‖F p.2‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']
        push_cast
        rfl
      rw [hc]
      change ((drudeCut N p.1 : ℝ) : ℂ) * _ * (_ * (F p.2 * (starRingEnd ℂ) (F p.2))) = _
      rw [hf]
      push_cast
      linear_combination ((drudeCut N p.1 : ℝ) : ℂ) * ((‖F p.2‖ : ℝ) : ℂ) ^ 2 * he
    simp only [h₁]
    rw [integral_prod_mul (μ := ρ) (ν := ρ)
      (fun s => ((drudeCut N p.1 * ‖F p.2‖ ^ 2 : ℝ) : ℂ) * drudePhase (t * (p.1 - p.2)) s)
      (fun s => (starRingEnd ℂ) (drudePhase (t * (p.1 - p.2)) s)), integral_const_mul,
      integral_conj]
    change _ * drudeKernel _ * (starRingEnd ℂ) (drudeKernel _) = _
    rw [mul_assoc, Complex.mul_conj']
    push_cast
    rfl
  have hmain : ((∫ ω, ‖drudeMean (hamiltonian g ω) l
        (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2 ∂disorder d : ℝ) : ℂ) =
      ((∫ p, drudeCut N p.1 * ‖F p.2‖ ^ 2 * ‖drudeKernel (t * (p.1 - p.2))‖ ^ 2 ∂m : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    simp only [drude_mean_sq_eq g l t hF, ← hker]
    rw [integral_integral_swap hint, ← integral_integral_swap hΦi]
    refine integral_congr_ae (.of_forall fun z => ?_)
    exact drude_correlation g F hF l m hm hN (t * z.1) (t * z.2)
  exact Complex.ofReal_injective hmain

end Mean

theorem drude_mean_tendsto (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F) (l : Fin d)
    (m : Measure (ℝ × ℝ)) (hm : IsCurrentMeasure (d := d) g l m) :
    Tendsto (fun t : ℝ => ∫ ω, ‖drudeMean (hamiltonian g ω) l
      (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2 ∂disorder d) atTop
        (𝓝 (∫ p in {p : ℝ × ℝ | p.1 = p.2}, ‖F p.2‖ ^ 2 ∂m)) := by
  have hmf : IsFiniteMeasure m := hm.finite
  have hFc : Continuous F := hF.smooth.continuous
  obtain ⟨CF, hCF⟩ := hFc.bounded_above_of_compact_support hF.compact
  obtain ⟨R, hR⟩ := hF.compact.isCompact.isBounded.exists_norm_le
  have hN : 2 * (d : ℝ) + |g| ≤ max (2 * d + |g|) R := le_max_left _ _
  set N := max (2 * (d : ℝ) + |g|) R with hNdef
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  simp_rw [fun t => drude_mean_sq_integral g l t hF m hm hN]
  rw [← integral_indicator hS]
  have hkc : Measurable drudeKernel := by
    have h : StronglyMeasurable fun q : ℝ × ℝ => drudePhase q.1 q.2 := by
      refine Continuous.stronglyMeasurable ?_
      unfold drudePhase
      fun_prop
    exact (h.integral_prod_right (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))).measurable
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => CF ^ 2)
    (.of_forall fun t => ?_) (.of_forall fun t => .of_forall fun p => ?_) (integrable_const _)
    (.of_forall fun p => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact (((drude_cut_continuous N).measurable.comp measurable_fst).mul
      ((hFc.measurable.comp measurable_snd).norm.pow_const 2)).mul
        ((hkc.comp ((measurable_fst.sub measurable_snd).const_mul t)).norm.pow_const 2)
  · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (drude_cut_nonneg _ _) (sq_nonneg _))
      (sq_nonneg _))]
    have h₁ : ‖drudeKernel (t * (p.1 - p.2))‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (drude_norm_kernel_le_one _)
    have h₂ : ‖F p.2‖ ^ 2 ≤ CF ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hCF _) 2
    refine (mul_le_of_le_one_right (mul_nonneg (drude_cut_nonneg _ _) (sq_nonneg _)) h₁).trans ?_
    exact (mul_le_of_le_one_left (sq_nonneg _) (drude_cut_le_one _ _)).trans h₂
  · by_cases hp : p.1 = p.2
    · rw [Set.indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 = p.2} from hp)]
      refine tendsto_const_nhds.congr fun t => ?_
      rw [hp, sub_self, mul_zero, drude_kernel_zero, norm_one, one_pow, mul_one]
      by_cases hF0 : F p.2 = 0
      · simp [hF0]
      · have hmem : p.2 ∈ tsupport F := subset_tsupport F hF0
        rw [drude_cut_eq_one ((hR _ hmem).trans (le_max_right _ _)), one_mul]
    · rw [Set.indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 = p.2} from hp)]
      have hc : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hp
      have hk : Tendsto (fun t : ℝ => drudeKernel (t * (p.1 - p.2))) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun t : ℝ => 2 / |p.1 - p.2| * t⁻¹) ?_ ?_
        · filter_upwards [eventually_gt_atTop 0] with t ht
          refine (drude_norm_kernel_le (mul_ne_zero ht.ne' hc)).trans_eq ?_
          rw [abs_mul, abs_of_pos ht]
          field_simp
        · simpa using tendsto_inv_atTop_zero.const_mul (2 / |p.1 - p.2|)
      simpa using (hk.norm.pow 2).const_mul (drudeCut N p.1 * ‖F p.2‖ ^ 2)

theorem eq_7_2_ballistic_proof (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (l : Fin d) (m : Measure (ℝ × ℝ)) (hm : IsCurrentMeasure (d := d) g l m) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * ∫ ω, ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2
        ∂disorder d) atTop (𝓝 (∫ p in {p : ℝ × ℝ | p.1 = p.2}, ‖F p.2‖ ^ 2 ∂m)) := by
  obtain ⟨K, hK, h⟩ := drude_second_vs_mean g F hF l
  have hmain := drude_mean_tendsto g F hF l m hm
  set a : ℝ → ℝ := fun t => (t ^ 2)⁻¹ * ∫ ω, ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2
    ∂disorder d with ha
  set b : ℝ → ℝ := fun t => ∫ ω, ‖drudeMean (hamiltonian g ω) l
    (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2 ∂disorder d with hb
  have hdiff : Tendsto (fun t => a t - b t) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => K / t * (4 * K + K / t)) atTop (𝓝 0) := by
      have h₁ : Tendsto (fun t : ℝ => K / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      simpa using h₁.mul (h₁.const_add (4 * K))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hmb : ∀ ω : Disorder d, ‖drudeMean (hamiltonian g ω) l
        (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2 ≤ (2 * K) ^ 2 := fun ω =>
      pow_le_pow_left₀ (norm_nonneg _) ((drude_norm_mean_le (hamiltonian_isSelfAdjoint g ω) l _
        t).trans (by linarith [(h ω t).1])) 2
    have hbi : Integrable (fun ω : Disorder d => ‖drudeMean (hamiltonian g ω) l
        (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2) (disorder d) := by
      refine Integrable.of_bound (drude_mean_sq_measurable g l t hF).aestronglyMeasurable
        ((2 * K) ^ 2) (.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hmb ω
    have hai : Integrable (fun ω : Disorder d => (t ^ 2)⁻¹ * ∑' x : Site d,
        (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2) (disorder d) := by
      refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_)
        (K / t * (4 * K + K / t) + (2 * K) ^ 2) (.of_forall fun ω => ?_)
      · exact (Measurable.tsum fun x =>
          ((drude_wave_measurable g t hF x).norm.pow_const 2).const_mul _).const_mul _
      · have h₁ := (h ω t).2.2 ht
        have h₂ := abs_sub_abs_le_abs_sub ((t ^ 2)⁻¹ * ∑' x : Site d,
          (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2) (‖drudeMean (hamiltonian g ω) l
            (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2)
        rw [abs_of_nonneg (sq_nonneg ‖drudeMean (hamiltonian g ω) l _ t‖)] at h₂
        rw [Real.norm_eq_abs]
        linarith [hmb ω]
    have he : a t - b t = ∫ ω, ((t ^ 2)⁻¹ * ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2 -
        ‖drudeMean (hamiltonian g ω) l (filterOp F (hamiltonian g ω) (delta 0)) t‖ ^ 2)
          ∂disorder d := by
      rw [integral_sub hai hbi, integral_const_mul]
    rw [he]
    have hle := norm_integral_le_of_norm_le_const (μ := disorder d) (.of_forall fun ω =>
      ((Real.norm_eq_abs _).trans_le ((h ω t).2.2 ht)))
    simpa using hle
  simpa using hdiff.add hmain

/-! ## The diagonal mass -/

section Mass

variable (g : ℝ) {F : ℝ → ℂ} (hF : IsTestFunction F)
include hF

omit hF in
theorem drude_norm_wave (t : ℝ) (ω : Disorder d) :
    ‖wave g F t ω‖ = ‖filterOp F (hamiltonian g ω) (delta 0)‖ :=
  norm_evol_apply (hamiltonian_isSelfAdjoint g ω) t _

omit hF in
theorem drude_indicator_summable (D : Set (Site d)) (ψ : State d) :
    Summable (D.indicator fun x => ‖ψ x‖ ^ 2) := (summable_sq ψ).indicator D

theorem drude_mass_measurable (D : Set (Site d)) (t : ℝ) : Measurable fun ω : Disorder d =>
    ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x := by
  classical
  refine Measurable.tsum fun x => ?_
  by_cases hx : x ∈ D
  · simp only [Set.indicator_of_mem hx]
    exact (drude_wave_measurable g t hF x).norm.pow_const 2
  · simp only [Set.indicator_of_notMem hx]
    exact measurable_const

omit hF in
theorem drude_mass_le (D : Set (Site d)) (t : ℝ) (ω : Disorder d) :
    ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x ≤
      ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 := by
  rw [← drude_norm_wave g t ω, norm_sq_eq_tsum]
  exact (drude_indicator_summable D _).tsum_le_tsum
    (Set.indicator_le_self' fun x _ => sq_nonneg _) (summable_sq _)

theorem drude_mass_bound [Nonempty (Fin d)] : ∃ K : ℝ, 0 ≤ K ∧ ∀ ω : Disorder d,
    ‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 ≤ K := by
  obtain ⟨K, hK, h⟩ := drude_wave_bounds g F hF (Classical.arbitrary (Fin d))
  exact ⟨K ^ 2, sq_nonneg K, fun ω => pow_le_pow_left₀ (norm_nonneg _) (h ω 0).1 2⟩

theorem drude_mass_integrable [Nonempty (Fin d)] (D : Set (Site d)) (t : ℝ) :
    Integrable (fun ω : Disorder d => ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x)
      (disorder d) := by
  obtain ⟨K, _, h⟩ := drude_mass_bound (d := d) g hF
  refine Integrable.of_bound (drude_mass_measurable g hF D t).aestronglyMeasurable K
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (tsum_nonneg (Set.indicator_nonneg fun x _ => sq_nonneg _))]
  exact (drude_mass_le g D t ω).trans (h ω)

/-- The averaged mass in a set of sites is the sum of the averaged masses of the sites. -/
theorem drude_mass_hasSum [Nonempty (Fin d)] (D : Set (Site d)) (t : ℝ) :
    HasSum (D.indicator (avgLaw (d := d) g F t)) ((avgMass d g F)⁻¹ *
      ∫ ω, ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x ∂disorder d) := by
  have h := hasSum_integral_of_dominated_convergence (μ := disorder d)
    (F := fun (x : Site d) (ω : Disorder d) => D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x)
    (f := fun ω => ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x)
    (fun x ω => D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x) (fun x => ?_)
    (fun x => .of_forall fun ω => ?_) (.of_forall fun ω => drude_indicator_summable D _)
    (drude_mass_integrable g hF D t)
    (.of_forall fun ω => (drude_indicator_summable D (wave g F t ω)).hasSum)
  · refine (h.mul_left (avgMass d g F)⁻¹).congr_fun fun x => ?_
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx]
      rfl
    · simp only [Set.indicator_of_notMem hx, integral_zero, mul_zero]
  · by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx]
      exact ((drude_wave_measurable g t hF x).norm.pow_const 2).aestronglyMeasurable
    · simp only [Set.indicator_of_notMem hx]
      exact aestronglyMeasurable_const
  · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun x _ => sq_nonneg _) x)]

omit hF in
theorem drude_avgLaw_nonneg (t : ℝ) (x : Site d) : 0 ≤ avgLaw g F t x :=
  mul_nonneg (inv_nonneg.2 (integral_nonneg fun _ => sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _)

theorem drude_avgLaw_continuous [Nonempty (Fin d)] (x : Site d) :
    Continuous fun t => avgLaw g F t x := by
  obtain ⟨K, _, h⟩ := drude_mass_bound (d := d) g hF
  refine continuous_const.mul (continuous_of_dominated (bound := fun _ => K)
    (fun t => ((drude_wave_measurable g t hF x).norm.pow_const 2).aestronglyMeasurable)
    (fun t => .of_forall fun ω => ?_) (integrable_const K) (.of_forall fun ω => ?_))
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine le_trans ?_ (h ω)
    rw [← drude_norm_wave g t ω]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le _ x) 2
  · have hc : Continuous fun t => wave g F t ω x :=
      (lp.lipschitzWith_one_eval (E := fun _ : Site d => ℂ) 2 x).continuous.comp
        ((continuous_evol (A := hamiltonian g ω)).clm_apply continuous_const)
    exact hc.norm.pow 2

theorem drude_mass_le_avg [Nonempty (Fin d)] (D : Set (Site d)) (t : ℝ) :
    ∫ ω, ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x ∂disorder d ≤ avgMass d g F := by
  refine integral_mono (drude_mass_integrable g hF D t) ?_ (drude_mass_le g D t)
  have hu := drude_mass_integrable g hF (Set.univ : Set (Site d)) t
  simp only [Set.indicator_univ, ← norm_sq_eq_tsum, drude_norm_wave g t] at hu
  exact hu

theorem drude_siteMass_eq [Nonempty (Fin d)] (D : Set (Site d)) (t : ℝ) :
    siteMass (avgLaw (d := d) g F t) D = (avgMass d g F)⁻¹ *
      ∫ ω, ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x ∂disorder d :=
  (drude_mass_hasSum g hF D t).tsum_eq

theorem drude_siteMass_le_one [Nonempty (Fin d)] (D : Set (Site d)) (t : ℝ) :
    siteMass (avgLaw (d := d) g F t) D ≤ 1 := by
  rw [drude_siteMass_eq g hF]
  have h0 : 0 ≤ avgMass d g F := integral_nonneg fun _ => sq_nonneg _
  exact (mul_le_mul_of_nonneg_left (drude_mass_le_avg g hF D t) (inv_nonneg.2 h0)).trans
    inv_mul_le_one

/-- A lower bound for the mass at all times in `[1/η, 2/η]` gives one for the Abel average. -/
theorem drude_abel_lower [Nonempty (Fin d)] (D : Set (Site d)) {η c : ℝ} (hη : 0 < η)
    (hc : ∀ t ∈ Set.Icc η⁻¹ (2 * η⁻¹), c ≤ siteMass (avgLaw (d := d) g F t) D) :
    2 * Real.exp (-4) * c ≤ siteMass (abelLaw (d := d) g F η) D := by
  let q : ℝ → ℝ := fun t => siteMass (avgLaw (d := d) g F t) D
  have hterm (x : Site d) : Measurable fun t => D.indicator (avgLaw (d := d) g F t) x := by
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx]
      exact (drude_avgLaw_continuous g hF x).measurable
    · simp only [Set.indicator_of_notMem hx]
      exact measurable_const
  have hterm0 (t : ℝ) (x : Site d) : 0 ≤ D.indicator (avgLaw (d := d) g F t) x :=
    Set.indicator_nonneg (fun x _ => drude_avgLaw_nonneg g t x) x
  have hqm : Measurable q := Measurable.tsum hterm
  have hq0 (t : ℝ) : 0 ≤ q t := tsum_nonneg (hterm0 t)
  have hexp : IntegrableOn (fun t : ℝ => Real.exp (-(2 * η * t))) (Set.Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -(2 * η)) (by linarith) 0
  have hwm : Measurable fun t : ℝ => Real.exp (-(2 * η * t)) := by fun_prop
  have hqi : IntegrableOn (fun t : ℝ => Real.exp (-(2 * η * t)) * q t) (Set.Ioi 0) := by
    refine Integrable.mono' hexp (hwm.mul hqm).aestronglyMeasurable (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hq0 t))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (drude_siteMass_le_one g hF D t)
  have hs (t : ℝ) : HasSum (fun x => Real.exp (-(2 * η * t)) *
      D.indicator (avgLaw (d := d) g F t) x) (Real.exp (-(2 * η * t)) * q t) :=
    (drude_mass_hasSum g hF D t).summable.hasSum.mul_left _
  have hsum := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun (x : Site d) (t : ℝ) => Real.exp (-(2 * η * t)) *
      D.indicator (avgLaw (d := d) g F t) x) (f := fun t => Real.exp (-(2 * η * t)) * q t)
    (fun x t => Real.exp (-(2 * η * t)) * D.indicator (avgLaw (d := d) g F t) x)
    (fun x => (hwm.mul (hterm x)).aestronglyMeasurable)
    (fun x => .of_forall fun t => (Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (hterm0 t x))).le)
    (.of_forall fun t => (hs t).summable) (by
      simp only [(hs _).tsum_eq]
      exact hqi)
    (.of_forall hs)
  have hmass : siteMass (abelLaw (d := d) g F η) D =
      2 * η * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * η * t)) * q t := by
    rw [← (hsum.mul_left (2 * η)).tsum_eq, siteMass]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ D
    · simp only [Set.indicator_of_mem hx]
      rfl
    · simp only [Set.indicator_of_notMem hx, mul_zero, integral_zero]
  have hsub : Set.Icc η⁻¹ (2 * η⁻¹) ⊆ Set.Ioi 0 := fun t ht =>
    lt_of_lt_of_le (inv_pos.2 hη) ht.1
  have hηi : 0 < η⁻¹ := inv_pos.2 hη
  have hlow : η⁻¹ * (Real.exp (-4) * c) ≤
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * η * t)) * q t := by
    calc η⁻¹ * (Real.exp (-4) * c) = ∫ _t in Set.Icc η⁻¹ (2 * η⁻¹), Real.exp (-4) * c := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          ring
      _ ≤ ∫ t in Set.Icc η⁻¹ (2 * η⁻¹), Real.exp (-(2 * η * t)) * q t := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) (hqi.mono_set hsub)
            measurableSet_Icc fun t ht => ?_
          have h₁ : Real.exp (-4) ≤ Real.exp (-(2 * η * t)) := by
            refine Real.exp_le_exp.2 ?_
            have h₂ : η * t ≤ 2 := by
              calc η * t ≤ η * (2 * η⁻¹) := by gcongr; exact ht.2
                _ = 2 := by field_simp
            linarith
          exact (mul_le_mul_of_nonneg_left (hc t ht) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right h₁ (hq0 t))
      _ ≤ _ := setIntegral_mono_set hqi
          (.of_forall fun t => mul_nonneg (Real.exp_pos _).le (hq0 t)) hsub.eventuallyLE
  rw [hmass]
  calc 2 * Real.exp (-4) * c = 2 * η * (η⁻¹ * (Real.exp (-4) * c)) := by field_simp
    _ ≤ _ := by gcongr

end Mass

/-- The second moment split over a set of sites. -/
theorem drude_split (l : Fin d) (D : Set (Site d)) (ψ : State d) {r δ t : ℝ} (hr : 0 ≤ r)
    (hδ : 0 < δ) (ht : 0 < t) (hD : ∀ x, x ∉ D → (x l : ℝ) ^ 2 ≤ r)
    (h2 : Summable fun x : Site d => (x l : ℝ) ^ 2 * ‖ψ x‖ ^ 2)
    (h4 : Summable fun x : Site d => (x l : ℝ) ^ 4 * ‖ψ x‖ ^ 2) :
    ∑' x : Site d, (x l : ℝ) ^ 2 * ‖ψ x‖ ^ 2 ≤ r * ‖ψ‖ ^ 2 +
      δ / t ^ 2 * ∑' x : Site d, (x l : ℝ) ^ 4 * ‖ψ x‖ ^ 2 +
        t ^ 2 / (4 * δ) * ∑' x, D.indicator (fun x => ‖ψ x‖ ^ 2) x := by
  have s₁ := (summable_sq ψ).mul_left r
  have s₂ := h4.mul_left (δ / t ^ 2)
  have s₃ := (drude_indicator_summable D ψ).mul_left (t ^ 2 / (4 * δ))
  rw [norm_sq_eq_tsum, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← s₁.tsum_add s₂, ← (s₁.add s₂).tsum_add s₃]
  refine h2.tsum_le_tsum (fun x => ?_) ((s₁.add s₂).add s₃)
  have hp : 0 ≤ ‖ψ x‖ ^ 2 := sq_nonneg _
  have hx4 : 0 ≤ δ / t ^ 2 * ((x l : ℝ) ^ 4 * ‖ψ x‖ ^ 2) := by positivity
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx]
    have h : (x l : ℝ) ^ 2 ≤ δ / t ^ 2 * (x l : ℝ) ^ 4 + t ^ 2 / (4 * δ) := by
      have hid : δ / t ^ 2 * (x l : ℝ) ^ 4 + t ^ 2 / (4 * δ) - (x l : ℝ) ^ 2 =
          (2 * δ * (x l : ℝ) ^ 2 - t ^ 2) ^ 2 / (4 * δ * t ^ 2) := by
        field_simp
        ring
      have hpos : 0 ≤ (2 * δ * (x l : ℝ) ^ 2 - t ^ 2) ^ 2 / (4 * δ * t ^ 2) := by positivity
      linarith
    have h' := mul_le_mul_of_nonneg_right h hp
    have h0 : 0 ≤ r * ‖ψ x‖ ^ 2 := mul_nonneg hr hp
    linarith
  · rw [Set.indicator_of_notMem hx, mul_zero, add_zero]
    have h' := mul_le_mul_of_nonneg_right (hD x hx) hp
    linarith

theorem drude_coord_sq_le (l : Fin d) (x : Site d) : (x l : ℝ) ^ 2 ≤ ‖sitePoint x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h := Finset.single_le_sum (f := fun j => ‖(sitePoint x) j‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ l)
  refine le_trans (le_of_eq ?_) h
  change (x l : ℝ) ^ 2 = ‖(x l : ℝ)‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs]

/-- The averaged second moment at time `t ≥ 1`, split over a set of sites. -/
theorem drude_split_average (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F) (l : Fin d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Site d)) (r δ t : ℝ), 0 ≤ r → 0 < δ → 1 ≤ t →
      (∀ x, x ∉ D → (x l : ℝ) ^ 2 ≤ r) →
        (t ^ 2)⁻¹ * ∫ ω, ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2 ∂disorder d ≤
          r / t ^ 2 * C + δ * C + (4 * δ)⁻¹ *
            ∫ ω, ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x ∂disorder d := by
  have hne : Nonempty (Fin d) := ⟨l⟩
  obtain ⟨C₄, h₄⟩ := fourth_moment_proof g F hF l
  obtain ⟨K, hK, hmass⟩ := drude_mass_bound (d := d) g hF
  obtain ⟨_, _, h₂⟩ := drude_second_vs_mean g F hF l
  have hC₄ : 0 ≤ C₄ := by
    have h := (h₄ (fun _ => ⟨0, by simp⟩) 0).2
    have h0 : 0 ≤ ∑' x : Site d, (x l : ℝ) ^ 4 * ‖wave g F 0 (fun _ => ⟨0, by simp⟩) x‖ ^ 2 :=
      tsum_nonneg fun x => by positivity
    simpa using h0.trans h
  refine ⟨K + 16 * C₄ + 1, by positivity, fun D r δ t hr hδ ht hD => ?_⟩
  have ht0 : 0 < t := by linarith
  have hpt (ω : Disorder d) : ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2 ≤
      (r * K + δ / t ^ 2 * (C₄ * (1 + |t|) ^ 4)) +
        t ^ 2 / (4 * δ) * ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x := by
    refine (drude_split l D (wave g F t ω) hr hδ ht0 hD (h₂ ω t).2.1 (h₄ ω t).1).trans ?_
    have h1 : ‖wave g F t ω‖ ^ 2 ≤ K := by
      rw [drude_norm_wave g t ω]
      exact hmass ω
    have h2 := (h₄ ω t).2
    gcongr
  have hi := drude_mass_integrable (d := d) g hF D t
  have hle : ∫ ω, ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2 ∂disorder d ≤
      (r * K + δ / t ^ 2 * (C₄ * (1 + |t|) ^ 4)) + t ^ 2 / (4 * δ) *
        ∫ ω, ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x ∂disorder d := by
    have h := integral_mono_of_nonneg (μ := disorder d)
      (.of_forall fun ω => tsum_nonneg fun x => by positivity)
      ((integrable_const _).add (hi.const_mul (t ^ 2 / (4 * δ)))) (.of_forall hpt)
    refine h.trans_eq ((integral_add (integrable_const _) (hi.const_mul _)).trans ?_)
    rw [integral_const_mul]
    simp
  set P := ∫ ω, ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x ∂disorder d with hP
  have ht4 : (1 + |t|) ^ 4 ≤ 16 * t ^ 4 := by
    rw [abs_of_pos ht0]
    calc (1 + t) ^ 4 ≤ (2 * t) ^ 4 := by gcongr; linarith
      _ = 16 * t ^ 4 := by ring
  calc _ ≤ (t ^ 2)⁻¹ * ((r * K + δ / t ^ 2 * (C₄ * (1 + |t|) ^ 4)) + t ^ 2 / (4 * δ) * P) := by
        gcongr
    _ ≤ (t ^ 2)⁻¹ * ((r * K + δ / t ^ 2 * (C₄ * (16 * t ^ 4))) + t ^ 2 / (4 * δ) * P) := by
        gcongr
    _ = r / t ^ 2 * K + δ * (16 * C₄) + (4 * δ)⁻¹ * P := by
        field_simp
    _ ≤ _ := by
        have h₁ : r / t ^ 2 * K ≤ r / t ^ 2 * (K + 16 * C₄ + 1) := by
          gcongr
          linarith
        have h₂ : δ * (16 * C₄) ≤ δ * (K + 16 * C₄ + 1) := by
          gcongr
          linarith
        linarith

/-- If the Abel averages have diffusive quantiles, then the ballistic limit vanishes. -/
theorem drude_ballistic_zero (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F) (l : Fin d)
    (habel : AbelQuantiles d g F) {L : ℝ} (hL : 0 ≤ L)
    (hlim : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * ∫ ω, ∑' x : Site d,
      (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2 ∂disorder d) atTop (𝓝 L)) : L = 0 := by
  by_contra hne
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hne)
  have hd : Nonempty (Fin d) := ⟨l⟩
  obtain ⟨C, hC, hsplit⟩ := drude_split_average g F hF l
  set δ := L / (8 * C) with hδdef
  have hδ : 0 < δ := by positivity
  have hM0 : 0 ≤ avgMass d g F := integral_nonneg fun _ => sq_nonneg _
  have hε : 0 < Real.exp (-4) * (avgMass d g F + 1)⁻¹ * (δ * L) := by positivity
  obtain ⟨a₀, ha₀, ha⟩ := habel _ hε
  have haa := ha (a₀ / 2) (by positivity) (by linarith)
  set a := a₀ / 2 with hadef
  have hapos : 0 < a := by positivity
  have hinv : Tendsto (fun η : ℝ => η⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds (half_lt_self hLpos)))
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, (a⁻¹) ^ 2 * C * η < L / 8 := by
    have h : Tendsto (fun η : ℝ => (a⁻¹) ^ 2 * C * η) (𝓝[>] 0) (𝓝 0) := by
      have h' : Tendsto (fun η : ℝ => (a⁻¹) ^ 2 * C * η) (𝓝 0) (𝓝 ((a⁻¹) ^ 2 * C * 0)) :=
        tendsto_id.const_mul _
      rw [mul_zero] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    exact h.eventually (gt_mem_nhds (by positivity))
  obtain ⟨η, hη1, hηT, hηs, hη0⟩ := (haa.and ((hinv.eventually
    (eventually_ge_atTop (max T 1))).and (hsmall.and self_mem_nhdsWithin))).exists
  have hη : 0 < η := hη0
  set D : Set (Site d) := {x | √η * ‖sitePoint x‖ ∉ Set.Icc a a⁻¹} with hD
  have hηi : max T 1 ≤ η⁻¹ := hηT
  have hP (t : ℝ) (ht : t ∈ Set.Icc η⁻¹ (2 * η⁻¹)) : δ * L ≤
      ∫ ω, ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x ∂disorder d := by
    have ht1 : 1 ≤ t := ((le_max_right T 1).trans hηi).trans ht.1
    have htT : T ≤ t := ((le_max_left T 1).trans hηi).trans ht.1
    have hr : ∀ x, x ∉ D → (x l : ℝ) ^ 2 ≤ (a⁻¹) ^ 2 / η := by
      intro x hx
      have hx' : √η * ‖sitePoint x‖ ∈ Set.Icc a a⁻¹ := not_not.1 hx
      refine (drude_coord_sq_le l x).trans ?_
      rw [le_div_iff₀ hη]
      have h := pow_le_pow_left₀ (by positivity) hx'.2 2
      rw [mul_pow, Real.sq_sqrt hη.le] at h
      linarith
    have h := (hT t htT).trans_le (hsplit D ((a⁻¹) ^ 2 / η) δ t (by positivity) hδ ht1 hr)
    set P := ∫ ω, ∑' x, D.indicator (fun x => ‖wave g F t ω x‖ ^ 2) x ∂disorder d with hPdef
    have ht0 : 0 < t := by linarith
    have hinvt : 1 ≤ η * t := by
      calc 1 = η * η⁻¹ := (mul_inv_cancel₀ hη.ne').symm
        _ ≤ η * t := by gcongr; exact ht.1
    have h₁ : (a⁻¹) ^ 2 / η / t ^ 2 * C ≤ (a⁻¹) ^ 2 * C * η := by
      rw [div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ (η * t) ^ 2 := one_le_pow₀ hinvt
      have h2 : 0 ≤ (a⁻¹) ^ 2 * C := by positivity
      calc (a⁻¹) ^ 2 * C ≤ (a⁻¹) ^ 2 * C * (η * t) ^ 2 := le_mul_of_one_le_right h2 h1
        _ = _ := by ring
    have h₂ : δ * C = L / 8 := by
      rw [hδdef]
      field_simp
    have h₃ : L / 4 ≤ (4 * δ)⁻¹ * P := by linarith
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h₃
    linarith
  have hM : 0 < avgMass d g F :=
    (by positivity : 0 < δ * L).trans_le ((hP η⁻¹ ⟨le_rfl, by linarith [inv_pos.2 hη]⟩).trans
      (drude_mass_le_avg g hF D η⁻¹))
  have hlow := drude_abel_lower g hF D (c := (avgMass d g F)⁻¹ * (δ * L)) hη fun t ht => by
    rw [drude_siteMass_eq g hF]
    exact mul_le_mul_of_nonneg_left (hP t ht) (inv_nonneg.2 hM0)
  have hfin := hlow.trans hη1
  have h₁ : (avgMass d g F + 1)⁻¹ ≤ (avgMass d g F)⁻¹ := inv_anti₀ hM (by linarith)
  have h₂ : Real.exp (-4) * (avgMass d g F + 1)⁻¹ * (δ * L) ≤
      Real.exp (-4) * (avgMass d g F)⁻¹ * (δ * L) := by gcongr
  have h₃ : 0 < Real.exp (-4) * (avgMass d g F)⁻¹ * (δ * L) := by positivity
  linarith

theorem drude_band_isOpen (d : ℕ) (e₂ : ℝ) : IsOpen (band d e₂) := by
  unfold band
  split_ifs
  · exact isOpen_Ioo
  · exact isOpen_Ioo

theorem drude_exists_filter (d : ℕ) (e₂ : ℝ) {E : ℝ} (hE : E ∈ band d e₂) :
    ∃ F : ℝ → ℂ, IsFilter d e₂ F ∧ ∃ r > 0, ∀ u ∈ Metric.ball E r, F u = 1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (drude_band_isOpen d e₂) E hE
  let f : ContDiffBump E := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨fun u => ((f u : ℝ) : ℂ), ⟨⟨?_, ?_⟩, ?_⟩, ε / 4, by positivity, fun u hu => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp f.contDiff
  · exact f.hasCompactSupport.comp_left (g := fun u : ℝ => (u : ℂ)) Complex.ofReal_zero
  · have h : tsupport (fun u => ((f u : ℝ) : ℂ)) ⊆ tsupport f := by
      refine closure_mono fun u hu => ?_
      simpa using hu
    refine h.trans (f.tsupport_eq.subset.trans ((Metric.closedBall_subset_ball ?_).trans hball))
    change ε / 2 < ε
    linarith
  · have h : f u = 1 := f.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)
    simp [h]

theorem thm_1_2_3_drude_proof (e₂ g : ℝ) (l : Fin d) (m : Measure (ℝ × ℝ))
    (hm : IsCurrentMeasure (d := d) g l m)
    (habel : ∀ F : ℝ → ℂ, IsFilter d e₂ F → F ≠ 0 → AbelQuantiles d g F) :
    m {p | p.1 = p.2 ∧ p.2 ∈ band d e₂} = 0 := by
  have hmf : IsFiniteMeasure m := hm.finite
  refine measure_null_of_locally_null _ fun p hp => ?_
  obtain ⟨F, hF, r, hr, hF1⟩ := drude_exists_filter d e₂ hp.2
  have hF0 : F ≠ 0 := fun h => by
    have h1 := hF1 p.2 (Metric.mem_ball_self hr)
    simp [h] at h1
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hzero := drude_ballistic_zero g F hF.toIsTestFunction l (habel F hF hF0)
    (integral_nonneg fun _ => sq_nonneg _) (eq_7_2_ballistic_proof g F hF.toIsTestFunction l m hm)
  have hFc : Continuous F := hF.smooth.continuous
  obtain ⟨C, hC⟩ := hFc.bounded_above_of_compact_support hF.compact
  have hint : Integrable (fun q : ℝ × ℝ => ‖F q.2‖ ^ 2) (m.restrict {p : ℝ × ℝ | p.1 = p.2}) := by
    refine Integrable.of_bound ((hFc.comp continuous_snd).norm.pow 2).aestronglyMeasurable (C ^ 2)
      (.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC _) 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).1 hzero
  have hae' := (ae_restrict_iff' hS).1 hae
  refine ⟨{q | q.1 = q.2 ∧ q.2 ∈ Metric.ball p.2 r}, ?_, ?_⟩
  · refine mem_nhdsWithin.2 ⟨Prod.snd ⁻¹' Metric.ball p.2 r,
      Metric.isOpen_ball.preimage continuous_snd, Metric.mem_ball_self hr, fun q hq => ?_⟩
    exact ⟨hq.2.1, hq.1⟩
  · refine measure_mono_null (fun q hq => ?_) (ae_iff.1 hae')
    intro hcon
    have h := hcon hq.1
    simp [hF1 q.2 hq.2] at h

end AndersonDiffusion
