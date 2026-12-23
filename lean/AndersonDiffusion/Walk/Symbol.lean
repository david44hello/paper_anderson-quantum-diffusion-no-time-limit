-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.RiemannSum
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Proposition 3.3: the second moment of one free flight

The densities `ρ` and `σ` of the free energy and of the squared velocity in one direction are given
as continuous functions on an open set `U` of energies. `symbol_quadratic` is the quadratic
behaviour (3.7) of `1 - F̂₀(k)` on the momentum grid, with an error that is uniform in the energy,
the damping and the size of the grid, if the side of the torus is at least `t₀⁻¹⁰`.
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- The Euclidean length of the momentum `2π n / L`, with representatives in `(-π, π]`. -/
noncomputable def gridLength {L : ℕ} (k : Fin d → ZMod L) : ℝ :=
  √(∑ j, (2 * Real.pi * ((k j).valMinAbs : ℝ) / L) ^ 2)

/-- `ρ` is continuous on `U` and is there the density of the law of the free energy `a(q)`, tested with
continuous functions with compact support in `U`. -/
def IsEnergyDensity (d : ℕ) (U : Set ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContinuousOn ρ U ∧ ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
    ∫ q, f (dispersion q) ∂momentum d = ∫ E in U, f E * ρ E

/-- `σ` is continuous on `U` and is there the density of `v_l(q)²` with respect to the free energy, for every
direction, tested with continuous functions with compact support in `U`. -/
def IsVelocityDensity (d : ℕ) (U : Set ℝ) (σ : ℝ → ℝ) : Prop :=
  ContinuousOn σ U ∧ ∀ l : Fin d, ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
    ∫ q, f (dispersion q) * (2 * Real.sin (q l)) ^ 2 ∂momentum d = ∫ E in U, f E * σ E

/-! ## Definitions and elementary bounds -/

private noncomputable def momVec {len : ℕ} (kk : Fin d → ZMod len) : Fin d → ℝ :=
  fun jj => 2 * Real.pi * ((kk jj).valMinAbs : ℝ) / len

private noncomputable def propSq (en' gam : ℝ) (qq : Fin d → ℝ) : ℝ :=
  ((dispersion qq - en') ^ 2 + gam ^ 2)⁻¹

private noncomputable def velDot (kk qq : Fin d → ℝ) : ℝ :=
  ∑ jj : Fin d, 2 * Real.sin (qq jj) * kk jj

private lemma sq_le_sq_of_abs_le {xx yy : ℝ} (hxy : |xx| ≤ yy) : xx ^ 2 ≤ yy ^ 2 := by
  have hyy : 0 ≤ yy := le_trans (abs_nonneg xx) hxy
  exact sq_le_sq.mpr (by rw [abs_of_nonneg hyy]; exact hxy)

private lemma abs_re_le_norm_local (zz : ℂ) : |zz.re| ≤ ‖zz‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg zz), Complex.sq_norm, Complex.normSq_apply]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma abs_im_le_norm_local (zz : ℂ) : |zz.im| ≤ ‖zz‖ := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg zz), Complex.sq_norm, Complex.normSq_apply]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma continuous_propSq (en' gam : ℝ) (hgam : 0 < gam) :
    Continuous (propSq (d := d) en' gam) :=
  (((filterbounds_continuous_dispersion.sub continuous_const).pow 2).add continuous_const).inv₀
    fun qq => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (dispersion qq - en')) (pow_pos hgam 2))

private lemma gridLength_sq {len : ℕ} (kk : Fin d → ZMod len) :
    gridLength kk ^ 2 = ∑ jj : Fin d, momVec kk jj ^ 2 := by
  rw [gridLength]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma gridLength_nonneg {len : ℕ} (kk : Fin d → ZMod len) : 0 ≤ gridLength kk :=
  Real.sqrt_nonneg _

private lemma eq_zero_of_gridLength_eq_zero {len : ℕ} [NeZero len] (kk : Fin d → ZMod len)
    (hk0 : gridLength kk = 0) : kk = 0 := by
  have hsum0 : ∑ jj : Fin d, momVec kk jj ^ 2 = 0 := by
    rw [← gridLength_sq, hk0, zero_pow two_ne_zero]
  have hlen : (len : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne len)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  funext jj
  have hterm0 : momVec kk jj ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 jj (Finset.mem_univ jj)
  have hmv0 : momVec kk jj = 0 := sq_eq_zero_iff.mp hterm0
  have hval0 : ((kk jj).valMinAbs : ℝ) = 0 := by
    unfold momVec at hmv0
    have hmul : 2 * Real.pi * ((kk jj).valMinAbs : ℝ) = 0 :=
      (div_eq_zero_iff.mp hmv0).resolve_right hlen
    exact (mul_eq_zero.mp hmul).resolve_left hpi
  have hint0 : (kk jj).valMinAbs = 0 := by exact_mod_cast hval0
  rw [← ZMod.coe_valMinAbs (kk jj), hint0, Int.cast_zero]
  rfl

private lemma gridPoint_sub_periodic {len : ℕ} [NeZero len] (qq kk : Fin d → ZMod len) :
    ∀ jj : Fin d, ∃ mm : ℤ,
      gridPoint (qq - kk) jj = (gridPoint qq - momVec kk) jj + (mm : ℝ) * (2 * Real.pi) := by
  intro jj
  let zz : ℤ := ((qq jj - kk jj).val : ℤ) - (((qq jj).val : ℤ) - (kk jj).valMinAbs)
  have hz0 : (zz : ZMod len) = 0 := by
    simp only [zz, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.coe_valMinAbs,
      sub_self]
  obtain ⟨mm, hmm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd zz len).mp hz0
  refine ⟨mm, ?_⟩
  have hreal : ((qq jj - kk jj).val : ℝ) =
      ((qq jj).val : ℝ) - ((kk jj).valMinAbs : ℝ) + (len : ℝ) * (mm : ℝ) := by
    have hint : ((qq jj - kk jj).val : ℤ) =
        ((qq jj).val : ℤ) - (kk jj).valMinAbs + (len : ℤ) * mm := by
      linarith [hmm]
    exact_mod_cast hint
  have hlen : (len : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne len)
  simp only [gridPoint, momVec, Pi.sub_apply]
  rw [hreal, div_eq_iff hlen]
  rw [add_mul, sub_mul, div_mul_cancel₀ _ hlen, div_mul_cancel₀ _ hlen]
  ring

private lemma gridDispersion_sub_eq {len : ℕ} [NeZero len] (qq kk : Fin d → ZMod len) :
    gridDispersion (qq - kk) = dispersion (gridPoint qq - momVec kk) := by
  rw [gridDispersion_eq_dispersion_gridPoint]
  exact propagatordecay_dispersion_periodic (gridPoint_sub_periodic qq kk)

private lemma gridPropagator_norm_sq {len : ℕ} (en t0 : ℝ) (rr : ℂ) (qq : Fin d → ZMod len) :
    ‖gridPropagator en t0 rr qq‖ ^ 2 =
      propSq (en + t0 * rr.re) (t0 * rr.im) (gridPoint qq) := by
  rw [gridPropagator, norm_inv, inv_pow, propSq, ← gridDispersion_eq_dispersion_gridPoint]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma abs_sin_sub_sin_le_local (xx yy : ℝ) : |Real.sin xx - Real.sin yy| ≤ |xx - yy| := by
  have hmon1 : Monotone fun tt : ℝ => tt - Real.sin tt := by
    apply monotone_of_deriv_nonneg
    · exact fun tt => ((hasDerivAt_id tt).sub (Real.hasDerivAt_sin tt)).differentiableAt
    · intro tt
      have hda : HasDerivAt (fun uu : ℝ => uu - Real.sin uu) (1 - Real.cos tt) tt :=
        (hasDerivAt_id tt).sub (Real.hasDerivAt_sin tt)
      rw [hda.deriv]
      linarith [Real.cos_le_one tt]
  have hmon2 : Monotone fun tt : ℝ => tt + Real.sin tt := by
    apply monotone_of_deriv_nonneg
    · exact fun tt => ((hasDerivAt_id tt).add (Real.hasDerivAt_sin tt)).differentiableAt
    · intro tt
      have hda : HasDerivAt (fun uu : ℝ => uu + Real.sin uu) (1 + Real.cos tt) tt :=
        (hasDerivAt_id tt).add (Real.hasDerivAt_sin tt)
      rw [hda.deriv]
      linarith [Real.neg_one_le_cos tt]
  rcases le_total xx yy with hxy | hyx
  · have h1 := hmon1 hxy
    have h2 := hmon2 hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h1 := hmon1 hyx
    have h2 := hmon2 hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sin_le_self_of_nonneg {tt : ℝ} (htt : 0 ≤ tt) : Real.sin tt ≤ tt := by
  have hmon : Monotone fun uu : ℝ => uu - Real.sin uu := by
    apply monotone_of_deriv_nonneg
    · exact fun uu => ((hasDerivAt_id uu).sub (Real.hasDerivAt_sin uu)).differentiableAt
    · intro uu
      have hda : HasDerivAt (fun vv : ℝ => vv - Real.sin vv) (1 - Real.cos uu) uu :=
        (hasDerivAt_id uu).sub (Real.hasDerivAt_sin uu)
      rw [hda.deriv]
      linarith [Real.cos_le_one uu]
  have h0 := hmon htt
  simp only [Real.sin_zero, sub_zero] at h0
  linarith

private lemma abs_one_sub_cos_le (tt : ℝ) : |1 - Real.cos tt| ≤ tt ^ 2 / 2 := by
  have hnonneg : ∀ uu : ℝ, 0 ≤ uu → 1 - Real.cos uu ≤ uu ^ 2 / 2 := by
    intro uu huu
    let fn : ℝ → ℝ := fun xx => xx ^ 2 / 2 - (1 - Real.cos xx)
    have hda : ∀ xx : ℝ, HasDerivAt fn (xx - Real.sin xx) xx := by
      intro xx
      have h1 : HasDerivAt (fun yy : ℝ => yy ^ 2 / 2) xx xx :=
        ((hasDerivAt_pow 2 xx).div_const (2 : ℝ)).congr_deriv
          (by simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl]; ring)
      have h2 : HasDerivAt (fun yy : ℝ => 1 - Real.cos yy) (Real.sin xx) xx :=
        ((hasDerivAt_const xx (1 : ℝ)).sub (Real.hasDerivAt_cos xx)).congr_deriv (by ring)
      exact h1.sub h2
    have hdiff : Differentiable ℝ fn := fun xx => (hda xx).differentiableAt
    have hmon : MonotoneOn fn (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn hdiff.differentiableOn
        fun xx hxx => by
          rw [(hda xx).deriv]
          linarith [sin_le_self_of_nonneg (interior_subset hxx)]
    have h0 := hmon (Set.mem_Ici.mpr le_rfl) huu huu
    simp only [fn, zero_pow two_ne_zero, zero_div, Real.cos_zero, sub_self] at h0
    linarith
  rw [abs_of_nonneg (by linarith [Real.cos_le_one tt])]
  rcases le_total 0 tt with htt | htt
  · exact hnonneg tt htt
  · have hneg := hnonneg (-tt) (by linarith)
    simpa [Real.cos_neg] using hneg

private lemma abs_sub_sin_le (tt : ℝ) : |tt - Real.sin tt| ≤ tt ^ 2 / 2 := by
  have hnonneg : ∀ uu : ℝ, 0 ≤ uu → uu - Real.sin uu ≤ uu ^ 2 / 2 := by
    intro uu huu
    let fn : ℝ → ℝ := fun xx => xx ^ 2 / 2 - (xx - Real.sin xx)
    have hda : ∀ xx : ℝ, HasDerivAt fn (xx - (1 - Real.cos xx)) xx := by
      intro xx
      have h1 : HasDerivAt (fun yy : ℝ => yy ^ 2 / 2) xx xx :=
        ((hasDerivAt_pow 2 xx).div_const (2 : ℝ)).congr_deriv
          (by simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl]; ring)
      have h2 : HasDerivAt (fun yy : ℝ => yy - Real.sin yy) (1 - Real.cos xx) xx :=
        (hasDerivAt_id xx).sub (Real.hasDerivAt_sin xx)
      exact h1.sub h2
    have hdiff : Differentiable ℝ fn := fun xx => (hda xx).differentiableAt
    have hmon : MonotoneOn fn (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn hdiff.differentiableOn
        fun xx hxx => by
          rw [(hda xx).deriv]
          have hxx0 : 0 ≤ xx := interior_subset hxx
          have hcos := abs_cos_sub_cos_le_local xx 0
          rw [Real.cos_zero, sub_zero, abs_of_nonneg hxx0] at hcos
          have hge : -xx ≤ Real.cos xx - 1 := (abs_le.mp hcos).1
          linarith
    have h0 := hmon (Set.mem_Ici.mpr le_rfl) huu huu
    simp only [fn, zero_pow two_ne_zero, zero_div, Real.sin_zero, sub_self] at h0
    linarith
  rcases le_total 0 tt with htt | htt
  · rw [abs_of_nonneg (by linarith [sin_le_self_of_nonneg htt])]
    exact hnonneg tt htt
  · have h1 := sin_le_self_of_nonneg (show 0 ≤ -tt by linarith)
    rw [Real.sin_neg] at h1
    rw [abs_of_nonpos (by linarith)]
    have h2 := hnonneg (-tt) (by linarith)
    rw [Real.sin_neg] at h2
    linarith [show (-tt) ^ 2 = tt ^ 2 by ring]

private lemma sum_abs_le_sqrt_mul (vv : Fin d → ℝ) :
    ∑ jj : Fin d, |vv jj| ≤ √(d : ℝ) * √(∑ jj : Fin d, vv jj ^ 2) := by
  have hsum : 0 ≤ ∑ ii : Fin d, ∑ jj : Fin d, (|vv ii| - |vv jj|) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ ii : Fin d, ∑ jj : Fin d, (|vv ii| - |vv jj|) ^ 2 =
      2 * (d : ℝ) * (∑ ii : Fin d, |vv ii| ^ 2) - 2 * (∑ ii : Fin d, |vv ii|) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hsq : (∑ jj : Fin d, |vv jj|) ^ 2 ≤ (d : ℝ) * ∑ jj : Fin d, vv jj ^ 2 := by
    have h1 : (∑ jj : Fin d, |vv jj|) ^ 2 ≤ (d : ℝ) * ∑ jj : Fin d, |vv jj| ^ 2 := by linarith
    simpa [sq_abs] using h1
  rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
  have hnonneg : 0 ≤ ∑ jj : Fin d, |vv jj| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hsq

private lemma abs_dispersion_sub_le (qq kk : Fin d → ℝ) :
    |dispersion qq - dispersion (qq - kk)| ≤
      2 * √(d : ℝ) * √(∑ jj : Fin d, kk jj ^ 2) := by
  rw [dispersion_eq_neg_two_sum_cos, dispersion_eq_neg_two_sum_cos]
  have hrew : -2 * ∑ jj : Fin d, Real.cos (qq jj) - -2 * ∑ jj : Fin d, Real.cos ((qq - kk) jj) =
      -2 * ∑ jj : Fin d, (Real.cos (qq jj) - Real.cos (qq jj - kk jj)) := by
    rw [Finset.sum_sub_distrib]
    simp only [Pi.sub_apply]
    ring
  rw [hrew, abs_mul, abs_neg, abs_of_pos two_pos]
  calc
    2 * |∑ jj : Fin d, (Real.cos (qq jj) - Real.cos (qq jj - kk jj))|
        ≤ 2 * ∑ jj : Fin d, |Real.cos (qq jj) - Real.cos (qq jj - kk jj)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 2 * ∑ jj : Fin d, |kk jj| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun jj _ => ?_) (by norm_num)
          have hcos := abs_cos_sub_cos_le_local (qq jj) (qq jj - kk jj)
          rwa [sub_sub_cancel] at hcos
    _ ≤ 2 * (√(d : ℝ) * √(∑ jj : Fin d, kk jj ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul kk) (by norm_num)
    _ = 2 * √(d : ℝ) * √(∑ jj : Fin d, kk jj ^ 2) := by ring

private lemma abs_dispersion_sub_velDot_le (qq kk : Fin d → ℝ) :
    |(dispersion qq - dispersion (qq - kk)) - velDot kk qq| ≤
      2 * ∑ jj : Fin d, kk jj ^ 2 := by
  rw [dispersion_eq_neg_two_sum_cos, dispersion_eq_neg_two_sum_cos, velDot]
  have hrew : (-2 * ∑ jj : Fin d, Real.cos (qq jj) - -2 * ∑ jj : Fin d, Real.cos ((qq - kk) jj)) -
      ∑ jj : Fin d, 2 * Real.sin (qq jj) * kk jj =
      ∑ jj : Fin d, (2 * Real.sin (qq jj) * (Real.sin (kk jj) - kk jj) -
        2 * Real.cos (qq jj) * (1 - Real.cos (kk jj))) := by
    simp only [Pi.sub_apply, Real.cos_sub]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun jj _ => by ring
  rw [hrew]
  calc
    |∑ jj : Fin d, (2 * Real.sin (qq jj) * (Real.sin (kk jj) - kk jj) -
          2 * Real.cos (qq jj) * (1 - Real.cos (kk jj)))|
        ≤ ∑ jj : Fin d, |2 * Real.sin (qq jj) * (Real.sin (kk jj) - kk jj) -
            2 * Real.cos (qq jj) * (1 - Real.cos (kk jj))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ jj : Fin d, 2 * kk jj ^ 2 := by
          refine Finset.sum_le_sum fun jj _ => ?_
          have h1 : |2 * Real.sin (qq jj) * (Real.sin (kk jj) - kk jj)| ≤ kk jj ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_sub_comm]
            have hsin : |Real.sin (qq jj)| ≤ 1 := Real.abs_sin_le_one (qq jj)
            have hsub := abs_sub_sin_le (kk jj)
            nlinarith [abs_nonneg (Real.sin (qq jj)), abs_nonneg (kk jj - Real.sin (kk jj))]
          have h2 : |2 * Real.cos (qq jj) * (1 - Real.cos (kk jj))| ≤ kk jj ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
            have hcos : |Real.cos (qq jj)| ≤ 1 := Real.abs_cos_le_one (qq jj)
            have hsub := abs_one_sub_cos_le (kk jj)
            nlinarith [abs_nonneg (Real.cos (qq jj)), abs_nonneg (1 - Real.cos (kk jj))]
          linarith [abs_sub (2 * Real.sin (qq jj) * (Real.sin (kk jj) - kk jj))
            (2 * Real.cos (qq jj) * (1 - Real.cos (kk jj)))]
    _ = 2 * ∑ jj : Fin d, kk jj ^ 2 := (Finset.mul_sum _ _ _).symm

private lemma abs_velDot_le (kk qq : Fin d → ℝ) :
    |velDot kk qq| ≤ 2 * √(d : ℝ) * √(∑ jj : Fin d, kk jj ^ 2) := by
  unfold velDot
  calc
    |∑ jj : Fin d, 2 * Real.sin (qq jj) * kk jj|
        ≤ ∑ jj : Fin d, |2 * Real.sin (qq jj) * kk jj| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ jj : Fin d, 2 * |kk jj| := by
          refine Finset.sum_le_sum fun jj _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          have hsin := Real.abs_sin_le_one (qq jj)
          nlinarith [abs_nonneg (kk jj)]
    _ = 2 * ∑ jj : Fin d, |kk jj| := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (√(d : ℝ) * √(∑ jj : Fin d, kk jj ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul kk) (by norm_num)
    _ = 2 * √(d : ℝ) * √(∑ jj : Fin d, kk jj ^ 2) := by ring

/-! ## Step 1: the shift identity on the momentum grid -/

private lemma sum_re_sub_eq_half_sum_norm_sq {len : ℕ} [NeZero len]
    (ff : (Fin d → ZMod len) → ℂ) (kk : Fin d → ZMod len) :
    ∑ qq : Fin d → ZMod len, (‖ff qq‖ ^ 2 - (ff qq * (starRingEnd ℂ) (ff (qq - kk))).re) =
      (1 / 2 : ℝ) * ∑ qq : Fin d → ZMod len, ‖ff qq - ff (qq - kk)‖ ^ 2 := by
  have hpt : ∀ qq : Fin d → ZMod len,
      ‖ff qq - ff (qq - kk)‖ ^ 2 =
        ‖ff qq‖ ^ 2 + ‖ff (qq - kk)‖ ^ 2 - 2 * (ff qq * (starRingEnd ℂ) (ff (qq - kk))).re := by
    intro qq
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift : ∑ qq : Fin d → ZMod len, ‖ff (qq - kk)‖ ^ 2 =
      ∑ qq : Fin d → ZMod len, ‖ff qq‖ ^ 2 :=
    Equiv.sum_comp (Equiv.subRight kk) (fun qq => ‖ff qq‖ ^ 2)
  rw [hshift]
  ring

/-! ## Step 2: the expansion of the difference of two propagators -/

private lemma propSq_shift_bound (xx del gam : ℝ) (hgam : 0 < gam) (hdel : |del| ≤ gam / 2) :
    |((xx - del) ^ 2 + gam ^ 2)⁻¹ - (xx ^ 2 + gam ^ 2)⁻¹| ≤
      4 * (|del| / gam) * (xx ^ 2 + gam ^ 2)⁻¹ := by
  have hpos1 : 0 < xx ^ 2 + gam ^ 2 := by positivity
  have hpos2 : 0 < (xx - del) ^ 2 + gam ^ 2 := by positivity
  have hratio : xx ^ 2 + gam ^ 2 ≤ 2 * ((xx - del) ^ 2 + gam ^ 2) := by
    have hsq : del ^ 2 ≤ gam ^ 2 / 4 := by nlinarith [sq_abs del, abs_nonneg del]
    nlinarith [sq_nonneg (xx - 2 * del)]
  have hinv_le : ((xx - del) ^ 2 + gam ^ 2)⁻¹ ≤ 2 * (xx ^ 2 + gam ^ 2)⁻¹ := by
    rw [← one_div, show 2 * (xx ^ 2 + gam ^ 2)⁻¹ = 2 / (xx ^ 2 + gam ^ 2) by ring]
    rw [div_le_div_iff₀ hpos2 hpos1]
    linarith
  have hdiff : ((xx - del) ^ 2 + gam ^ 2)⁻¹ - (xx ^ 2 + gam ^ 2)⁻¹ =
      (2 * xx * del - del ^ 2) / (((xx - del) ^ 2 + gam ^ 2) * (xx ^ 2 + gam ^ 2)) := by
    field_simp [hpos1.ne', hpos2.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hpos2 hpos1)]
  have hnum : |2 * xx * del - del ^ 2| ≤ 2 * (|del| / gam) * (xx ^ 2 + gam ^ 2) := by
    have htri : |2 * xx * del - del ^ 2| ≤ 2 * |xx| * |del| + del ^ 2 := by
      calc
        |2 * xx * del - del ^ 2| ≤ |2 * xx * del| + |del ^ 2| := abs_sub _ _
        _ = 2 * |xx| * |del| + del ^ 2 := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg del)]
    have ham : 2 * |xx| * gam ≤ xx ^ 2 + gam ^ 2 := by
      nlinarith [sq_nonneg (|xx| - gam), sq_abs xx]
    have h1 : 2 * |xx| * |del| * gam ≤ (xx ^ 2 + gam ^ 2) * |del| := by
      nlinarith [abs_nonneg del]
    have h2 : del ^ 2 * gam ≤ (xx ^ 2 + gam ^ 2) * |del| := by
      have hstep : |del| * gam ≤ xx ^ 2 + gam ^ 2 := by nlinarith [sq_nonneg xx]
      calc
        del ^ 2 * gam = (|del| * gam) * |del| := by rw [← sq_abs del]; ring
        _ ≤ (xx ^ 2 + gam ^ 2) * |del| := mul_le_mul_of_nonneg_right hstep (abs_nonneg del)
    have hmul : |2 * xx * del - del ^ 2| * gam ≤ 2 * |del| * (xx ^ 2 + gam ^ 2) := by
      nlinarith
    rw [show 2 * (|del| / gam) * (xx ^ 2 + gam ^ 2) = 2 * |del| * (xx ^ 2 + gam ^ 2) / gam by ring]
    exact (le_div_iff₀ hgam).mpr hmul
  calc
    |2 * xx * del - del ^ 2| / (((xx - del) ^ 2 + gam ^ 2) * (xx ^ 2 + gam ^ 2))
        ≤ (2 * (|del| / gam) * (xx ^ 2 + gam ^ 2)) /
            (((xx - del) ^ 2 + gam ^ 2) * (xx ^ 2 + gam ^ 2)) :=
          div_le_div_of_nonneg_right hnum (mul_pos hpos2 hpos1).le
    _ = 2 * (|del| / gam) * ((xx - del) ^ 2 + gam ^ 2)⁻¹ := by
          field_simp [hpos1.ne', hpos2.ne']
    _ ≤ 2 * (|del| / gam) * (2 * (xx ^ 2 + gam ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 4 * (|del| / gam) * (xx ^ 2 + gam ^ 2)⁻¹ := by ring

private lemma gridPropagator_diff_sq_bound {len : ℕ} [NeZero len]
    (en t0 : ℝ) (rr : ℂ) (ht0 : 0 < t0) (hrim : 0 < rr.im)
    (kk : Fin d → ZMod len) (hdel_pos : 0 < gridLength kk)
    (hsmall : 2 * √(d : ℝ) * gridLength kk ≤ t0 * rr.im / 2)
    (qq : Fin d → ZMod len) :
    let gam : ℝ := t0 * rr.im
    let en' : ℝ := en + t0 * rr.re
    let del : ℝ := gridLength kk
    |‖gridPropagator en t0 rr qq - gridPropagator en t0 rr (qq - kk)‖ ^ 2 -
        velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2| ≤
      (16 * √(d : ℝ) + 1) * (del / gam) *
        (velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2) +
      (20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3) := by
  intro gam en' del
  have hgam : 0 < gam := mul_pos ht0 hrim
  let za : ℂ := (gridDispersion qq : ℂ) - en - t0 * rr
  let zb : ℂ := (gridDispersion (qq - kk) : ℂ) - en - t0 * rr
  have hza_ne : za ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp only [za, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero, sub_zero, zero_sub] at him
    linarith
  have hzb_ne : zb ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp only [zb, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero, sub_zero, zero_sub] at him
    linarith
  let da : ℝ := dispersion (gridPoint qq) - dispersion (gridPoint qq - momVec kk)
  let vv : ℝ := velDot (momVec kk) (gridPoint qq)
  let pp : ℝ := propSq en' gam (gridPoint qq)
  let pp' : ℝ := propSq en' gam (gridPoint qq - momVec kk)
  have hpp_nonneg : 0 ≤ pp := by
    unfold pp propSq; positivity
  have hpp_le : pp ≤ (gam ^ 2)⁻¹ := by
    unfold pp propSq
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hza_norm : ‖za⁻¹‖ ^ 2 = pp := gridPropagator_norm_sq en t0 rr qq
  have hzb_norm : ‖zb⁻¹‖ ^ 2 = pp' := by
    rw [show zb⁻¹ = gridPropagator en t0 rr (qq - kk) from rfl, gridPropagator_norm_sq]
    simp only [pp', propSq, ← gridDispersion_eq_dispersion_gridPoint, gridDispersion_sub_eq]
    rfl
  have hdiff_eq : ‖gridPropagator en t0 rr qq - gridPropagator en t0 rr (qq - kk)‖ ^ 2 =
      da ^ 2 * pp * pp' := by
    change ‖za⁻¹ - zb⁻¹‖ ^ 2 = da ^ 2 * pp * pp'
    have halg : za⁻¹ - zb⁻¹ = (zb - za) * (za⁻¹ * zb⁻¹) := by
      field_simp [hza_ne, hzb_ne]
    have hsub : zb - za = ((gridDispersion (qq - kk) - gridDispersion qq : ℝ) : ℂ) := by
      simp only [za, zb]
      push_cast
      ring
    rw [halg, hsub, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, hza_norm, hzb_norm, gridDispersion_sub_eq, gridDispersion_eq_dispersion_gridPoint]
    have hsq : (dispersion (gridPoint qq - momVec kk) - dispersion (gridPoint qq)) ^ 2 = da ^ 2 := by
      simp only [da]; ring
    rw [hsq]
    ring
  have hda_bound : |da| ≤ 2 * √(d : ℝ) * del := by
    have hdisp := abs_dispersion_sub_le (gridPoint qq) (momVec kk)
    simpa only [da, del, ← gridLength_sq, Real.sqrt_sq (gridLength_nonneg kk)] using hdisp
  have hrem_bound : |da - vv| ≤ 2 * del ^ 2 := by
    have hrem := abs_dispersion_sub_velDot_le (gridPoint qq) (momVec kk)
    simpa only [da, vv, del, ← gridLength_sq] using hrem
  have hpp_diff : |pp' - pp| ≤ 4 * (|da| / gam) * pp := by
    have hxx : dispersion (gridPoint qq - momVec kk) - en' = (dispersion (gridPoint qq) - en') - da := by
      simp only [da]; ring
    simpa only [pp, pp', propSq, hxx] using
      propSq_shift_bound (dispersion (gridPoint qq) - en') da gam hgam (le_trans hda_bound hsmall)
  have hrem_sq : (da - vv) ^ 2 ≤ 4 * del ^ 4 := by
    have hsq : (da - vv) ^ 2 ≤ (2 * del ^ 2) ^ 2 := sq_le_sq_of_abs_le hrem_bound
    linarith [show (2 * del ^ 2) ^ 2 = 4 * del ^ 4 by ring]
  have hda_sq_le : da ^ 2 ≤ 2 * vv ^ 2 + 8 * del ^ 4 := by
    have h1 : da ^ 2 ≤ 2 * vv ^ 2 + 2 * (da - vv) ^ 2 := by nlinarith [sq_nonneg (vv - (da - vv))]
    linarith
  have hsq_diff : |da ^ 2 - vv ^ 2| ≤ (del / gam) * vv ^ 2 + 4 * gam * del ^ 3 + 4 * del ^ 4 := by
    have hident : da ^ 2 - vv ^ 2 = 2 * vv * (da - vv) + (da - vv) ^ 2 := by ring
    rw [hident]
    have hcross : |2 * vv * (da - vv)| ≤ (del / gam) * vv ^ 2 + 4 * gam * del ^ 3 := by
      have habs : |2 * vv * (da - vv)| ≤ 4 * |vv| * del ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        nlinarith [abs_nonneg vv]
      have hyoung : 4 * |vv| * del ^ 2 * (del * gam) ≤
          del ^ 2 * vv ^ 2 + 4 * gam ^ 2 * del ^ 4 := by
        nlinarith [sq_nonneg (del * |vv| - 2 * gam * del ^ 2), sq_abs vv]
      have hpos : 0 < del * gam := mul_pos hdel_pos hgam
      have hdiv : 4 * |vv| * del ^ 2 ≤
          (del ^ 2 * vv ^ 2 + 4 * gam ^ 2 * del ^ 4) / (del * gam) := (le_div_iff₀ hpos).mpr hyoung
      have hsimp : (del ^ 2 * vv ^ 2 + 4 * gam ^ 2 * del ^ 4) / (del * gam) =
          (del / gam) * vv ^ 2 + 4 * gam * del ^ 3 := by
        field_simp [hdel_pos.ne', hgam.ne']
      linarith
    have hrem2 : |(da - vv) ^ 2| ≤ 4 * del ^ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hrem_sq
    linarith [abs_add_le (2 * vv * (da - vv)) ((da - vv) ^ 2)]
  rw [hdiff_eq]
  change |da ^ 2 * pp * pp' - vv ^ 2 * pp ^ 2| ≤
    (16 * √(d : ℝ) + 1) * (del / gam) * (vv ^ 2 * pp ^ 2) +
      (20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3)
  have hsplit : da ^ 2 * pp * pp' - vv ^ 2 * pp ^ 2 =
      da ^ 2 * pp * (pp' - pp) + (da ^ 2 - vv ^ 2) * pp ^ 2 := by ring
  rw [hsplit]
  have hterm1 : |da ^ 2 * pp * (pp' - pp)| ≤
      (2 * vv ^ 2 + 8 * del ^ 4) * (4 * (|da| / gam)) * pp ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg da), abs_of_nonneg hpp_nonneg]
    have h1 : da ^ 2 * pp * |pp' - pp| ≤ da ^ 2 * pp * (4 * (|da| / gam) * pp) :=
      mul_le_mul_of_nonneg_left hpp_diff (by positivity)
    have h2 : da ^ 2 * (4 * (|da| / gam)) * pp ^ 2 ≤
        (2 * vv ^ 2 + 8 * del ^ 4) * (4 * (|da| / gam)) * pp ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hda_sq_le (by positivity)) (sq_nonneg pp)
    linarith [show da ^ 2 * pp * (4 * (|da| / gam) * pp) = da ^ 2 * (4 * (|da| / gam)) * pp ^ 2 by ring]
  have hterm2 : |(da ^ 2 - vv ^ 2) * pp ^ 2| ≤
      ((del / gam) * vv ^ 2 + 4 * gam * del ^ 3 + 4 * del ^ 4) * pp ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg pp)]
    exact mul_le_mul_of_nonneg_right hsq_diff (sq_nonneg pp)
  have hda_div_le : |da| / gam ≤ 2 * √(d : ℝ) * (del / gam) := by
    rw [show 2 * √(d : ℝ) * (del / gam) = 2 * √(d : ℝ) * del / gam by ring]
    exact div_le_div_of_nonneg_right hda_bound hgam.le
  have hda_div_half : |da| / gam ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hgam two_pos]
    linarith [le_trans hda_bound hsmall]
  have hpp_sq_le : pp ^ 2 ≤ 1 / gam ^ 4 := by
    have h1 : pp ^ 2 ≤ ((gam ^ 2)⁻¹) ^ 2 := pow_le_pow_left₀ hpp_nonneg hpp_le 2
    have h2 : ((gam ^ 2)⁻¹) ^ 2 = 1 / gam ^ 4 := by
      rw [inv_pow, one_div]
      congr 1
      ring
    linarith
  have hcoeff_v : (8 * (|da| / gam) + del / gam) * (vv ^ 2 * pp ^ 2) ≤
      (16 * √(d : ℝ) + 1) * (del / gam) * (vv ^ 2 * pp ^ 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith
  have hconst_part : (32 * (|da| / gam) * del ^ 4 + 4 * gam * del ^ 3 + 4 * del ^ 4) * pp ^ 2 ≤
      20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3 := by
    have hinner : 32 * (|da| / gam) * del ^ 4 + 4 * gam * del ^ 3 + 4 * del ^ 4 ≤
        20 * del ^ 4 + 4 * gam * del ^ 3 := by
      nlinarith [pow_nonneg hdel_pos.le 4]
    have hmul : (32 * (|da| / gam) * del ^ 4 + 4 * gam * del ^ 3 + 4 * del ^ 4) * pp ^ 2 ≤
        (20 * del ^ 4 + 4 * gam * del ^ 3) * (1 / gam ^ 4) :=
      mul_le_mul hinner hpp_sq_le (sq_nonneg pp) (by positivity)
    have hsimp : (20 * del ^ 4 + 4 * gam * del ^ 3) * (1 / gam ^ 4) =
        20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3 := by
      field_simp [hgam.ne']
    linarith
  have hcomb : |da ^ 2 * pp * (pp' - pp) + (da ^ 2 - vv ^ 2) * pp ^ 2| ≤
      (8 * (|da| / gam) + del / gam) * (vv ^ 2 * pp ^ 2) +
        (32 * (|da| / gam) * del ^ 4 + 4 * gam * del ^ 3 + 4 * del ^ 4) * pp ^ 2 := by
    have htri := abs_add_le (da ^ 2 * pp * (pp' - pp)) ((da ^ 2 - vv ^ 2) * pp ^ 2)
    linarith
  linarith

/-! ## Step 3: the Riemann sum over the momentum grid -/

private lemma velDot_sq_propSq_sq_periodic (kk : Fin d → ℝ) (en' gam : ℝ)
    (qq qq' : Fin d → ℝ)
    (hper : ∀ jj : Fin d, ∃ mm : ℤ, qq' jj = qq jj + (mm : ℝ) * (2 * Real.pi)) :
    velDot kk qq' ^ 2 * propSq en' gam qq' ^ 2 =
      velDot kk qq ^ 2 * propSq en' gam qq ^ 2 := by
  have hdisp : dispersion qq' = dispersion qq := propagatordecay_dispersion_periodic hper
  have hvel : velDot kk qq' = velDot kk qq := by
    unfold velDot
    refine Finset.sum_congr rfl fun jj _ => ?_
    obtain ⟨mm, hmm⟩ := hper jj
    rw [hmm, Real.sin_add_int_mul_two_pi]
  simp only [propSq, hdisp, hvel]

private lemma velDot_sq_propSq_sq_lip (kk : Fin d → ℝ) (en' gam : ℝ) (hgam : 0 < gam)
    (qq qq' : Fin d → ℝ) (eta : ℝ) (heta : 0 ≤ eta)
    (hdist : ∀ jj : Fin d, |qq jj - qq' jj| ≤ eta) :
    |velDot kk qq ^ 2 * propSq en' gam qq ^ 2 -
        velDot kk qq' ^ 2 * propSq en' gam qq' ^ 2| ≤
      ((8 * (d : ℝ) / gam ^ 4 + 16 * (d : ℝ) ^ 2 / gam ^ 5) *
        (∑ jj : Fin d, kk jj ^ 2)) * eta := by
  let delSq : ℝ := ∑ jj : Fin d, kk jj ^ 2
  have hdelSq_nonneg : 0 ≤ delSq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv1 : |velDot kk qq| ≤ 2 * √(d : ℝ) * √delSq := abs_velDot_le kk qq
  have hv2 : |velDot kk qq'| ≤ 2 * √(d : ℝ) * √delSq := abs_velDot_le kk qq'
  have hv_diff : |velDot kk qq - velDot kk qq'| ≤ 2 * √(d : ℝ) * √delSq * eta := by
    unfold velDot
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ jj : Fin d, (2 * Real.sin (qq jj) * kk jj - 2 * Real.sin (qq' jj) * kk jj)|
          ≤ ∑ jj : Fin d, |2 * Real.sin (qq jj) * kk jj - 2 * Real.sin (qq' jj) * kk jj| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ jj : Fin d, 2 * eta * |kk jj| := by
            refine Finset.sum_le_sum fun jj _ => ?_
            have hfac : 2 * Real.sin (qq jj) * kk jj - 2 * Real.sin (qq' jj) * kk jj =
                2 * (Real.sin (qq jj) - Real.sin (qq' jj)) * kk jj := by ring
            rw [hfac, abs_mul, abs_mul, abs_of_pos two_pos]
            have hsin := le_trans (abs_sin_sub_sin_le_local (qq jj) (qq' jj)) (hdist jj)
            nlinarith [abs_nonneg (kk jj)]
      _ = 2 * eta * ∑ jj : Fin d, |kk jj| := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * eta * (√(d : ℝ) * √delSq) :=
            mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul kk) (by positivity)
      _ = 2 * √(d : ℝ) * √delSq * eta := by ring
  have hv_sq_diff : |velDot kk qq ^ 2 - velDot kk qq' ^ 2| ≤ 8 * (d : ℝ) * delSq * eta := by
    have hfac : velDot kk qq ^ 2 - velDot kk qq' ^ 2 =
        (velDot kk qq - velDot kk qq') * (velDot kk qq + velDot kk qq') := by ring
    rw [hfac, abs_mul]
    have hsum_le : |velDot kk qq + velDot kk qq'| ≤ 4 * √(d : ℝ) * √delSq := by
      linarith [abs_add_le (velDot kk qq) (velDot kk qq')]
    calc
      |velDot kk qq - velDot kk qq'| * |velDot kk qq + velDot kk qq'|
          ≤ (2 * √(d : ℝ) * √delSq * eta) * (4 * √(d : ℝ) * √delSq) :=
            mul_le_mul hv_diff hsum_le (abs_nonneg _) (by positivity)
      _ = 8 * (√(d : ℝ) ^ 2) * (√delSq ^ 2) * eta := by ring
      _ = 8 * (d : ℝ) * delSq * eta := by
            rw [Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hdelSq_nonneg]
  have hv2_sq : velDot kk qq' ^ 2 ≤ 4 * (d : ℝ) * delSq := by
    have h1 : velDot kk qq' ^ 2 ≤ (2 * √(d : ℝ) * √delSq) ^ 2 := sq_le_sq_of_abs_le hv2
    have h2 : (2 * √(d : ℝ) * √delSq) ^ 2 = 4 * (d : ℝ) * delSq := by
      calc
        (2 * √(d : ℝ) * √delSq) ^ 2 = 4 * √(d : ℝ) ^ 2 * √delSq ^ 2 := by ring
        _ = 4 * (d : ℝ) * delSq := by
              rw [Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt hdelSq_nonneg]
    linarith
  have ha_diff : |dispersion qq - dispersion qq'| ≤ 2 * (d : ℝ) * eta := by
    rw [dispersion_eq_neg_two_sum_cos, dispersion_eq_neg_two_sum_cos]
    have hrew : -2 * ∑ jj : Fin d, Real.cos (qq jj) - -2 * ∑ jj : Fin d, Real.cos (qq' jj) =
        -2 * ∑ jj : Fin d, (Real.cos (qq jj) - Real.cos (qq' jj)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew, abs_mul, abs_neg, abs_of_pos two_pos]
    calc
      2 * |∑ jj : Fin d, (Real.cos (qq jj) - Real.cos (qq' jj))|
          ≤ 2 * ∑ jj : Fin d, |Real.cos (qq jj) - Real.cos (qq' jj)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ∑ _ : Fin d, eta :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun jj _ => le_trans (abs_cos_sub_cos_le_local (qq jj) (qq' jj)) (hdist jj))
              (by norm_num)
      _ = 2 * (d : ℝ) * eta := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hp_nonneg : ∀ rr_q : Fin d → ℝ, 0 ≤ propSq en' gam rr_q := fun _ => by
    unfold propSq; positivity
  have hp_le : ∀ rr_q : Fin d → ℝ, propSq en' gam rr_q ≤ 1 / gam ^ 2 := fun _ => by
    unfold propSq; rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
  have hp_diff : |propSq en' gam qq - propSq en' gam qq'| ≤ 2 * (d : ℝ) / gam ^ 3 * eta := by
    let xx : ℝ := dispersion qq - en'
    let yy : ℝ := dispersion qq' - en'
    have hpos1 : 0 < xx ^ 2 + gam ^ 2 := by positivity
    have hpos2 : 0 < yy ^ 2 + gam ^ 2 := by positivity
    have halg : (xx ^ 2 + gam ^ 2)⁻¹ - (yy ^ 2 + gam ^ 2)⁻¹ =
        (yy - xx) * (yy + xx) / ((xx ^ 2 + gam ^ 2) * (yy ^ 2 + gam ^ 2)) := by
      field_simp [hpos1.ne', hpos2.ne']
      ring
    change |(xx ^ 2 + gam ^ 2)⁻¹ - (yy ^ 2 + gam ^ 2)⁻¹| ≤ 2 * (d : ℝ) / gam ^ 3 * eta
    rw [halg, abs_div, abs_mul, abs_of_pos (mul_pos hpos1 hpos2), abs_sub_comm]
    have hbound : |yy + xx| * gam ^ 3 ≤ (xx ^ 2 + gam ^ 2) * (yy ^ 2 + gam ^ 2) := by
      have h1 : 2 * |xx| * gam ≤ xx ^ 2 + gam ^ 2 := by
        nlinarith [sq_nonneg (|xx| - gam), sq_abs xx]
      have h2 : 2 * |yy| * gam ≤ yy ^ 2 + gam ^ 2 := by
        nlinarith [sq_nonneg (|yy| - gam), sq_abs yy]
      have h3 : |yy + xx| ≤ |yy| + |xx| := abs_add_le yy xx
      have h1' : 2 * |xx| * gam ^ 3 ≤ (xx ^ 2 + gam ^ 2) * (yy ^ 2 + gam ^ 2) := by
        calc
          2 * |xx| * gam ^ 3 = (2 * |xx| * gam) * gam ^ 2 := by ring
          _ ≤ (xx ^ 2 + gam ^ 2) * (yy ^ 2 + gam ^ 2) :=
            mul_le_mul h1 (by linarith [sq_nonneg yy]) (sq_nonneg gam) hpos1.le
      have h2' : 2 * |yy| * gam ^ 3 ≤ (xx ^ 2 + gam ^ 2) * (yy ^ 2 + gam ^ 2) := by
        calc
          2 * |yy| * gam ^ 3 = gam ^ 2 * (2 * |yy| * gam) := by ring
          _ ≤ (xx ^ 2 + gam ^ 2) * (yy ^ 2 + gam ^ 2) :=
            mul_le_mul (by linarith [sq_nonneg xx]) h2 (by positivity) hpos1.le
      have h4 : |yy + xx| * gam ^ 3 ≤ |yy| * gam ^ 3 + |xx| * gam ^ 3 := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith
    have hfrac : |yy + xx| / ((xx ^ 2 + gam ^ 2) * (yy ^ 2 + gam ^ 2)) ≤ 1 / gam ^ 3 := by
      rw [div_le_div_iff₀ (mul_pos hpos1 hpos2) (by positivity)]
      linarith
    have hxy : |xx - yy| ≤ 2 * (d : ℝ) * eta := by
      simpa only [xx, yy, sub_sub_sub_cancel_right] using ha_diff
    calc
      |xx - yy| * |yy + xx| / ((xx ^ 2 + gam ^ 2) * (yy ^ 2 + gam ^ 2))
          = |xx - yy| * (|yy + xx| / ((xx ^ 2 + gam ^ 2) * (yy ^ 2 + gam ^ 2))) := by ring
      _ ≤ (2 * (d : ℝ) * eta) * (1 / gam ^ 3) :=
            mul_le_mul hxy hfrac (by positivity) (by positivity)
      _ = 2 * (d : ℝ) / gam ^ 3 * eta := by ring
  have hp_sq_diff : |propSq en' gam qq ^ 2 - propSq en' gam qq' ^ 2| ≤
      4 * (d : ℝ) / gam ^ 5 * eta := by
    have hfac : propSq en' gam qq ^ 2 - propSq en' gam qq' ^ 2 =
        (propSq en' gam qq - propSq en' gam qq') * (propSq en' gam qq + propSq en' gam qq') := by
      ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (hp_nonneg qq) (hp_nonneg qq'))]
    calc
      |propSq en' gam qq - propSq en' gam qq'| * (propSq en' gam qq + propSq en' gam qq')
          ≤ (2 * (d : ℝ) / gam ^ 3 * eta) * (1 / gam ^ 2 + 1 / gam ^ 2) :=
            mul_le_mul hp_diff (add_le_add (hp_le qq) (hp_le qq'))
              (add_nonneg (hp_nonneg qq) (hp_nonneg qq')) (by positivity)
      _ = 4 * (d : ℝ) / gam ^ 5 * eta := by field_simp [hgam.ne']; ring
  have hsplit : velDot kk qq ^ 2 * propSq en' gam qq ^ 2 -
        velDot kk qq' ^ 2 * propSq en' gam qq' ^ 2 =
      (velDot kk qq ^ 2 - velDot kk qq' ^ 2) * propSq en' gam qq ^ 2 +
        velDot kk qq' ^ 2 * (propSq en' gam qq ^ 2 - propSq en' gam qq' ^ 2) := by ring
  rw [hsplit]
  have hp1_sq : propSq en' gam qq ^ 2 ≤ 1 / gam ^ 4 := by
    have h1 : propSq en' gam qq ^ 2 ≤ (1 / gam ^ 2) ^ 2 :=
      pow_le_pow_left₀ (hp_nonneg qq) (hp_le qq) 2
    have h2 : (1 / gam ^ 2) ^ 2 = 1 / gam ^ 4 := by ring
    linarith
  have ht1 : |(velDot kk qq ^ 2 - velDot kk qq' ^ 2) * propSq en' gam qq ^ 2| ≤
      (8 * (d : ℝ) / gam ^ 4) * delSq * eta := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (propSq en' gam qq))]
    calc
      |velDot kk qq ^ 2 - velDot kk qq' ^ 2| * propSq en' gam qq ^ 2
          ≤ (8 * (d : ℝ) * delSq * eta) * (1 / gam ^ 4) :=
            mul_le_mul hv_sq_diff hp1_sq (sq_nonneg _) (by positivity)
      _ = (8 * (d : ℝ) / gam ^ 4) * delSq * eta := by ring
  have ht2 : |velDot kk qq' ^ 2 * (propSq en' gam qq ^ 2 - propSq en' gam qq' ^ 2)| ≤
      (16 * (d : ℝ) ^ 2 / gam ^ 5) * delSq * eta := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (velDot kk qq'))]
    calc
      velDot kk qq' ^ 2 * |propSq en' gam qq ^ 2 - propSq en' gam qq' ^ 2|
          ≤ (4 * (d : ℝ) * delSq) * (4 * (d : ℝ) / gam ^ 5 * eta) :=
            mul_le_mul hv2_sq hp_sq_diff (abs_nonneg _) (by positivity)
      _ = (16 * (d : ℝ) ^ 2 / gam ^ 5) * delSq * eta := by ring
  have htri := abs_add_le
    ((velDot kk qq ^ 2 - velDot kk qq' ^ 2) * propSq en' gam qq ^ 2)
    (velDot kk qq' ^ 2 * (propSq en' gam qq ^ 2 - propSq en' gam qq' ^ 2))
  have hcomb : (8 * (d : ℝ) / gam ^ 4) * delSq * eta + (16 * (d : ℝ) ^ 2 / gam ^ 5) * delSq * eta =
      ((8 * (d : ℝ) / gam ^ 4 + 16 * (d : ℝ) ^ 2 / gam ^ 5) * delSq) * eta := by ring
  linarith

/-! ## Step 4: the integrals of `v_a v_b` with `a ≠ b` vanish -/

private lemma measurePreserving_neg_cell :
    MeasurePreserving (fun xx : ℝ => -xx) filterboundsCell filterboundsCell := by
  refine ⟨measurable_neg, ?_⟩
  ext ss hss
  rw [Measure.map_apply measurable_neg hss, filterboundsCell, Measure.smul_apply,
    Measure.smul_apply, Measure.restrict_apply (measurable_neg hss), Measure.restrict_apply hss]
  congr 1
  have hico : ∀ tt : Set ℝ,
      volume (tt ∩ Set.Ico (-Real.pi) Real.pi) = volume (tt ∩ Set.Ioo (-Real.pi) Real.pi) := by
    intro tt
    have hdecomp : tt ∩ Set.Ico (-Real.pi) Real.pi =
        (tt ∩ Set.Ioo (-Real.pi) Real.pi) ∪ (tt ∩ {-Real.pi}) := by
      ext xx
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx1, hx2, hx3⟩
        rcases eq_or_lt_of_le hx2 with rfl | hlt
        · exact Or.inr ⟨hx1, rfl⟩
        · exact Or.inl ⟨hx1, hlt, hx3⟩
      · rintro (⟨hx1, hx2, hx3⟩ | ⟨hx1, rfl⟩)
        · exact ⟨hx1, hx2.le, hx3⟩
        · exact ⟨hx1, le_rfl, by linarith [Real.pi_pos]⟩
    have hnull : volume (tt ∩ {-Real.pi}) = 0 :=
      measure_mono_null Set.inter_subset_right (measure_singleton (-Real.pi))
    rw [hdecomp]
    exact le_antisymm
      (calc
        volume ((tt ∩ Set.Ioo (-Real.pi) Real.pi) ∪ (tt ∩ {-Real.pi}))
            ≤ volume (tt ∩ Set.Ioo (-Real.pi) Real.pi) + volume (tt ∩ {-Real.pi}) :=
              measure_union_le _ _
        _ = volume (tt ∩ Set.Ioo (-Real.pi) Real.pi) := by rw [hnull, add_zero])
      (measure_mono Set.subset_union_left)
  rw [hico, hico]
  have hpre : (fun xx : ℝ => -xx) ⁻¹' ss ∩ Set.Ioo (-Real.pi) Real.pi =
      (fun xx : ℝ => -xx) ⁻¹' (ss ∩ Set.Ioo (-Real.pi) Real.pi) := by
    ext xx
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩⟩
  rw [hpre]
  let tt : Set ℝ := ss ∩ Set.Ioo (-Real.pi) Real.pi
  let tt' : Set ℝ := (fun xx : ℝ => -xx) ⁻¹' tt
  have hmT : MeasurableSet tt := hss.inter measurableSet_Ioo
  have hmT' : MeasurableSet tt' := measurable_neg hmT
  have htt_sub : tt ⊆ Set.Ioc (-Real.pi) Real.pi := fun xx hx => ⟨hx.2.1, hx.2.2.le⟩
  have htt'_sub : tt' ⊆ Set.Ioc (-Real.pi) Real.pi := fun xx hx =>
    ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩
  have hfin_ico : volume (Set.Ico (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hfinT : volume tt ≠ ⊤ := ne_top_of_le_ne_top hfin_ico
    (measure_mono fun xx hx => ⟨hx.2.1.le, hx.2.2⟩)
  have hfinT' : volume tt' ≠ ⊤ := ne_top_of_le_ne_top hfin_ico
    (measure_mono fun xx hx => ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩)
  have hint_neg : ∫ xx in (-Real.pi)..Real.pi,
      (fun yy : ℝ => tt.indicator (fun _ => (1 : ℝ)) yy) (-xx) =
      ∫ xx in (-Real.pi)..Real.pi, tt.indicator (fun _ => (1 : ℝ)) xx := by
    rw [intervalIntegral.integral_comp_neg, neg_neg]
  have hind_eq : (fun xx : ℝ => tt.indicator (fun _ => (1 : ℝ)) (-xx)) =
      tt'.indicator (fun _ => (1 : ℝ)) := by
    ext xx
    simp only [Set.indicator]
    by_cases hmem : -xx ∈ tt
    · rw [if_pos hmem, if_pos (show xx ∈ tt' from hmem)]
    · rw [if_neg hmem, if_neg (show xx ∉ tt' from hmem)]
  rw [hind_eq, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hint_neg
  have hset_eq : ∀ uu : Set ℝ, MeasurableSet uu → uu ⊆ Set.Ioc (-Real.pi) Real.pi →
      ∫ xx in Set.Ioc (-Real.pi) Real.pi, uu.indicator (fun _ => (1 : ℝ)) xx =
        (volume uu).toReal := by
    intro uu huu hsub
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun xx hx => by
      simp only [Set.indicator]
      exact if_neg fun hmem => hx (hsub hmem)]
    rw [integral_indicator huu, integral_const, Measure.real, Measure.restrict_apply_univ,
      smul_eq_mul, mul_one]
  rw [hset_eq tt' hmT' htt'_sub, hset_eq tt hmT htt_sub] at hint_neg
  change volume tt' = volume tt
  rw [← ENNReal.ofReal_toReal hfinT', ← ENNReal.ofReal_toReal hfinT, hint_neg]

private def reflCoord (aa : Fin d) (qq : Fin d → ℝ) : Fin d → ℝ :=
  fun jj => if jj = aa then -qq jj else qq jj

private lemma measurePreserving_reflCoord (aa : Fin d) :
    MeasurePreserving (reflCoord aa) (momentum d) (momentum d) := by
  have hmeas : Measurable (reflCoord aa) := by
    refine measurable_pi_lambda fun jj => ?_
    have hpi : Measurable (fun qq : Fin d → ℝ => qq jj) := measurable_pi_apply jj
    by_cases hja : jj = aa
    · have hfn : (fun qq : Fin d → ℝ => reflCoord aa qq jj) = fun qq => -qq jj := by
        ext qq; simp [reflCoord, hja]
      rw [hfn]
      exact hpi.neg
    · have hfn : (fun qq : Fin d → ℝ => reflCoord aa qq jj) = fun qq => qq jj := by
        ext qq; simp [reflCoord, hja]
      rw [hfn]
      exact hpi
  refine ⟨hmeas, ?_⟩
  rw [filterbounds_momentum_eq]
  symm
  apply Measure.pi_eq
  intro ss hss
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hss)]
  have hpre : reflCoord aa ⁻¹' Set.univ.pi ss =
      Set.univ.pi fun jj => if jj = aa then (fun xx : ℝ => -xx) ⁻¹' ss jj else ss jj := by
    ext qq
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, reflCoord]
    refine forall_congr' fun jj => imp_congr_right fun _ => ?_
    split_ifs <;> rfl
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun jj _ => ?_
  split_ifs with hja
  · rw [← Measure.map_apply measurable_neg (hss jj), measurePreserving_neg_cell.map_eq]
  · rfl

private lemma integral_vel_cross_zero (en' gam : ℝ) (hgam : 0 < gam)
    (aa bb : Fin d) (hne : aa ≠ bb) :
    ∫ qq, (2 * Real.sin (qq aa)) * (2 * Real.sin (qq bb)) *
        propSq en' gam qq ^ 2 ∂momentum d = 0 := by
  have hcont : Continuous fun qq : Fin d → ℝ =>
      (2 * Real.sin (qq aa)) * (2 * Real.sin (qq bb)) * propSq en' gam qq ^ 2 :=
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_apply aa))).mul
      (continuous_const.mul (Real.continuous_sin.comp (continuous_apply bb)))).mul
      ((continuous_propSq en' gam hgam).pow 2)
  have hrefl := measurePreserving_reflCoord aa
  have heq : ∫ qq, (2 * Real.sin (qq aa)) * (2 * Real.sin (qq bb)) *
        propSq en' gam qq ^ 2 ∂momentum d =
      ∫ qq, (2 * Real.sin (reflCoord aa qq aa)) * (2 * Real.sin (reflCoord aa qq bb)) *
        propSq en' gam (reflCoord aa qq) ^ 2 ∂momentum d := by
    conv_lhs => rw [← hrefl.map_eq]
    exact integral_map hrefl.measurable.aemeasurable hcont.aestronglyMeasurable
  have hneg : ∀ qq : Fin d → ℝ,
      (2 * Real.sin (reflCoord aa qq aa)) * (2 * Real.sin (reflCoord aa qq bb)) *
          propSq en' gam (reflCoord aa qq) ^ 2 =
        -((2 * Real.sin (qq aa)) * (2 * Real.sin (qq bb)) * propSq en' gam qq ^ 2) := by
    intro qq
    have hdisp : dispersion (reflCoord aa qq) = dispersion qq := by
      rw [dispersion_eq_neg_two_sum_cos, dispersion_eq_neg_two_sum_cos]
      congr 1
      refine Finset.sum_congr rfl fun jj _ => ?_
      simp only [reflCoord]
      split_ifs
      · exact Real.cos_neg _
      · rfl
    have haa : reflCoord aa qq aa = -qq aa := if_pos rfl
    have hbb : reflCoord aa qq bb = qq bb := if_neg hne.symm
    rw [haa, hbb, Real.sin_neg, propSq, propSq, hdisp]
    ring
  simp_rw [hneg, integral_neg] at heq
  linarith

private lemma integral_velDot_sq_propSq_sq (kk : Fin d → ℝ) (en' gam : ℝ) (hgam : 0 < gam) :
    ∫ qq, velDot kk qq ^ 2 * propSq en' gam qq ^ 2 ∂momentum d =
      ∑ ll : Fin d, kk ll ^ 2 *
        ∫ qq, (2 * Real.sin (qq ll)) ^ 2 * propSq en' gam qq ^ 2 ∂momentum d := by
  haveI : IsProbabilityMeasure (momentum d) := filterbounds_isProbabilityMeasure_momentum
  have hexp : ∀ qq : Fin d → ℝ,
      velDot kk qq ^ 2 * propSq en' gam qq ^ 2 =
        ∑ aa : Fin d, ∑ bb : Fin d,
          (kk aa * kk bb) *
            ((2 * Real.sin (qq aa)) * (2 * Real.sin (qq bb)) * propSq en' gam qq ^ 2) := by
    intro qq
    unfold velDot
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun aa _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun bb _ => by ring
  have hint_pair : ∀ aa bb : Fin d,
      Integrable (fun qq : Fin d → ℝ =>
        (kk aa * kk bb) *
          ((2 * Real.sin (qq aa)) * (2 * Real.sin (qq bb)) * propSq en' gam qq ^ 2))
        (momentum d) := by
    intro aa bb
    have hcont : Continuous fun qq : Fin d → ℝ =>
        (kk aa * kk bb) *
          ((2 * Real.sin (qq aa)) * (2 * Real.sin (qq bb)) * propSq en' gam qq ^ 2) :=
      continuous_const.mul
        (((continuous_const.mul (Real.continuous_sin.comp (continuous_apply aa))).mul
          (continuous_const.mul (Real.continuous_sin.comp (continuous_apply bb)))).mul
          ((continuous_propSq en' gam hgam).pow 2))
    refine Integrable.mono' (integrable_const (|kk aa * kk bb| * (4 / gam ^ 4)))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun qq => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hprod : |(2 * Real.sin (qq aa)) * (2 * Real.sin (qq bb)) * propSq en' gam qq ^ 2| ≤
        4 / gam ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos,
        abs_of_nonneg (sq_nonneg (propSq en' gam qq))]
      have h1 : |Real.sin (qq aa)| ≤ 1 := Real.abs_sin_le_one _
      have h2 : |Real.sin (qq bb)| ≤ 1 := Real.abs_sin_le_one _
      have h3 : propSq en' gam qq ^ 2 ≤ 1 / gam ^ 4 := by
        have hp : 0 ≤ propSq en' gam qq := by unfold propSq; positivity
        have hple : propSq en' gam qq ≤ 1 / gam ^ 2 := by
          unfold propSq; rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
        have hsq : propSq en' gam qq ^ 2 ≤ (1 / gam ^ 2) ^ 2 := pow_le_pow_left₀ hp hple 2
        have h4 : (1 / gam ^ 2) ^ 2 = 1 / gam ^ 4 := by ring
        linarith
      have hsin : 2 * |Real.sin (qq aa)| * (2 * |Real.sin (qq bb)|) ≤ 4 := by
        nlinarith [abs_nonneg (Real.sin (qq aa)), abs_nonneg (Real.sin (qq bb))]
      calc
        2 * |Real.sin (qq aa)| * (2 * |Real.sin (qq bb)|) * propSq en' gam qq ^ 2
            ≤ 4 * (1 / gam ^ 4) := mul_le_mul hsin h3 (sq_nonneg _) (by positivity)
        _ = 4 / gam ^ 4 := by ring
    exact mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
  simp_rw [hexp]
  rw [integral_finset_sum _ fun aa _ => integrable_finset_sum _ fun bb _ => hint_pair aa bb]
  refine Finset.sum_congr rfl fun aa _ => ?_
  rw [integral_finset_sum _ fun bb _ => hint_pair aa bb]
  have hdiag : ∀ bb : Fin d, bb ≠ aa →
      ∫ qq, (kk aa * kk bb) *
        ((2 * Real.sin (qq aa)) * (2 * Real.sin (qq bb)) * propSq en' gam qq ^ 2) ∂momentum d = 0 := by
    intro bb hba
    rw [integral_const_mul, integral_vel_cross_zero en' gam hgam aa bb hba.symm, mul_zero]
  rw [Finset.sum_eq_single aa (fun bb _ hba => hdiag bb hba)
    (fun hmem => (hmem (Finset.mem_univ aa)).elim)]
  rw [integral_const_mul, sq]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun qq => by ring)

/-! ## Step 5: the Lorentzian limit, uniform in the energy -/

private lemma exists_cutoff (U : Set ℝ) (hU : IsOpen U) (K : Set ℝ)
    (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U) :
    ∃ (chi : ℝ → ℝ) (rad : ℝ) (suppSet : Set ℝ),
      0 < rad ∧ Continuous chi ∧ IsCompact suppSet ∧ IsClosed suppSet ∧ suppSet ⊆ U ∧
      (∀ ee, 0 ≤ chi ee ∧ chi ee ≤ 1) ∧
      (∀ en ∈ K, ∀ ee, |ee - en| ≤ rad → chi ee = 1) ∧
      (∀ ee, ee ∉ suppSet → chi ee = 0) := by
  obtain ⟨radB, hKball⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let rad0 : ℝ := max radB 1
  have hrad0 : 0 < rad0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKball0 : K ⊆ Metric.closedBall (0 : ℝ) rad0 :=
    hKball.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let openU' : Set ℝ := U ∩ Metric.ball (0 : ℝ) (rad0 + 1)
  have hopenU' : IsOpen openU' := hU.inter Metric.isOpen_ball
  have hKU' : K ⊆ openU' := fun en hen => ⟨hKU hen, by
    have hmem := hKball0 hen
    simp only [Metric.mem_closedBall, Metric.mem_ball] at hmem ⊢
    linarith⟩
  have hcompl_ne : openU'ᶜ.Nonempty := ⟨rad0 + 2, fun hmem => by
    have h2 := hmem.2
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at h2
    rw [abs_of_pos (by linarith)] at h2
    linarith⟩
  have hpos_dist : ∀ en ∈ K, 0 < Metric.infDist en openU'ᶜ := by
    intro en hen
    obtain ⟨rr, hrr, hball⟩ := Metric.isOpen_iff.mp hopenU' en (hKU' hen)
    have hle : rr ≤ Metric.infDist en openU'ᶜ := (Metric.le_infDist hcompl_ne).mpr fun zz hzz => by
      by_contra hlt
      push_neg at hlt
      exact hzz (hball (by simpa [Metric.mem_ball, dist_comm] using hlt))
    exact lt_of_lt_of_le hrr hle
  obtain ⟨enMin, henMin, hmin⟩ :=
    hK.exists_isMinOn hKne (Metric.continuous_infDist_pt openU'ᶜ).continuousOn
  let del0 : ℝ := Metric.infDist enMin openU'ᶜ
  have hdel0 : 0 < del0 := hpos_dist enMin henMin
  let rad : ℝ := del0 / 3
  have hrad : 0 < rad := by positivity
  let chi : ℝ → ℝ := fun ee => max 0 (min 1 (2 - Metric.infDist ee K / rad))
  let suppSet : Set ℝ := {ee : ℝ | Metric.infDist ee K ≤ 2 * rad}
  have hsupp_closed : IsClosed suppSet :=
    isClosed_le (Metric.continuous_infDist_pt K) continuous_const
  have hsupp_sub_U' : suppSet ⊆ openU' := by
    intro ee hee
    have hlt : Metric.infDist ee K < del0 := by
      have hle : Metric.infDist ee K ≤ 2 * rad := hee
      have hrad_eq : rad = del0 / 3 := rfl
      linarith
    obtain ⟨en, hen, hdist⟩ := (Metric.infDist_lt_iff hKne).mp hlt
    by_contra hnot
    have hle1 : del0 ≤ Metric.infDist en openU'ᶜ := hmin hen
    have hle2 : Metric.infDist en openU'ᶜ ≤ dist en ee := Metric.infDist_le_dist_of_mem hnot
    rw [dist_comm] at hle2
    linarith
  have hsupp_comp : IsCompact suppSet := by
    have hball : suppSet ⊆ Metric.closedBall (0 : ℝ) (rad0 + 1) :=
      fun ee hee => Metric.ball_subset_closedBall (hsupp_sub_U' hee).2
    exact (isCompact_closedBall (0 : ℝ) (rad0 + 1)).of_isClosed_subset hsupp_closed hball
  refine ⟨chi, rad, suppSet, hrad, ?_, hsupp_comp, hsupp_closed,
    fun ee hee => (hsupp_sub_U' hee).1, ?_, ?_, ?_⟩
  · exact continuous_const.max
      (continuous_const.min (continuous_const.sub ((Metric.continuous_infDist_pt K).div_const rad)))
  · intro ee
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · intro en hen ee hclose
    have hinf : Metric.infDist ee K ≤ rad := by
      calc
        Metric.infDist ee K ≤ dist ee en := Metric.infDist_le_dist_of_mem hen
        _ = |ee - en| := Real.dist_eq ee en
        _ ≤ rad := hclose
    have hdiv : Metric.infDist ee K / rad ≤ 1 := (div_le_one hrad).mpr hinf
    simp only [chi]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · intro ee hnot
    have hgt : 2 * rad < Metric.infDist ee K := lt_of_not_ge hnot
    have hdiv : 2 < Metric.infDist ee K / rad := (lt_div_iff₀ hrad).mpr hgt
    simp only [chi]
    exact max_eq_left (le_trans (min_le_right _ _) (by linarith))

private lemma uniform_lorentzian_velocity (U : Set ℝ) (hU : IsOpen U) (K : Set ℝ)
    (hK : IsCompact K) (hKne : K.Nonempty) (hKU : K ⊆ U) (σ : ℝ → ℝ)
    (hσ : IsVelocityDensity d U σ) (eps5 : ℝ) (heps5 : 0 < eps5) :
    ∃ (bnd : ℝ), 0 ≤ bnd ∧ (∀ en ∈ K, |σ en| ≤ bnd) ∧
    ∃ (del5 gam5 : ℝ), 0 < del5 ∧ 0 < gam5 ∧
      ∀ (en en' gam : ℝ), en ∈ K → |en' - en| ≤ del5 → 0 < gam → gam ≤ gam5 →
        ∀ ll : Fin d,
          |gam ^ 3 * ∫ qq, (2 * Real.sin (qq ll)) ^ 2 *
              (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ∂momentum d -
            Real.pi / 2 * σ en| ≤ eps5 := by
  haveI : IsProbabilityMeasure (momentum d) := filterbounds_isProbabilityMeasure_momentum
  obtain ⟨chi, rad, suppSet, hrad, hchi_cont, hS_comp, hS_closed, hS_sub,
    hchi_range, hchi_one, hchi_zero⟩ := exists_cutoff U hU K hK hKne hKU
  let gg : ℝ → ℝ := fun ee => chi ee * σ ee
  have hgg_zero : ∀ ee, ee ∉ suppSet → gg ee = 0 := fun ee hee => by
    simp [gg, hchi_zero ee hee]
  have hgg_cont : Continuous gg := by
    rw [continuous_iff_continuousAt]
    intro ee
    by_cases heU : ee ∈ U
    · exact (hchi_cont.continuousOn.mul hσ.1).continuousAt (hU.mem_nhds heU)
    · have heSc : ee ∈ suppSetᶜ := fun hmem => heU (hS_sub hmem)
      have hnhds : suppSetᶜ ∈ 𝓝 ee := hS_closed.isOpen_compl.mem_nhds heSc
      have hev : gg =ᶠ[𝓝 ee] fun _ => (0 : ℝ) :=
        Filter.mem_of_superset hnhds fun xx hxx => hgg_zero xx hxx
      exact continuousAt_const.congr hev.symm
  obtain ⟨bnd0, hbnd0⟩ := hS_comp.exists_bound_of_continuousOn hgg_cont.continuousOn
  let bnd : ℝ := max bnd0 0
  have hbnd_nonneg : 0 ≤ bnd := le_max_right _ _
  have hgg_bnd : ∀ ee : ℝ, |gg ee| ≤ bnd := by
    intro ee
    by_cases hee : ee ∈ suppSet
    · exact le_trans (by simpa [Real.norm_eq_abs] using hbnd0 ee hee) (le_max_left _ _)
    · rw [hgg_zero ee hee, abs_zero]
      exact hbnd_nonneg
  have hσ_bnd : ∀ en ∈ K, |σ en| ≤ bnd := by
    intro en hen
    have hchi1 : chi en = 1 := hchi_one en hen en (by simp [hrad.le])
    simpa [gg, hchi1] using hgg_bnd en
  let eps' : ℝ := eps5 / (3 * (Real.pi / 2))
  have heps' : 0 < eps' := by positivity
  have hex_uc : ∃ rho0 : ℝ, 0 < rho0 ∧ ∀ xx yy : ℝ, |xx - yy| < rho0 → |gg xx - gg yy| < eps' := by
    have hpt : ∀ cc : ℝ, ∃ radC : ℝ, 0 < radC ∧
        ∀ xx : ℝ, |xx - cc| < radC → |gg xx - gg cc| < eps' / 2 := by
      intro cc
      obtain ⟨radC, hradC, hcontC⟩ :=
        Metric.continuous_iff.mp hgg_cont cc (eps' / 2) (by positivity)
      exact ⟨radC, hradC, fun xx hxx => by
        simpa only [Real.dist_eq] using hcontC xx (by simpa only [Real.dist_eq] using hxx)⟩
    choose radFn hradFn_pos hradFn_spec using hpt
    have hcov : suppSet ⊆ ⋃ cc : ℝ, Metric.ball cc (radFn cc / 2) := fun cc _ =>
      Set.mem_iUnion.mpr ⟨cc, Metric.mem_ball_self (by have hrc := hradFn_pos cc; positivity)⟩
    obtain ⟨finS, hfinS⟩ := hS_comp.elim_finite_subcover
      (fun cc : ℝ => Metric.ball cc (radFn cc / 2)) (fun _ => Metric.isOpen_ball) hcov
    have hex_min : ∀ ss : Finset ℝ, ∃ rho0 : ℝ, 0 < rho0 ∧ ∀ cc ∈ ss, rho0 ≤ radFn cc / 2 := by
      intro ss
      induction ss using Finset.induction with
      | empty => exact ⟨1, one_pos, by simp⟩
      | @insert ccRest ssRest _ ih =>
        obtain ⟨rhoRest, hrhoRest_pos, hrhoRest_le⟩ := ih
        refine ⟨min (radFn ccRest / 2) rhoRest,
          lt_min (by have hrc := hradFn_pos ccRest; positivity) hrhoRest_pos, ?_⟩
        intro ccMem hccMem
        rcases Finset.mem_insert.mp hccMem with rfl | hmemRest
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (hrhoRest_le ccMem hmemRest)
    obtain ⟨rho0, hrho0_pos, hrho0_le⟩ := hex_min finS
    refine ⟨rho0, hrho0_pos, fun xx yy hxy => ?_⟩
    by_cases hxS : xx ∈ suppSet
    · obtain ⟨cc, hcc_mem, hx_ball⟩ := Set.mem_iUnion₂.mp (hfinS hxS)
      rw [Metric.mem_ball, Real.dist_eq] at hx_ball
      have hrc := hrho0_le cc hcc_mem
      have hxc : |xx - cc| < radFn cc := by linarith
      have hyc : |yy - cc| < radFn cc := by
        have htri : |yy - cc| ≤ |yy - xx| + |xx - cc| := by
          have : yy - cc = (yy - xx) + (xx - cc) := by ring
          rw [this]; exact abs_add_le _ _
        rw [abs_sub_comm yy xx] at htri
        linarith
      have hgx := hradFn_spec cc xx hxc
      have hgy := hradFn_spec cc yy hyc
      have htri : |gg xx - gg yy| ≤ |gg xx - gg cc| + |gg cc - gg yy| := by
        have : gg xx - gg yy = (gg xx - gg cc) + (gg cc - gg yy) := by ring
        rw [this]; exact abs_add_le _ _
      rw [abs_sub_comm (gg cc) (gg yy)] at htri
      linarith
    · by_cases hyS : yy ∈ suppSet
      · obtain ⟨cc, hcc_mem, hy_ball⟩ := Set.mem_iUnion₂.mp (hfinS hyS)
        rw [Metric.mem_ball, Real.dist_eq] at hy_ball
        have hrc := hrho0_le cc hcc_mem
        have hyc : |yy - cc| < radFn cc := by linarith
        have hxc : |xx - cc| < radFn cc := by
          have htri : |xx - cc| ≤ |xx - yy| + |yy - cc| := by
            have : xx - cc = (xx - yy) + (yy - cc) := by ring
            rw [this]; exact abs_add_le _ _
          linarith
        have hgx := hradFn_spec cc xx hxc
        have hgy := hradFn_spec cc yy hyc
        have htri : |gg xx - gg yy| ≤ |gg xx - gg cc| + |gg cc - gg yy| := by
          have : gg xx - gg yy = (gg xx - gg cc) + (gg cc - gg yy) := by ring
          rw [this]; exact abs_add_le _ _
        rw [abs_sub_comm (gg cc) (gg yy)] at htri
        linarith
      · rw [hgg_zero xx hxS, hgg_zero yy hyS, sub_self, abs_zero]
        exact heps'
  obtain ⟨rho0, hrho0, huc⟩ := hex_uc
  let rho : ℝ := rho0 / 2
  have hrho : 0 < rho := by positivity
  let del5 : ℝ := min (rad / 2) (rho / 2)
  have hdel5 : 0 < del5 := lt_min (by positivity) (by positivity)
  let gam_tail : ℝ := min 1 ((eps5 / 3) / (64 / rad ^ 4 + 1))
  let gam_core : ℝ := (eps5 / 3) / (2 * bnd / rho + 1)
  let gam5 : ℝ := min gam_tail gam_core
  have hgam5 : 0 < gam5 := lt_min (lt_min one_pos (by positivity)) (by positivity)
  refine ⟨bnd, hbnd_nonneg, hσ_bnd, del5, gam5, hdel5, hgam5, ?_⟩
  intro en en' gam hen hclose hgam hgam_le ll
  have hlor := prop_3_3_lorentzian gam hgam
  have hlor_cont : Continuous fun ee : ℝ => (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ :=
    ((((continuous_id.sub continuous_const).pow 2).add continuous_const).pow 2).inv₀
      fun ee => ne_of_gt (pow_pos (add_pos_of_nonneg_of_pos (sq_nonneg (ee - en')) (pow_pos hgam 2)) 2)
  have hint1_0 : Integrable (fun xx : ℝ => ((xx ^ 2 + gam ^ 2) ^ 2)⁻¹) := by
    by_contra hnot
    have h0 := integral_undef hnot
    have hpos : (0 : ℝ) < Real.pi / (2 * gam ^ 3) := by positivity
    linarith [hlor.1]
  have hint2_0 : Integrable (fun xx : ℝ => |xx| * ((xx ^ 2 + gam ^ 2) ^ 2)⁻¹) := by
    by_contra hnot
    have h0 := integral_undef hnot
    have hpos : (0 : ℝ) < (gam ^ 2)⁻¹ := by positivity
    linarith [hlor.2]
  have hint1 : Integrable (fun ee : ℝ => (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) :=
    hint1_0.comp_sub_right en'
  have hint2 : Integrable (fun ee : ℝ => |ee - en'| * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) :=
    hint2_0.comp_sub_right en'
  have hval1 : ∫ ee : ℝ, (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ = Real.pi / (2 * gam ^ 3) :=
    (integral_sub_right_eq_self (fun xx : ℝ => ((xx ^ 2 + gam ^ 2) ^ 2)⁻¹) en').trans hlor.1
  have hval2 : ∫ ee : ℝ, |ee - en'| * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ = (gam ^ 2)⁻¹ :=
    (integral_sub_right_eq_self (fun xx : ℝ => |xx| * ((xx ^ 2 + gam ^ 2) ^ 2)⁻¹) en').trans hlor.2
  let ff : ℝ → ℝ := fun ee => chi ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹
  have hff_cont : Continuous ff := hchi_cont.mul hlor_cont
  have hff_tsupp : tsupport ff ⊆ suppSet := closure_minimal
    (fun ee hee => by by_contra hnot; exact hee (by simp [ff, hchi_zero ee hnot])) hS_closed
  have hff_supp : HasCompactSupport ff := hS_comp.of_isClosed_subset isClosed_closure hff_tsupp
  have hsin_sq_le : ∀ qq : Fin d → ℝ, (2 * Real.sin (qq ll)) ^ 2 ≤ 4 := fun qq => by
    have hsq := sq_le_sq_of_abs_le (Real.abs_sin_le_one (qq ll))
    nlinarith
  have hlor_le : ∀ qq : Fin d → ℝ, (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ≤ (gam ^ 4)⁻¹ :=
    fun qq => by
      have hge : gam ^ 4 ≤ ((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2 := by
        calc
          gam ^ 4 = (gam ^ 2) ^ 2 := by ring
          _ ≤ ((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg gam) (by linarith [sq_nonneg (dispersion qq - en')]) 2
      exact inv_anti₀ (by positivity) hge
  have hvel_cont : Continuous fun qq : Fin d → ℝ => (2 * Real.sin (qq ll)) ^ 2 :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_apply ll))).pow 2
  have hpart1_int : Integrable (fun qq : Fin d → ℝ =>
      (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ *
        (2 * Real.sin (qq ll)) ^ 2) (momentum d) := by
    have hcont : Continuous fun qq : Fin d → ℝ =>
        (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ *
          (2 * Real.sin (qq ll)) ^ 2 :=
      ((continuous_const.sub (hchi_cont.comp filterbounds_continuous_dispersion)).mul
        (hlor_cont.comp filterbounds_continuous_dispersion)).mul hvel_cont
    refine Integrable.mono' (integrable_const (4 / gam ^ 4)) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun qq => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      have hcr := hchi_range (dispersion qq)
      exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg _))]
    have h1 : 1 - chi (dispersion qq) ≤ 1 := by linarith [(hchi_range (dispersion qq)).1]
    have h4 : (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ≤
        (gam ^ 4)⁻¹ := by
      calc
        (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹
            ≤ 1 * (gam ^ 4)⁻¹ := mul_le_mul h1 (hlor_le qq) (by positivity) zero_le_one
        _ = (gam ^ 4)⁻¹ := one_mul _
    calc
      (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ *
          (2 * Real.sin (qq ll)) ^ 2
          ≤ (gam ^ 4)⁻¹ * 4 := mul_le_mul h4 (hsin_sq_le qq) (sq_nonneg _) (by positivity)
      _ = 4 / gam ^ 4 := by ring
  have hpart2_int : Integrable (fun qq : Fin d → ℝ =>
      ff (dispersion qq) * (2 * Real.sin (qq ll)) ^ 2) (momentum d) := by
    have hcont : Continuous fun qq : Fin d → ℝ => ff (dispersion qq) * (2 * Real.sin (qq ll)) ^ 2 :=
      (hff_cont.comp filterbounds_continuous_dispersion).mul hvel_cont
    refine Integrable.mono' (integrable_const (4 / gam ^ 4)) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun qq => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      exact mul_nonneg (mul_nonneg (hchi_range (dispersion qq)).1 (by positivity)) (sq_nonneg _))]
    have h1 : chi (dispersion qq) ≤ 1 := (hchi_range (dispersion qq)).2
    have h4 : ff (dispersion qq) ≤ (gam ^ 4)⁻¹ := by
      calc
        ff (dispersion qq) ≤ 1 * (gam ^ 4)⁻¹ := mul_le_mul h1 (hlor_le qq) (by positivity) zero_le_one
        _ = (gam ^ 4)⁻¹ := one_mul _
    calc
      ff (dispersion qq) * (2 * Real.sin (qq ll)) ^ 2
          ≤ (gam ^ 4)⁻¹ * 4 := mul_le_mul h4 (hsin_sq_le qq) (sq_nonneg _) (by positivity)
      _ = 4 / gam ^ 4 := by ring
  have hsplit_int :
      ∫ qq, (2 * Real.sin (qq ll)) ^ 2 * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ∂momentum d =
        (∫ qq, (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ *
            (2 * Real.sin (qq ll)) ^ 2 ∂momentum d) +
        (∫ qq, ff (dispersion qq) * (2 * Real.sin (qq ll)) ^ 2 ∂momentum d) := by
    rw [← integral_add hpart1_int hpart2_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun qq => by simp only [ff]; ring)
  have htail_bound :
      |gam ^ 3 * ∫ qq, (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ *
          (2 * Real.sin (qq ll)) ^ 2 ∂momentum d| ≤ eps5 / 3 := by
    have hpt_le : ∀ qq : Fin d → ℝ,
        (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ *
          (2 * Real.sin (qq ll)) ^ 2 ≤ 64 / rad ^ 4 := by
      intro qq
      by_cases hnear : |dispersion qq - en| ≤ rad
      · rw [hchi_one en hen (dispersion qq) hnear, sub_self, zero_mul, zero_mul]
        positivity
      · push_neg at hnear
        have hfar : rad / 2 ≤ |dispersion qq - en'| := by
          have hcl : |en' - en| ≤ rad / 2 := le_trans hclose (min_le_left _ _)
          have htri : |dispersion qq - en| ≤ |dispersion qq - en'| + |en' - en| := by
            have : dispersion qq - en = (dispersion qq - en') + (en' - en) := by ring
            rw [this]; exact abs_add_le _ _
          linarith
        have hden : (rad / 2) ^ 4 ≤ ((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2 := by
          have hsq : (rad / 2) ^ 2 ≤ (dispersion qq - en') ^ 2 := by
            simpa [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ rad / 2) hfar 2
          calc
            (rad / 2) ^ 4 = ((rad / 2) ^ 2) ^ 2 := by ring
            _ ≤ ((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg gam]) 2
        have hinv : (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ≤ 16 / rad ^ 4 := by
          have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (rad / 2) ^ 4) hden
          have h2 : ((rad / 2) ^ 4)⁻¹ = 16 / rad ^ 4 := by
            rw [div_pow, inv_div, show (2 : ℝ) ^ 4 = 16 by norm_num]
          linarith
        have h1 : 1 - chi (dispersion qq) ≤ 1 := by linarith [(hchi_range (dispersion qq)).1]
        have h4 : (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ≤
            16 / rad ^ 4 := by
          calc
            (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹
                ≤ 1 * (16 / rad ^ 4) := mul_le_mul h1 hinv (by positivity) zero_le_one
            _ = 16 / rad ^ 4 := one_mul _
        calc
          (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ *
              (2 * Real.sin (qq ll)) ^ 2
              ≤ (16 / rad ^ 4) * 4 := mul_le_mul h4 (hsin_sq_le qq) (sq_nonneg _) (by positivity)
          _ = 64 / rad ^ 4 := by ring
    have hint_nonneg : 0 ≤ ∫ qq, (1 - chi (dispersion qq)) *
        (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ * (2 * Real.sin (qq ll)) ^ 2 ∂momentum d :=
      integral_nonneg fun qq =>
        mul_nonneg (mul_nonneg (by linarith [(hchi_range (dispersion qq)).2]) (by positivity))
          (sq_nonneg _)
    have hint_le : ∫ qq, (1 - chi (dispersion qq)) *
        (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ * (2 * Real.sin (qq ll)) ^ 2 ∂momentum d ≤
        64 / rad ^ 4 := by
      calc
        ∫ qq, (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ *
            (2 * Real.sin (qq ll)) ^ 2 ∂momentum d
            ≤ ∫ _ : Fin d → ℝ, (64 / rad ^ 4 : ℝ) ∂momentum d :=
              integral_mono hpart1_int (integrable_const _) hpt_le
        _ = 64 / rad ^ 4 := by
              rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [abs_of_nonneg (mul_nonneg (by positivity) hint_nonneg)]
    have hgam_le1 : gam ≤ 1 := le_trans hgam_le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hgam_le2 : gam ≤ (eps5 / 3) / (64 / rad ^ 4 + 1) :=
      le_trans hgam_le (le_trans (min_le_left _ _) (min_le_right _ _))
    have hgam3 : gam ^ 3 ≤ gam := by
      have hgam2 : gam ^ 2 ≤ 1 := by nlinarith
      calc
        gam ^ 3 = gam * gam ^ 2 := by ring
        _ ≤ gam * 1 := mul_le_mul_of_nonneg_left hgam2 hgam.le
        _ = gam := mul_one gam
    have hden_pos : (0 : ℝ) < 64 / rad ^ 4 + 1 := by positivity
    calc
      gam ^ 3 * ∫ qq, (1 - chi (dispersion qq)) * (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ *
          (2 * Real.sin (qq ll)) ^ 2 ∂momentum d
          ≤ gam * (64 / rad ^ 4) := mul_le_mul hgam3 hint_le hint_nonneg hgam.le
      _ ≤ ((eps5 / 3) / (64 / rad ^ 4 + 1)) * (64 / rad ^ 4 + 1) :=
            mul_le_mul hgam_le2 (by linarith) (by positivity) (by positivity)
      _ = eps5 / 3 := div_mul_cancel₀ _ hden_pos.ne'
  have hcore_eq :
      ∫ qq, ff (dispersion qq) * (2 * Real.sin (qq ll)) ^ 2 ∂momentum d =
        ∫ ee : ℝ, gg ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ := by
    rw [hσ.2 ll ff hff_cont hff_supp (hff_tsupp.trans hS_sub)]
    have hrew : ∀ ee : ℝ, ff ee * σ ee = gg ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ :=
      fun ee => by simp only [ff, gg]; ring
    simp_rw [hrew]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun ee heU => by
      rw [hgg_zero ee (fun hmem => heU (hS_sub hmem)), zero_mul]
  have hgg_int : Integrable (fun ee : ℝ => gg ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) := by
    have hcont : Continuous fun ee : ℝ => gg ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ :=
      hgg_cont.mul hlor_cont
    refine Integrable.mono' (hint1.const_mul bnd) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ee => ?_)
    have hlor_nn : 0 ≤ (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlor_nn]
    exact mul_le_mul_of_nonneg_right (hgg_bnd ee) hlor_nn
  have hgg_en : gg en = σ en := by
    simp [gg, hchi_one en hen en (by simp [hrad.le])]
  have hcore_bound :
      |gam ^ 3 * (∫ ee : ℝ, gg ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) -
          Real.pi / 2 * σ en| ≤ 2 * eps5 / 3 := by
    rw [← hgg_en]
    have hrew : gam ^ 3 * (∫ ee : ℝ, gg ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) -
          Real.pi / 2 * gg en =
        gam ^ 3 * ∫ ee : ℝ, (gg ee - gg en) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ := by
      have hsub : ∫ ee : ℝ, (gg ee - gg en) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ =
          (∫ ee : ℝ, gg ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) -
            gg en * (Real.pi / (2 * gam ^ 3)) := by
        have hfn : (fun ee : ℝ => (gg ee - gg en) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) =
            fun ee => gg ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ -
              gg en * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ := by
          ext ee; ring
        rw [hfn, integral_sub hgg_int (hint1.const_mul (gg en)), integral_const_mul, hval1]
      have hterm : Real.pi / 2 * gg en = gam ^ 3 * (gg en * (Real.pi / (2 * gam ^ 3))) := by
        field_simp [hgam.ne'] <;> ring
      rw [hsub, mul_sub, hterm]
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < gam ^ 3)]
    have hpt : ∀ ee : ℝ,
        |(gg ee - gg en) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹| ≤
          eps' * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ +
            (2 * bnd / rho) * (|ee - en'| * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) := by
      intro ee
      have hlor_nn : 0 ≤ (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ := by positivity
      rw [abs_mul, abs_of_nonneg hlor_nn]
      have hdiff_le : |gg ee - gg en| ≤ eps' + (2 * bnd / rho) * |ee - en'| := by
        by_cases hnear : |ee - en'| < rho
        · have hdist : |ee - en| < rho0 := by
            have hcl : |en' - en| ≤ rho / 2 := le_trans hclose (min_le_right _ _)
            have htri : |ee - en| ≤ |ee - en'| + |en' - en| := by
              have : ee - en = (ee - en') + (en' - en) := by ring
              rw [this]; exact abs_add_le _ _
            have hrho_eq : rho = rho0 / 2 := rfl
            linarith
          have hlt := huc ee en hdist
          linarith [show (0 : ℝ) ≤ (2 * bnd / rho) * |ee - en'| by positivity]
        · push_neg at hnear
          have h1 : |gg ee - gg en| ≤ 2 * bnd := by
            linarith [abs_sub (gg ee) (gg en), hgg_bnd ee, hgg_bnd en]
          have h2 : 2 * bnd ≤ (2 * bnd / rho) * |ee - en'| := by
            rw [show (2 * bnd / rho) * |ee - en'| = 2 * bnd * (|ee - en'| / rho) by ring]
            have hge1 : 1 ≤ |ee - en'| / rho := (one_le_div hrho).mpr hnear
            exact le_mul_of_one_le_right (by positivity) hge1
          linarith
      calc
        |gg ee - gg en| * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹
            ≤ (eps' + (2 * bnd / rho) * |ee - en'|) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hdiff_le hlor_nn
        _ = eps' * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ +
              (2 * bnd / rho) * (|ee - en'| * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) := by ring
    have hdiff_int : Integrable (fun ee : ℝ =>
        (gg ee - gg en) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) := by
      have hfn : (fun ee : ℝ => (gg ee - gg en) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) =
          fun ee => gg ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ -
            gg en * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ := by
        ext ee; ring
      rw [hfn]
      exact hgg_int.sub (hint1.const_mul (gg en))
    have hint_le : |∫ ee : ℝ, (gg ee - gg en) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹| ≤
        eps' * (Real.pi / (2 * gam ^ 3)) + (2 * bnd / rho) * (gam ^ 2)⁻¹ := by
      calc
        |∫ ee : ℝ, (gg ee - gg en) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹|
            ≤ ∫ ee : ℝ, |(gg ee - gg en) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume)
                (fun ee : ℝ => (gg ee - gg en) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹)
        _ ≤ ∫ ee : ℝ, (eps' * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ +
              (2 * bnd / rho) * (|ee - en'| * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹)) :=
              integral_mono hdiff_int.abs ((hint1.const_mul eps').add (hint2.const_mul (2 * bnd / rho))) hpt
        _ = eps' * (Real.pi / (2 * gam ^ 3)) + (2 * bnd / rho) * (gam ^ 2)⁻¹ := by
              rw [integral_add (hint1.const_mul eps') (hint2.const_mul (2 * bnd / rho)),
                integral_const_mul, integral_const_mul, hval1, hval2]
    have hgam_core : gam ≤ (eps5 / 3) / (2 * bnd / rho + 1) := le_trans hgam_le (min_le_right _ _)
    have hden_pos : (0 : ℝ) < 2 * bnd / rho + 1 := by positivity
    calc
      gam ^ 3 * |∫ ee : ℝ, (gg ee - gg en) * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹|
          ≤ gam ^ 3 * (eps' * (Real.pi / (2 * gam ^ 3)) + (2 * bnd / rho) * (gam ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = Real.pi / 2 * eps' + (2 * bnd / rho) * gam := by
            have h1 : gam ^ 3 * (eps' * (Real.pi / (2 * gam ^ 3))) = Real.pi / 2 * eps' := by
              field_simp [hgam.ne'] <;> ring
            have h2 : gam ^ 3 * ((2 * bnd / rho) * (gam ^ 2)⁻¹) = (2 * bnd / rho) * gam := by
              field_simp [hgam.ne', hrho.ne'] <;> ring
            rw [mul_add, h1, h2]
      _ ≤ eps5 / 3 + (2 * bnd / rho + 1) * ((eps5 / 3) / (2 * bnd / rho + 1)) := by
            have h1 : Real.pi / 2 * eps' = eps5 / 3 := by
              dsimp only [eps']
              field_simp [Real.pi_ne_zero] <;> ring
            have h2 : (2 * bnd / rho) * gam ≤
                (2 * bnd / rho + 1) * ((eps5 / 3) / (2 * bnd / rho + 1)) :=
              mul_le_mul (by linarith) hgam_core hgam.le hden_pos.le
            linarith
      _ = 2 * eps5 / 3 := by
            rw [mul_div_cancel₀ _ hden_pos.ne']; ring
  rw [hsplit_int, hcore_eq, mul_add, add_sub_assoc]
  calc
    |gam ^ 3 * (∫ qq, (1 - chi (dispersion qq)) *
          (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ * (2 * Real.sin (qq ll)) ^ 2 ∂momentum d) +
        (gam ^ 3 * (∫ ee : ℝ, gg ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) -
          Real.pi / 2 * σ en)|
        ≤ |gam ^ 3 * (∫ qq, (1 - chi (dispersion qq)) *
            (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ * (2 * Real.sin (qq ll)) ^ 2 ∂momentum d)| +
          |gam ^ 3 * (∫ ee : ℝ, gg ee * (((ee - en') ^ 2 + gam ^ 2) ^ 2)⁻¹) -
            Real.pi / 2 * σ en| := abs_add_le _ _
    _ ≤ eps5 / 3 + 2 * eps5 / 3 := add_le_add htail_bound hcore_bound
    _ = eps5 := by ring

/-! ## Step 6: the asymptotics (3.7) -/

private lemma symbol_piece3 {len : ℕ} [NeZero len]
    (en en' t0 gam cmin eps : ℝ) (velDens : ℝ → ℝ) (kk : Fin d → ZMod len)
    (ht0 : 0 < t0) (hcmin : 0 < cmin) (heps : 0 < eps) (hgam_pos : 0 < gam)
    (ht0_div_gam3 : t0 / gam ^ 3 ≤ 1 / (cmin ^ 3 * t0 ^ 2))
    (hlor : ∀ ll : Fin d,
      |gam ^ 3 * ∫ qq, (2 * Real.sin (qq ll)) ^ 2 *
          (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ∂momentum d -
        Real.pi / 2 * velDens en| ≤ eps * cmin ^ 3 / 2) :
    |(t0 / 2) * ∫ qq, velDot (momVec kk) qq ^ 2 * propSq en' gam qq ^ 2 ∂momentum d -
        Real.pi * velDens en * t0 * gridLength kk ^ 2 / (4 * gam ^ 3)| ≤
      (eps / 4) * gridLength kk ^ 2 / t0 ^ 2 := by
  let del : ℝ := gridLength kk
  let eps5 : ℝ := eps * cmin ^ 3 / 2
  have heps5 : 0 < eps5 := by dsimp only [eps5]; positivity
  have htint_eq : (t0 / 2) * ∫ qq, velDot (momVec kk) qq ^ 2 * propSq en' gam qq ^ 2 ∂momentum d =
      (t0 / (2 * gam ^ 3)) * ∑ ll : Fin d, momVec kk ll ^ 2 *
        (gam ^ 3 * ∫ qq, (2 * Real.sin (qq ll)) ^ 2 *
          (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ∂momentum d) := by
    rw [integral_velDot_sq_propSq_sq (momVec kk) en' gam hgam_pos]
    have hprop : ∀ ll : Fin d,
        ∫ qq, (2 * Real.sin (qq ll)) ^ 2 * propSq en' gam qq ^ 2 ∂momentum d =
        ∫ qq, (2 * Real.sin (qq ll)) ^ 2 *
          (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ∂momentum d := fun _ => by
      simp only [propSq, inv_pow]
    simp_rw [hprop]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ll _ => ?_
    field_simp [hgam_pos.ne'] <;> ring
  have htarg_eq : Real.pi * velDens en * t0 * del ^ 2 / (4 * gam ^ 3) =
      (t0 / (2 * gam ^ 3)) * ∑ ll : Fin d, momVec kk ll ^ 2 * (Real.pi / 2 * velDens en) := by
    dsimp only [del]
    rw [← Finset.sum_mul, ← gridLength_sq kk]
    field_simp [hgam_pos.ne'] <;> ring
  change |(t0 / 2) * ∫ qq, velDot (momVec kk) qq ^ 2 * propSq en' gam qq ^ 2 ∂momentum d -
      Real.pi * velDens en * t0 * del ^ 2 / (4 * gam ^ 3)| ≤ (eps / 4) * del ^ 2 / t0 ^ 2
  rw [htint_eq, htarg_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by positivity : 0 < t0 / (2 * gam ^ 3))]
  have hsum_le :
      |∑ ll : Fin d, (momVec kk ll ^ 2 *
          (gam ^ 3 * ∫ qq, (2 * Real.sin (qq ll)) ^ 2 *
            (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ∂momentum d) -
          momVec kk ll ^ 2 * (Real.pi / 2 * velDens en))| ≤ eps5 * del ^ 2 := by
    calc
      |∑ ll : Fin d, (momVec kk ll ^ 2 *
            (gam ^ 3 * ∫ qq, (2 * Real.sin (qq ll)) ^ 2 *
              (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ∂momentum d) -
            momVec kk ll ^ 2 * (Real.pi / 2 * velDens en))|
          ≤ ∑ ll : Fin d, |momVec kk ll ^ 2 *
              (gam ^ 3 * ∫ qq, (2 * Real.sin (qq ll)) ^ 2 *
                (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ∂momentum d) -
              momVec kk ll ^ 2 * (Real.pi / 2 * velDens en)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ll : Fin d, |momVec kk ll ^ 2 *
            ((gam ^ 3 * ∫ qq, (2 * Real.sin (qq ll)) ^ 2 *
              (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ∂momentum d) -
              Real.pi / 2 * velDens en)| :=
            Finset.sum_congr rfl fun _ _ => by rw [← mul_sub]
      _ ≤ ∑ ll : Fin d, momVec kk ll ^ 2 * eps5 := by
            refine Finset.sum_le_sum fun ll _ => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg (momVec kk ll))]
            exact mul_le_mul_of_nonneg_left (hlor ll) (sq_nonneg _)
      _ = eps5 * del ^ 2 := by
            rw [← Finset.sum_mul, ← gridLength_sq kk, mul_comm]
  calc
    (t0 / (2 * gam ^ 3)) * |∑ ll : Fin d, (momVec kk ll ^ 2 *
          (gam ^ 3 * ∫ qq, (2 * Real.sin (qq ll)) ^ 2 *
            (((dispersion qq - en') ^ 2 + gam ^ 2) ^ 2)⁻¹ ∂momentum d) -
          momVec kk ll ^ 2 * (Real.pi / 2 * velDens en))|
        ≤ (t0 / (2 * gam ^ 3)) * (eps5 * del ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (t0 / gam ^ 3) * (eps5 * del ^ 2 / 2) := by
          field_simp [hgam_pos.ne'] <;> ring
    _ ≤ (1 / (cmin ^ 3 * t0 ^ 2)) * (eps5 * del ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right ht0_div_gam3 (by positivity)
    _ = (eps / 4) * del ^ 2 / t0 ^ 2 := by
          dsimp only [eps5]
          field_simp [hcmin.ne', ht0.ne'] <;> ring

private lemma symbol_piece2 {len : ℕ} [NeZero len]
    (en' t0 gam cmin eps kap : ℝ) (kk : Fin d → ZMod len)
    (ht0 : 0 < t0) (hcmin : 0 < cmin) (heps : 0 < eps) (hgam_pos : 0 < gam) (hkap_pos : 0 < kap)
    (ht0_kap : t0 < kap) (hkap_le1 : kap ≤ 1)
    (hgam_lb : cmin * t0 ≤ gam) (hlen_lb : t0⁻¹ ^ 10 ≤ (len : ℝ))
    (hkap_k3 : kap ≤ (eps / 4) / (Real.pi * (8 * (d : ℝ) / cmin ^ 4 + 16 * (d : ℝ) ^ 2 / cmin ^ 5) + 1)) :
    |(t0 / 2) * ((1 / (len : ℝ) ^ d) * ∑ qq : Fin d → ZMod len,
          velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2) -
        (t0 / 2) * ∫ qq, velDot (momVec kk) qq ^ 2 * propSq en' gam qq ^ 2 ∂momentum d| ≤
      (eps / 4) * gridLength kk ^ 2 / t0 ^ 2 := by
  let del : ℝ := gridLength kk
  let k3 : ℝ := (eps / 4) / (Real.pi * (8 * (d : ℝ) / cmin ^ 4 + 16 * (d : ℝ) ^ 2 / cmin ^ 5) + 1)
  let lip : ℝ := (8 * (d : ℝ) / gam ^ 4 + 16 * (d : ℝ) ^ 2 / gam ^ 5) * del ^ 2
  have hlip_nn : 0 ≤ lip := by positivity
  have hcont : Continuous fun qq : Fin d → ℝ =>
      velDot (momVec kk) qq ^ 2 * propSq en' gam qq ^ 2 := by
    have hvel_dot_cont : Continuous fun qq : Fin d → ℝ => velDot (momVec kk) qq :=
      continuous_finset_sum Finset.univ fun jj _ =>
        (continuous_const.mul (Real.continuous_sin.comp (continuous_apply jj))).mul continuous_const
    exact (hvel_dot_cont.pow 2).mul ((continuous_propSq en' gam hgam_pos).pow 2)
  have hriem := riemann_sum_momentum (len := len)
    (fun qq : Fin d → ℝ => velDot (momVec kk) qq ^ 2 * propSq en' gam qq ^ 2)
    lip hlip_nn hcont
    (velDot_sq_propSq_sq_periodic (momVec kk) en' gam)
    (fun qq qq' eta heta hdist => by
      simpa only [lip, del, gridLength_sq kk] using
        velDot_sq_propSq_sq_lip (momVec kk) en' gam hgam_pos qq qq' eta heta hdist)
  have hlen_inv : (len : ℝ)⁻¹ ≤ t0 ^ 10 := by
    have h1 := inv_anti₀ (by positivity : (0 : ℝ) < t0⁻¹ ^ 10) hlen_lb
    rw [← inv_pow, inv_inv] at h1
    exact h1
  have hgam4 : 1 / gam ^ 4 ≤ 1 / (cmin ^ 4 * t0 ^ 4) := by
    have h4 : cmin ^ 4 * t0 ^ 4 ≤ gam ^ 4 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hgam_lb 4
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) h4
  have hgam5 : 1 / gam ^ 5 ≤ 1 / (cmin ^ 5 * t0 ^ 5) := by
    have h5 : cmin ^ 5 * t0 ^ 5 ≤ gam ^ 5 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hgam_lb 5
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) h5
  have ht0_le1 : t0 ≤ 1 := le_trans ht0_kap.le hkap_le1
  have ht0_9 : t0 ^ 9 ≤ kap := le_trans (pow_le_of_le_one ht0.le ht0_le1 (by norm_num)) ht0_kap.le
  have ht0_8 : t0 ^ 8 ≤ kap := le_trans (pow_le_of_le_one ht0.le ht0_le1 (by norm_num)) ht0_kap.le
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < t0 / 2)]
  have hden_pos : (0 : ℝ) < Real.pi * (8 * (d : ℝ) / cmin ^ 4 + 16 * (d : ℝ) ^ 2 / cmin ^ 5) + 1 := by
    positivity
  change t0 / 2 * |(1 / (len : ℝ) ^ d) * ∑ qq : Fin d → ZMod len,
        velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2 -
      ∫ qq, velDot (momVec kk) qq ^ 2 * propSq en' gam qq ^ 2 ∂momentum d| ≤
    (eps / 4) * del ^ 2 / t0 ^ 2
  calc
    t0 / 2 * |(1 / (len : ℝ) ^ d) * ∑ qq : Fin d → ZMod len,
          velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2 -
        ∫ qq, velDot (momVec kk) qq ^ 2 * propSq en' gam qq ^ 2 ∂momentum d|
        ≤ t0 / 2 * (lip * (2 * Real.pi / len)) :=
          mul_le_mul_of_nonneg_left hriem (by positivity)
    _ = Real.pi * (t0 * (len : ℝ)⁻¹) *
          (8 * (d : ℝ) * (1 / gam ^ 4) + 16 * (d : ℝ) ^ 2 * (1 / gam ^ 5)) * del ^ 2 := by
          dsimp only [lip]; ring
    _ ≤ Real.pi * (t0 * t0 ^ 10) *
          (8 * (d : ℝ) * (1 / (cmin ^ 4 * t0 ^ 4)) + 16 * (d : ℝ) ^ 2 * (1 / (cmin ^ 5 * t0 ^ 5))) *
          del ^ 2 := by
          have hfac1 : Real.pi * (t0 * (len : ℝ)⁻¹) ≤ Real.pi * (t0 * t0 ^ 10) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen_inv ht0.le) Real.pi_pos.le
          have hfac2 :
              8 * (d : ℝ) * (1 / gam ^ 4) + 16 * (d : ℝ) ^ 2 * (1 / gam ^ 5) ≤
              8 * (d : ℝ) * (1 / (cmin ^ 4 * t0 ^ 4)) + 16 * (d : ℝ) ^ 2 * (1 / (cmin ^ 5 * t0 ^ 5)) :=
            add_le_add (mul_le_mul_of_nonneg_left hgam4 (by positivity))
              (mul_le_mul_of_nonneg_left hgam5 (by positivity))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hfac1 hfac2 (by positivity) (by positivity)) (sq_nonneg del)
    _ = Real.pi * (8 * (d : ℝ) * t0 ^ 9 / cmin ^ 4 + 16 * (d : ℝ) ^ 2 * t0 ^ 8 / cmin ^ 5) *
          (del ^ 2 / t0 ^ 2) := by
          field_simp [hcmin.ne', ht0.ne'] <;> ring
    _ ≤ Real.pi * (8 * (d : ℝ) * kap / cmin ^ 4 + 16 * (d : ℝ) ^ 2 * kap / cmin ^ 5) *
          (del ^ 2 / t0 ^ 2) := by
          have hfac :
              8 * (d : ℝ) * t0 ^ 9 / cmin ^ 4 + 16 * (d : ℝ) ^ 2 * t0 ^ 8 / cmin ^ 5 ≤
              8 * (d : ℝ) * kap / cmin ^ 4 + 16 * (d : ℝ) ^ 2 * kap / cmin ^ 5 :=
            add_le_add
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht0_9 (by positivity)) (by positivity))
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht0_8 (by positivity)) (by positivity))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac Real.pi_pos.le) (by positivity)
    _ = Real.pi * (8 * (d : ℝ) / cmin ^ 4 + 16 * (d : ℝ) ^ 2 / cmin ^ 5) * kap *
          (del ^ 2 / t0 ^ 2) := by ring
    _ ≤ (Real.pi * (8 * (d : ℝ) / cmin ^ 4 + 16 * (d : ℝ) ^ 2 / cmin ^ 5) + 1) * k3 *
          (del ^ 2 / t0 ^ 2) := by
          have h1 : Real.pi * (8 * (d : ℝ) / cmin ^ 4 + 16 * (d : ℝ) ^ 2 / cmin ^ 5) ≤
              Real.pi * (8 * (d : ℝ) / cmin ^ 4 + 16 * (d : ℝ) ^ 2 / cmin ^ 5) + 1 := by linarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 hkap_k3 hkap_pos.le (by positivity)) (by positivity)
    _ = (eps / 4) * del ^ 2 / t0 ^ 2 := by
          dsimp only [k3]
          rw [mul_div_cancel₀ _ hden_pos.ne']
          ring

private lemma symbol_piece1 {len : ℕ} [NeZero len]
    (en t0 cmin eps kap bmain : ℝ) (rr : ℂ) (kk : Fin d → ZMod len)
    (ht0 : 0 < t0) (hcmin : 0 < cmin) (heps : 0 < eps) (hrim_pos : 0 < rr.im)
    (hkap_pos : 0 < kap) (hbmain_pos : 0 < bmain) (hdel_pos : 0 < gridLength kk)
    (hdel_le : gridLength kk ≤ kap * t0) (hgam_lb : cmin * t0 ≤ t0 * rr.im)
    (hkap_lec : kap ≤ cmin) (hkap_small : kap ≤ cmin / (4 * √(d : ℝ) + 1))
    (hkap_k4 : kap ≤ (eps / 4) / ((16 * √(d : ℝ) + 1) * bmain / cmin + 1))
    (hkap_k5 : kap ≤ (eps / 4) * cmin ^ 3 / 12)
    (ht0_div_gam2 : t0 / (t0 * rr.im) ^ 2 ≤ 1 / (cmin ^ 2 * t0 ^ 2))
    (htgrid_ub : (t0 / 2) * ((1 / (len : ℝ) ^ d) * ∑ qq : Fin d → ZMod len,
        velDot (momVec kk) (gridPoint qq) ^ 2 *
          propSq (en + t0 * rr.re) (t0 * rr.im) (gridPoint qq) ^ 2) ≤
      bmain * (gridLength kk ^ 2 / t0 ^ 2)) :
    |t0 / (len : ℝ) ^ d * ∑ qq : Fin d → ZMod len,
          (‖gridPropagator en t0 rr qq‖ ^ 2 -
            (gridPropagator en t0 rr qq * (starRingEnd ℂ) (gridPropagator en t0 rr (qq - kk))).re) -
        (t0 / 2) * ((1 / (len : ℝ) ^ d) * ∑ qq : Fin d → ZMod len,
          velDot (momVec kk) (gridPoint qq) ^ 2 *
            propSq (en + t0 * rr.re) (t0 * rr.im) (gridPoint qq) ^ 2)| ≤
      (eps / 2) * gridLength kk ^ 2 / t0 ^ 2 := by
  let gam : ℝ := t0 * rr.im
  let en' : ℝ := en + t0 * rr.re
  let del : ℝ := gridLength kk
  let k4 : ℝ := (eps / 4) / ((16 * √(d : ℝ) + 1) * bmain / cmin + 1)
  let k5 : ℝ := (eps / 4) * cmin ^ 3 / 12
  let lhs : ℝ := t0 / (len : ℝ) ^ d * ∑ qq : Fin d → ZMod len,
    (‖gridPropagator en t0 rr qq‖ ^ 2 -
      (gridPropagator en t0 rr qq * (starRingEnd ℂ) (gridPropagator en t0 rr (qq - kk))).re)
  let tgrid : ℝ := (t0 / 2) * ((1 / (len : ℝ) ^ d) *
    ∑ qq : Fin d → ZMod len, velDot (momVec kk) (gridPoint qq) ^ 2 *
      propSq en' gam (gridPoint qq) ^ 2)
  have hgam_pos : 0 < gam := mul_pos ht0 hrim_pos
  have htgrid_nonneg : 0 ≤ tgrid := by
    dsimp only [tgrid]
    exact mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
  have hdel_div_gam : del / gam ≤ kap / cmin := by
    rw [div_le_div_iff₀ hgam_pos hcmin]
    calc
      del * cmin ≤ (kap * t0) * cmin := mul_le_mul_of_nonneg_right hdel_le hcmin.le
      _ = kap * (cmin * t0) := by ring
      _ ≤ kap * gam := mul_le_mul_of_nonneg_left hgam_lb hkap_pos.le
  have hlhs_eq : lhs = (t0 / 2) * ((1 / (len : ℝ) ^ d) *
      ∑ qq : Fin d → ZMod len,
        ‖gridPropagator en t0 rr qq - gridPropagator en t0 rr (qq - kk)‖ ^ 2) := by
    dsimp only [lhs]
    rw [sum_re_sub_eq_half_sum_norm_sq (gridPropagator en t0 rr) kk]
    ring
  have hsmall : 2 * √(d : ℝ) * del ≤ gam / 2 := by
    have h1 : kap * (4 * √(d : ℝ) + 1) ≤ cmin := (le_div_iff₀ (by positivity)).mp hkap_small
    have h2 : 4 * √(d : ℝ) * del ≤ gam := by
      calc
        4 * √(d : ℝ) * del ≤ 4 * √(d : ℝ) * (kap * t0) :=
          mul_le_mul_of_nonneg_left hdel_le (by positivity)
        _ ≤ (4 * √(d : ℝ) + 1) * (kap * t0) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (kap * (4 * √(d : ℝ) + 1)) * t0 := by ring
        _ ≤ cmin * t0 := mul_le_mul_of_nonneg_right h1 ht0.le
        _ ≤ gam := hgam_lb
    linarith
  have hdiff_grid :
      |lhs - tgrid| ≤
        (16 * √(d : ℝ) + 1) * (del / gam) * tgrid +
          (t0 / 2) * (20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3) := by
    rw [hlhs_eq]
    dsimp only [tgrid]
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < t0 / 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (len : ℝ) ^ d)]
    have hsum_pt :
        |∑ qq : Fin d → ZMod len,
            (‖gridPropagator en t0 rr qq - gridPropagator en t0 rr (qq - kk)‖ ^ 2 -
              velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2)| ≤
          (16 * √(d : ℝ) + 1) * (del / gam) *
            (∑ qq : Fin d → ZMod len,
              velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2) +
          (len : ℝ) ^ d * (20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3) := by
      calc
        |∑ qq : Fin d → ZMod len,
              (‖gridPropagator en t0 rr qq - gridPropagator en t0 rr (qq - kk)‖ ^ 2 -
                velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2)|
            ≤ ∑ qq : Fin d → ZMod len,
              |‖gridPropagator en t0 rr qq - gridPropagator en t0 rr (qq - kk)‖ ^ 2 -
                velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ qq : Fin d → ZMod len,
              ((16 * √(d : ℝ) + 1) * (del / gam) *
                (velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2) +
                (20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3)) :=
              Finset.sum_le_sum fun qq _ =>
                gridPropagator_diff_sq_bound en t0 rr ht0 hrim_pos kk hdel_pos hsmall qq
        _ = (16 * √(d : ℝ) + 1) * (del / gam) *
              (∑ qq : Fin d → ZMod len,
                velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2) +
            (len : ℝ) ^ d * (20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    have hlen_pow : ((len : ℝ) ^ d) ≠ 0 :=
      pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne len))
    calc
      t0 / 2 * (1 / (len : ℝ) ^ d * |∑ qq : Fin d → ZMod len,
            (‖gridPropagator en t0 rr qq - gridPropagator en t0 rr (qq - kk)‖ ^ 2 -
              velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2)|)
          ≤ t0 / 2 * (1 / (len : ℝ) ^ d *
              ((16 * √(d : ℝ) + 1) * (del / gam) *
                (∑ qq : Fin d → ZMod len,
                  velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2) +
                (len : ℝ) ^ d * (20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_pt (by positivity))
              (by positivity)
      _ = (16 * √(d : ℝ) + 1) * (del / gam) *
            (t0 / 2 * (1 / (len : ℝ) ^ d * ∑ qq : Fin d → ZMod len,
              velDot (momVec kk) (gridPoint qq) ^ 2 * propSq en' gam (gridPoint qq) ^ 2)) +
          t0 / 2 * (20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3) := by
            rw [mul_add, mul_add]
            congr 1
            · ring
            · rw [one_div, inv_mul_cancel_left₀ hlen_pow]
  have hterm1a : (16 * √(d : ℝ) + 1) * (del / gam) * tgrid ≤ (eps / 4) * del ^ 2 / t0 ^ 2 := by
    have hden_pos : (0 : ℝ) < (16 * √(d : ℝ) + 1) * bmain / cmin + 1 := by positivity
    calc
      (16 * √(d : ℝ) + 1) * (del / gam) * tgrid
          ≤ (16 * √(d : ℝ) + 1) * (kap / cmin) * (bmain * (del ^ 2 / t0 ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdel_div_gam (by positivity))
              htgrid_ub htgrid_nonneg (by positivity)
      _ = ((16 * √(d : ℝ) + 1) * bmain / cmin) * kap * (del ^ 2 / t0 ^ 2) := by ring
      _ ≤ ((16 * √(d : ℝ) + 1) * bmain / cmin + 1) * k4 * (del ^ 2 / t0 ^ 2) := by
            have h1 : (16 * √(d : ℝ) + 1) * bmain / cmin ≤
                (16 * √(d : ℝ) + 1) * bmain / cmin + 1 := by linarith
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul h1 hkap_k4 hkap_pos.le (by positivity)) (by positivity)
      _ = (eps / 4) * del ^ 2 / t0 ^ 2 := by
            dsimp only [k4]
            rw [mul_div_cancel₀ _ hden_pos.ne']
            ring
  have hterm1b : (t0 / 2) * (20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3) ≤
      (eps / 4) * del ^ 2 / t0 ^ 2 := by
    have hdg_le1 : del / gam ≤ 1 := le_trans hdel_div_gam ((div_le_one hcmin).mpr hkap_lec)
    have hdg_nn : 0 ≤ del / gam := div_nonneg hdel_pos.le hgam_pos.le
    have hdg_sq : (del / gam) ^ 2 ≤ kap / cmin := by
      have h1 : (del / gam) ^ 2 ≤ del / gam := by
        rw [sq]
        exact mul_le_of_le_one_left hdg_nn hdg_le1
      exact le_trans h1 hdel_div_gam
    calc
      (t0 / 2) * (20 * del ^ 4 / gam ^ 4 + 4 * del ^ 3 / gam ^ 3)
          = (10 * (del / gam) ^ 2 + 2 * (del / gam)) * (t0 / gam ^ 2) * del ^ 2 := by
            field_simp [hgam_pos.ne'] <;> ring
      _ ≤ (10 * (kap / cmin) + 2 * (kap / cmin)) * (1 / (cmin ^ 2 * t0 ^ 2)) * del ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul
                (add_le_add (mul_le_mul_of_nonneg_left hdg_sq (by norm_num))
                  (mul_le_mul_of_nonneg_left hdel_div_gam (by norm_num)))
                ht0_div_gam2 (by positivity) (by positivity))
              (sq_nonneg del)
      _ = (12 * kap / cmin ^ 3) * (del ^ 2 / t0 ^ 2) := by
            field_simp [hcmin.ne', ht0.ne'] <;> ring
      _ ≤ (12 * k5 / cmin ^ 3) * (del ^ 2 / t0 ^ 2) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkap_k5 (by norm_num))
                (by positivity))
              (by positivity)
      _ = (eps / 4) * del ^ 2 / t0 ^ 2 := by
            dsimp only [k5]
            field_simp [hcmin.ne', ht0.ne'] <;> ring
  change |lhs - tgrid| ≤ (eps / 2) * del ^ 2 / t0 ^ 2
  have hsum1 : (eps / 4) * del ^ 2 / t0 ^ 2 + (eps / 4) * del ^ 2 / t0 ^ 2 =
      (eps / 2) * del ^ 2 / t0 ^ 2 := by ring
  linarith

/-- The quadratic asymptotics (3.7), with `γ = t₀ Im r`, for the sum `(t₀/N) ∑_q (|R(q)|² - Re R(q) conj R(q-k))`. This
sum is `1 - F̂₀(k)` if `r` is the average of the propagator over the momentum grid. The bound holds for `Im r ≥ c > 0` and
`|r| ≤ C`, for small `t₀` and `|k|/t₀` and for tori of side at least `t₀⁻¹⁰`. The density `σ`
of the squared velocity is a hypothesis, and the energies lie in a compact set. -/
theorem symbol_quadratic (U : Set ℝ) (hU : IsOpen U) (K : Set ℝ) (hK : IsCompact K) (hKU : K ⊆ U)
    (σ : ℝ → ℝ) (hσ : IsVelocityDensity d U σ) (c C : ℝ) (hc : 0 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ > 0, ∀ (L : ℕ) [NeZero L] (E t₀ : ℝ) (r : ℂ), E ∈ K → 0 < t₀ → t₀ < κ → c ≤ r.im → ‖r‖ ≤ C →
      t₀⁻¹ ^ 10 ≤ L → ∀ k : Fin d → ZMod L, gridLength k ≤ κ * t₀ →
      |t₀ / (L : ℝ) ^ d * ∑ q : Fin d → ZMod L, (‖gridPropagator E t₀ r q‖ ^ 2 -
          (gridPropagator E t₀ r q * (starRingEnd ℂ) (gridPropagator E t₀ r (q - k))).re) -
        Real.pi * σ E * t₀ * gridLength k ^ 2 / (4 * (t₀ * r.im) ^ 3)| ≤
        ε * gridLength k ^ 2 / t₀ ^ 2 := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1, one_pos, ?_⟩
    intro _ _ _ _ _ hmem
    exact hmem.elim
  let cmax : ℝ := max C c
  have hcmax_pos : 0 < cmax := lt_of_lt_of_le hc (le_max_right C c)
  let eps5 : ℝ := ε * c ^ 3 / 2
  have heps5 : 0 < eps5 := by dsimp only [eps5]; positivity
  obtain ⟨bnd, hbnd_nonneg, hσ_bnd, del5, gam5, hdel5, hgam5, hlor_lim⟩ :=
    uniform_lorentzian_velocity U hU K hK hKne hKU σ hσ eps5 heps5
  let bmain : ℝ := Real.pi * bnd / (4 * c ^ 3) + ε / 2
  have hbmain_pos : 0 < bmain := by dsimp only [bmain]; positivity
  let k1 : ℝ := min 1 c
  let k2 : ℝ := min (c / (4 * √(d : ℝ) + 1)) (min (del5 / cmax) (gam5 / cmax))
  let k3 : ℝ := (ε / 4) / (Real.pi * (8 * (d : ℝ) / c ^ 4 + 16 * (d : ℝ) ^ 2 / c ^ 5) + 1)
  let k4 : ℝ := (ε / 4) / ((16 * √(d : ℝ) + 1) * bmain / c + 1)
  let k5 : ℝ := (ε / 4) * c ^ 3 / 12
  let kap : ℝ := min k1 (min k2 (min k3 (min k4 k5)))
  have hkap_pos : 0 < kap := by
    dsimp only [kap, k1, k2, k3, k4, k5]
    refine lt_min (lt_min one_pos hc) (lt_min (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  refine ⟨kap, hkap_pos, ?_⟩
  intro len hlen en t0 rr hEK ht0 ht0_kap hrim hrnorm hlen_lb kk hkk_le
  by_cases hdel0 : gridLength kk = 0
  · have hkz : kk = 0 := eq_zero_of_gridLength_eq_zero kk hdel0
    subst hkz
    simp only [sub_zero, hdel0, zero_pow two_ne_zero, mul_zero, zero_div, sub_zero]
    have hzero_sum : ∑ qq : Fin d → ZMod len, (‖gridPropagator en t0 rr qq‖ ^ 2 -
        (gridPropagator en t0 rr qq * (starRingEnd ℂ) (gridPropagator en t0 rr qq)).re) = 0 := by
      refine Finset.sum_eq_zero fun qq _ => ?_
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [hzero_sum, mul_zero, abs_zero]
  have hdel_pos : 0 < gridLength kk := lt_of_le_of_ne (gridLength_nonneg kk) (Ne.symm hdel0)
  have hkap_le1 : kap ≤ 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hkap_lec : kap ≤ c := le_trans (min_le_left _ _) (min_le_right _ _)
  have hkap_small : kap ≤ c / (4 * √(d : ℝ) + 1) :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hkap_del5 : kap ≤ del5 / cmax :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hkap_gam5 : kap ≤ gam5 / cmax :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hkap_k3 : kap ≤ k3 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hkap_k4 : kap ≤ k4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hkap_k5 : kap ≤ k5 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  let gam : ℝ := t0 * rr.im
  let en' : ℝ := en + t0 * rr.re
  let del : ℝ := gridLength kk
  have hdel_le : del ≤ kap * t0 := hkk_le
  have hrim_pos : 0 < rr.im := lt_of_lt_of_le hc hrim
  have hgam_pos : 0 < gam := mul_pos ht0 hrim_pos
  have hgam_lb : c * t0 ≤ gam := by dsimp only [gam]; nlinarith
  have hrnorm' : ‖rr‖ ≤ cmax := le_trans hrnorm (le_max_left C c)
  have hrim_ub : rr.im ≤ cmax :=
    le_trans (le_abs_self _) (le_trans (abs_im_le_norm_local rr) hrnorm')
  have hrre_ub : |rr.re| ≤ cmax := le_trans (abs_re_le_norm_local rr) hrnorm'
  have hgam_ub : gam ≤ gam5 := by
    have h1 : gam ≤ cmax * t0 := by dsimp only [gam]; nlinarith
    have h2 : cmax * t0 ≤ cmax * kap := by nlinarith
    have h3 : cmax * kap ≤ gam5 := by
      have hle := (le_div_iff₀ hcmax_pos).mp hkap_gam5
      linarith
    linarith
  have hen'_close : |en' - en| ≤ del5 := by
    have hrew : en' - en = t0 * rr.re := by simp only [en']; ring
    rw [hrew, abs_mul, abs_of_pos ht0]
    have h1 : t0 * |rr.re| ≤ kap * cmax := by nlinarith [abs_nonneg rr.re]
    have h2 : kap * cmax ≤ del5 := (le_div_iff₀ hcmax_pos).mp hkap_del5
    linarith
  have ht0_div_gam3 : t0 / gam ^ 3 ≤ 1 / (c ^ 3 * t0 ^ 2) := by
    have h3 : (c * t0) ^ 3 ≤ gam ^ 3 := pow_le_pow_left₀ (by positivity) hgam_lb 3
    calc
      t0 / gam ^ 3 ≤ t0 / (c * t0) ^ 3 := div_le_div_of_nonneg_left ht0.le (by positivity) h3
      _ = 1 / (c ^ 3 * t0 ^ 2) := by
            field_simp [hc.ne', ht0.ne'] <;> ring
  have ht0_div_gam2 : t0 / gam ^ 2 ≤ 1 / (c ^ 2 * t0 ^ 2) := by
    have h2 : (c * t0) ^ 2 ≤ gam ^ 2 := pow_le_pow_left₀ (by positivity) hgam_lb 2
    have ht0_lt1 : t0 ≤ 1 := le_trans ht0_kap.le hkap_le1
    calc
      t0 / gam ^ 2 ≤ t0 / (c * t0) ^ 2 := div_le_div_of_nonneg_left ht0.le (by positivity) h2
      _ = t0 / (c ^ 2 * t0 ^ 2) := by rw [mul_pow]
      _ ≤ 1 / (c ^ 2 * t0 ^ 2) := div_le_div_of_nonneg_right ht0_lt1 (by positivity)
  let lhs : ℝ := t0 / (len : ℝ) ^ d * ∑ qq : Fin d → ZMod len,
    (‖gridPropagator en t0 rr qq‖ ^ 2 -
      (gridPropagator en t0 rr qq * (starRingEnd ℂ) (gridPropagator en t0 rr (qq - kk))).re)
  let tgrid : ℝ := (t0 / 2) * ((1 / (len : ℝ) ^ d) *
    ∑ qq : Fin d → ZMod len, velDot (momVec kk) (gridPoint qq) ^ 2 *
      propSq en' gam (gridPoint qq) ^ 2)
  let tint : ℝ := (t0 / 2) *
    ∫ qq, velDot (momVec kk) qq ^ 2 * propSq en' gam qq ^ 2 ∂momentum d
  let targ : ℝ := Real.pi * σ en * t0 * del ^ 2 / (4 * gam ^ 3)
  have hpiece3 : |tint - targ| ≤ (ε / 4) * del ^ 2 / t0 ^ 2 :=
    symbol_piece3 en en' t0 gam c ε σ kk ht0 hc hε hgam_pos ht0_div_gam3
      (fun ll => hlor_lim en en' gam hEK hen'_close hgam_pos hgam_ub ll)
  have hpiece2 : |tgrid - tint| ≤ (ε / 4) * del ^ 2 / t0 ^ 2 :=
    symbol_piece2 en' t0 gam c ε kap kk ht0 hc hε hgam_pos hkap_pos ht0_kap hkap_le1
      hgam_lb hlen_lb hkap_k3
  have htgrid_ub : tgrid ≤ bmain * (del ^ 2 / t0 ^ 2) := by
    have htarg_abs : |targ| ≤ Real.pi * bnd / (4 * c ^ 3) * (del ^ 2 / t0 ^ 2) := by
      dsimp only [targ]
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos ht0,
        abs_of_nonneg (sq_nonneg del), abs_of_pos (by positivity : 0 < 4 * gam ^ 3)]
      have hfac1 : Real.pi * |σ en| / 4 ≤ Real.pi * bnd / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hσ_bnd en hEK) Real.pi_pos.le)
          (by norm_num)
      calc
        Real.pi * |σ en| * t0 * del ^ 2 / (4 * gam ^ 3)
            = (Real.pi * |σ en| / 4) * (t0 / gam ^ 3) * del ^ 2 := by
              field_simp [hgam_pos.ne'] <;> ring
        _ ≤ (Real.pi * bnd / 4) * (1 / (c ^ 3 * t0 ^ 2)) * del ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hfac1 ht0_div_gam3 (by positivity) (by positivity)) (sq_nonneg del)
        _ = Real.pi * bnd / (4 * c ^ 3) * (del ^ 2 / t0 ^ 2) := by
              field_simp [hc.ne', ht0.ne'] <;> ring
    have htri1 : tgrid ≤ |targ| + |tint - targ| + |tgrid - tint| := by
      have h1 : tgrid = targ + (tint - targ) + (tgrid - tint) := by ring
      have h2 := le_abs_self targ
      have h3 := le_abs_self (tint - targ)
      have h4 := le_abs_self (tgrid - tint)
      linarith
    have hsum_eps : (ε / 4) * del ^ 2 / t0 ^ 2 + (ε / 4) * del ^ 2 / t0 ^ 2 =
        (ε / 2) * (del ^ 2 / t0 ^ 2) := by ring
    dsimp only [bmain]
    rw [add_mul]
    linarith
  have hpiece1 : |lhs - tgrid| ≤ (ε / 2) * del ^ 2 / t0 ^ 2 :=
    symbol_piece1 en t0 c ε kap bmain rr kk ht0 hc hε hrim_pos hkap_pos hbmain_pos hdel_pos
      hdel_le hgam_lb hkap_lec hkap_small hkap_k4 hkap_k5 ht0_div_gam2 htgrid_ub
  have htri : |lhs - targ| ≤ |lhs - tgrid| + |tgrid - tint| + |tint - targ| := by
    have h1 : lhs - targ = (lhs - tgrid) + ((tgrid - tint) + (tint - targ)) := by ring
    rw [h1]
    linarith [abs_add_le (lhs - tgrid) ((tgrid - tint) + (tint - targ)),
      abs_add_le (tgrid - tint) (tint - targ)]
  have hsum_all : (ε / 2) * del ^ 2 / t0 ^ 2 + (ε / 4) * del ^ 2 / t0 ^ 2 +
      (ε / 4) * del ^ 2 / t0 ^ 2 = ε * del ^ 2 / t0 ^ 2 := by ring
  change |lhs - targ| ≤ ε * del ^ 2 / t0 ^ 2
  linarith

end AndersonDiffusion.Walk
