-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements
public import AndersonDiffusion.Fixed.Recovery

/-!
# The kernel of one free flight on the torus

`freeKernel E t₀ r` is the matrix `F₀` of Section 3.1 with the entries `t₀ |g⁽⁰⁾|²`, where `g⁽⁰⁾` is
the free resolvent on the torus with the first damping `t₀ r`. If `r` solves the equation for
`r_init`, it is the kernel of a random walk, and the plane waves are its eigenvectors with the
eigenvalues `F̂₀(k)` of (3.1).
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open Matrix

variable {d L : ℕ}

/-- The plane wave `x ↦ exp(2π i k·x / L)` on the torus. -/
noncomputable def planeWave (k x : Fin d → ZMod L) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (∑ j, ((k j).val : ℝ) * ((x j).val : ℝ) : ℝ) / L)

/-- The free resolvent on the torus with the damping `t₀ r`. -/
noncomputable def freeGreen [NeZero L] (E t₀ : ℝ) (r : ℂ) : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ :=
  (Fixed.torusMatrix (fun _ => -E) - ((t₀ : ℂ) * r) • (1 : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ))⁻¹

/-- The kernel `F₀` of one free flight, with the entries `t₀ |g⁽⁰⁾|²`. -/
noncomputable def freeKernel [NeZero L] (E t₀ : ℝ) (r : ℂ) : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℝ :=
  fun x y => t₀ * ‖freeGreen E t₀ r x y‖ ^ 2

private noncomputable def waveCoord {L : ℕ} (aa : ZMod L) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (aa.val : ℂ) / (L : ℂ))

private lemma exp_nat_two_pi_I (mm : ℕ) :
    Complex.exp ((mm : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  induction mm with
  | zero => simp
  | succ nn ih =>
    push_cast
    rw [add_mul, one_mul, Complex.exp_add, ih, Complex.exp_two_pi_mul_I, mul_one]

private lemma waveCoord_natCast [NeZero L] (nn : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (nn : ℂ) / (L : ℂ)) = waveCoord (nn : ZMod L) := by
  unfold waveCoord
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hdiv : (nn : ℂ) = (L : ℂ) * ((nn / L : ℕ) : ℂ) + (((nn : ZMod L).val : ℕ) : ℂ) := by
    rw [ZMod.val_natCast]
    exact_mod_cast (Nat.div_add_mod nn L).symm
  have hexp : 2 * Real.pi * Complex.I * (nn : ℂ) / (L : ℂ) =
      ((nn / L : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * (((nn : ZMod L).val : ℕ) : ℂ) / (L : ℂ) := by
    rw [hdiv, mul_add, add_div]
    congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((L : ℂ) * ((nn / L : ℕ) : ℂ)) =
        (L : ℂ) * (((nn / L : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) by ring]
    exact mul_div_cancel_left₀ _ hL
  rw [hexp, Complex.exp_add, exp_nat_two_pi_I, one_mul]

private lemma waveCoord_zero : waveCoord (0 : ZMod L) = 1 := by
  unfold waveCoord
  simp

private lemma waveCoord_add [NeZero L] (aa bb : ZMod L) :
    waveCoord (aa + bb) = waveCoord aa * waveCoord bb := by
  have hsum : ((aa.val + bb.val : ℕ) : ZMod L) = aa + bb := by
    push_cast
    simp
  rw [← hsum, ← waveCoord_natCast]
  unfold waveCoord
  push_cast
  rw [mul_add, add_div, Complex.exp_add]

private lemma waveCoord_conj (aa : ZMod L) :
    (starRingEnd ℂ) (waveCoord aa) =
      Complex.exp (-(2 * Real.pi * Complex.I * (aa.val : ℂ) / (L : ℂ))) := by
  unfold waveCoord
  rw [← Complex.exp_conj]
  congr 1
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one]
  simp [h2]
  ring

private lemma waveCoord_mul_conj (aa : ZMod L) :
    waveCoord aa * (starRingEnd ℂ) (waveCoord aa) = 1 := by
  rw [waveCoord_conj, waveCoord, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma waveCoord_neg [NeZero L] (aa : ZMod L) :
    waveCoord (-aa) = (starRingEnd ℂ) (waveCoord aa) := by
  have hne : waveCoord aa ≠ 0 := Complex.exp_ne_zero _
  apply mul_right_cancel₀ hne
  rw [← waveCoord_add, neg_add_cancel, waveCoord_zero, mul_comm, waveCoord_mul_conj]

private lemma waveCoord_re (aa : ZMod L) :
    (waveCoord aa).re = Real.cos (2 * Real.pi * (aa.val : ℝ) / (L : ℝ)) := by
  unfold waveCoord
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (aa.val : ℂ) / (L : ℂ) =
      ((2 * Real.pi * (aa.val : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma waveCoord_add_neg [NeZero L] (aa : ZMod L) :
    waveCoord aa + waveCoord (-aa) =
      ((2 * Real.cos (2 * Real.pi * (aa.val : ℝ) / (L : ℝ)) : ℝ) : ℂ) := by
  rw [waveCoord_neg]
  apply Complex.ext
  · rw [Complex.add_re, Complex.conj_re, Complex.ofReal_re, waveCoord_re]
    ring
  · rw [Complex.add_im, Complex.conj_im, Complex.ofReal_im, add_neg_cancel]

private lemma cos_lt_one_of_pos_of_lt_two_pi {th : ℝ} (hpos : 0 < th)
    (hlt : th < 2 * Real.pi) : Real.cos th < 1 := by
  by_cases hle : th ≤ Real.pi
  · have hlt_cos : Real.cos th < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hpos.le, hle⟩ hpos
    simpa [Real.cos_zero] using hlt_cos
  · have hgt : Real.pi < th := lt_of_not_ge hle
    have hsub_pos : 0 < 2 * Real.pi - th := by linarith
    have hsub_le : 2 * Real.pi - th ≤ Real.pi := by linarith
    have hlt_cos : Real.cos (2 * Real.pi - th) < Real.cos 0 :=
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hsub_pos.le, hsub_le⟩ hsub_pos
    have hper : Real.cos (2 * Real.pi - th) = Real.cos th := by
      rw [show 2 * Real.pi - th = -th + 2 * Real.pi by ring, Real.cos_periodic (-th),
        Real.cos_neg]
    rw [hper, Real.cos_zero] at hlt_cos
    exact hlt_cos

private lemma cos_zmod_lt_one [NeZero L] {kk : ZMod L} (hkk : kk ≠ 0) :
    Real.cos (2 * Real.pi * (kk.val : ℝ) / (L : ℝ)) < 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hval_ne : kk.val ≠ 0 := by
    intro hzero
    apply hkk
    rw [← ZMod.natCast_zmod_val kk, hzero, Nat.cast_zero]
  have hval_pos : (0 : ℝ) < (kk.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hval_ne)
  have hval_lt : (kk.val : ℝ) < (L : ℝ) := Nat.cast_lt.mpr (ZMod.val_lt kk)
  have htheta_pos : 0 < 2 * Real.pi * (kk.val : ℝ) / (L : ℝ) := by positivity
  have htheta_lt : 2 * Real.pi * (kk.val : ℝ) / (L : ℝ) < 2 * Real.pi := by
    rw [div_lt_iff₀ hLpos]
    nlinarith [Real.pi_pos]
  exact cos_lt_one_of_pos_of_lt_two_pi htheta_pos htheta_lt

private lemma waveCoord_ne_one [NeZero L] {kk : ZMod L} (hkk : kk ≠ 0) :
    waveCoord kk ≠ 1 := by
  intro heq
  have hre : (waveCoord kk).re = 1 := by rw [heq]; simp
  rw [waveCoord_re] at hre
  linarith [cos_zmod_lt_one hkk]

private lemma sum_waveCoord_mul [NeZero L] (kk : ZMod L) :
    ∑ xx : ZMod L, waveCoord (kk * xx) = if kk = 0 then (L : ℂ) else 0 := by
  by_cases hkk : kk = 0
  · subst hkk
    simp [waveCoord_zero, Finset.sum_const, Finset.card_univ, ZMod.card]
  · rw [if_neg hkk]
    have hshift : waveCoord kk * ∑ xx : ZMod L, waveCoord (kk * xx) =
        ∑ xx : ZMod L, waveCoord (kk * xx) := by
      rw [Finset.mul_sum]
      have hstep : ∀ xx : ZMod L, waveCoord kk * waveCoord (kk * xx) =
          waveCoord (kk * (xx + 1)) := by
        intro xx
        rw [← waveCoord_add]
        congr 1
        ring
      simp_rw [hstep]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)
    have hzero : (waveCoord kk - 1) * ∑ xx : ZMod L, waveCoord (kk * xx) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (waveCoord_ne_one hkk))

private lemma planeWave_eq_prod [NeZero L] (kk xx : Fin d → ZMod L) :
    planeWave kk xx = ∏ jj : Fin d, waveCoord (kk jj * xx jj) := by
  unfold planeWave
  have harg :
      2 * (Real.pi : ℂ) * Complex.I *
        ((∑ jj : Fin d, ((kk jj).val : ℝ) * ((xx jj).val : ℝ) : ℝ) : ℂ) / (L : ℂ) =
      ∑ jj : Fin d,
        2 * (Real.pi : ℂ) * Complex.I * (((kk jj).val * (xx jj).val : ℕ) : ℂ) / (L : ℂ) := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
  rw [harg, Complex.exp_sum]
  refine Finset.prod_congr rfl fun jj _ => ?_
  rw [waveCoord_natCast]
  congr 1
  push_cast
  simp

private lemma planeWave_comm [NeZero L] (kk xx : Fin d → ZMod L) :
    planeWave kk xx = planeWave xx kk := by
  simp only [planeWave_eq_prod, mul_comm]

private lemma planeWave_zero_right [NeZero L] (kk : Fin d → ZMod L) :
    planeWave kk 0 = 1 := by
  simp [planeWave_eq_prod, waveCoord_zero]

private lemma planeWave_zero_left [NeZero L] (xx : Fin d → ZMod L) :
    planeWave 0 xx = 1 := by
  simp [planeWave_eq_prod, waveCoord_zero]

private lemma planeWave_add_right [NeZero L] (kk xx yy : Fin d → ZMod L) :
    planeWave kk (xx + yy) = planeWave kk xx * planeWave kk yy := by
  simp only [planeWave_eq_prod, Pi.add_apply, mul_add, waveCoord_add, Finset.prod_mul_distrib]

private lemma planeWave_add_left [NeZero L] (kk ll xx : Fin d → ZMod L) :
    planeWave (kk + ll) xx = planeWave kk xx * planeWave ll xx := by
  simp only [planeWave_eq_prod, Pi.add_apply, add_mul, waveCoord_add, Finset.prod_mul_distrib]

private lemma planeWave_neg_right [NeZero L] (kk xx : Fin d → ZMod L) :
    planeWave kk (-xx) = (starRingEnd ℂ) (planeWave kk xx) := by
  simp only [planeWave_eq_prod, Pi.neg_apply, mul_neg, waveCoord_neg, map_prod]

private lemma planeWave_neg_left [NeZero L] (kk xx : Fin d → ZMod L) :
    planeWave (-kk) xx = (starRingEnd ℂ) (planeWave kk xx) := by
  simp only [planeWave_eq_prod, Pi.neg_apply, neg_mul, waveCoord_neg, map_prod]

private lemma planeWave_sub_right [NeZero L] (kk xx yy : Fin d → ZMod L) :
    planeWave kk (xx - yy) = planeWave kk xx * (starRingEnd ℂ) (planeWave kk yy) := by
  rw [sub_eq_add_neg, planeWave_add_right, planeWave_neg_right]

private lemma planeWave_sub_left [NeZero L] (kk ll xx : Fin d → ZMod L) :
    planeWave (kk - ll) xx = planeWave kk xx * (starRingEnd ℂ) (planeWave ll xx) := by
  rw [sub_eq_add_neg, planeWave_add_left, planeWave_neg_left]

private lemma planeWave_single [NeZero L] (kk : Fin d → ZMod L) (jj : Fin d) :
    planeWave kk (Pi.single jj 1) = waveCoord (kk jj) := by
  rw [planeWave_eq_prod, Finset.prod_eq_single jj]
  · simp
  · intro ii _ hii
    simp [Pi.single_eq_of_ne hii, waveCoord_zero]
  · intro hmem
    exact absurd (Finset.mem_univ jj) hmem

private lemma sum_planeWave [NeZero L] (kk : Fin d → ZMod L) :
    ∑ xx : Fin d → ZMod L, planeWave kk xx = if kk = 0 then (L : ℂ) ^ d else 0 := by
  simp_rw [planeWave_eq_prod]
  rw [← Fintype.prod_sum (fun jj xx => waveCoord (kk jj * xx))]
  simp_rw [sum_waveCoord_mul]
  by_cases hkk : kk = 0
  · subst hkk
    simp
  · rw [if_neg hkk]
    have hex : ∃ jj : Fin d, kk jj ≠ 0 := by
      by_contra hall
      apply hkk
      ext jj
      by_contra hjj
      exact hall ⟨jj, hjj⟩
    rcases hex with ⟨jj, hjj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ jj) (if_neg hjj)

private lemma sum_planeWave_left [NeZero L] (xx : Fin d → ZMod L) :
    ∑ kk : Fin d → ZMod L, planeWave kk xx = if xx = 0 then (L : ℂ) ^ d else 0 := by
  simp_rw [planeWave_comm _ xx]
  exact sum_planeWave xx

private lemma sum_planeWave_sub_left [NeZero L] (xx yy : Fin d → ZMod L) :
    ∑ kk : Fin d → ZMod L, planeWave kk (xx - yy) = if xx = yy then (L : ℂ) ^ d else 0 := by
  rw [sum_planeWave_left]
  by_cases hxy : xx = yy
  · rw [if_pos (sub_eq_zero.mpr hxy), if_pos hxy]
  · rw [if_neg (mt sub_eq_zero.mp hxy), if_neg hxy]

private lemma torusMatrix_mulVec_planeWave [NeZero L] (EE : ℝ) (qq xx : Fin d → ZMod L) :
    (Fixed.torusMatrix (fun _ => -EE) *ᵥ planeWave qq) xx =
      ((gridDispersion qq : ℂ) - (EE : ℂ)) * planeWave qq xx := by
  rw [Matrix.mulVec, dotProduct]
  unfold Fixed.torusMatrix
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  have hdiag :
      ∑ yy : Fin d → ZMod L, (if xx = yy then ((-EE : ℝ) : ℂ) else 0) * planeWave qq yy =
        -(EE : ℂ) * planeWave qq xx := by
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp
  have hhop :
      ∑ yy : Fin d → ZMod L,
          (-(∑ jj : Fin d,
            ((if yy = xx + Pi.single jj 1 then (1 : ℂ) else 0) +
              (if yy = xx - Pi.single jj 1 then (1 : ℂ) else 0)))) * planeWave qq yy =
        (gridDispersion qq : ℂ) * planeWave qq xx := by
    simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcoord : ∀ jj : Fin d,
        ∑ yy : Fin d → ZMod L,
          ((if yy = xx + Pi.single jj 1 then (1 : ℂ) else 0) +
            (if yy = xx - Pi.single jj 1 then (1 : ℂ) else 0)) * planeWave qq yy =
          ((2 * Real.cos (2 * Real.pi * ((qq jj).val : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
            planeWave qq xx := by
      intro jj
      simp_rw [add_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
      rw [planeWave_add_right, planeWave_sub_right, planeWave_single, ← waveCoord_neg,
        ← mul_add, waveCoord_add_neg, mul_comm]
    simp_rw [hcoord]
    rw [← Finset.sum_mul]
    unfold gridDispersion
    push_cast
    rw [← Finset.mul_sum]
    ring
  rw [hhop, hdiag]
  ring

private noncomputable def freeOp [NeZero L] (EE tt : ℝ) (rr : ℂ) :
    Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ :=
  Fixed.torusMatrix (fun _ => -EE) -
    ((tt : ℂ) * rr) • (1 : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ)

private lemma op_mulVec_planeWave [NeZero L] (EE tt : ℝ) (rr : ℂ) (qq xx : Fin d → ZMod L) :
    ∑ yy : Fin d → ZMod L, freeOp EE tt rr xx yy * planeWave qq yy =
      ((gridDispersion qq : ℂ) - (EE : ℂ) - (tt : ℂ) * rr) * planeWave qq xx := by
  unfold freeOp
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, sub_mul]
  rw [Finset.sum_sub_distrib]
  have hleft :
      ∑ yy : Fin d → ZMod L, Fixed.torusMatrix (fun _ => -EE) xx yy * planeWave qq yy =
        ((gridDispersion qq : ℂ) - (EE : ℂ)) * planeWave qq xx := by
    simpa [Matrix.mulVec, dotProduct] using torusMatrix_mulVec_planeWave EE qq xx
  have hright :
      ∑ yy : Fin d → ZMod L,
        ((tt : ℂ) * rr * (if xx = yy then (1 : ℂ) else 0)) * planeWave qq yy =
        (tt : ℂ) * rr * planeWave qq xx := by
    simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [hleft, hright]
  ring

private lemma propagator_denom_ne_zero (EE tt : ℝ) (rr : ℂ) (ht : 0 < tt) (hr : 0 < rr.im)
    (qq : Fin d → ZMod L) : ((gridDispersion qq : ℂ) - (EE : ℂ) - (tt : ℂ) * rr) ≠ 0 := by
  intro hzero
  have him : (((gridDispersion qq : ℂ) - (EE : ℂ) - (tt : ℂ) * rr)).im = 0 := by
    rw [hzero]
    simp
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_sub, zero_mul, add_zero] at him
  have hpos : 0 < tt * rr.im := mul_pos ht hr
  linarith

private noncomputable def freeGreenSpec [NeZero L] (EE tt : ℝ) (rr : ℂ) :
    Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ :=
  fun xx yy => ((L : ℂ) ^ d)⁻¹ * ∑ qq : Fin d → ZMod L,
    gridPropagator EE tt rr qq * planeWave qq (xx - yy)

private lemma op_mul_freeGreenSpec [NeZero L] (EE tt : ℝ) (rr : ℂ) (ht : 0 < tt)
    (hr : 0 < rr.im) :
    freeOp (d := d) (L := L) EE tt rr * freeGreenSpec EE tt rr = 1 := by
  ext xx zz
  rw [Matrix.mul_apply, Matrix.one_apply]
  unfold freeGreenSpec
  have hterm : ∀ yy : Fin d → ZMod L,
      freeOp EE tt rr xx yy *
        (((L : ℂ) ^ d)⁻¹ * ∑ qq : Fin d → ZMod L,
          gridPropagator EE tt rr qq * planeWave qq (yy - zz)) =
      ((L : ℂ) ^ d)⁻¹ * ∑ qq : Fin d → ZMod L,
        gridPropagator EE tt rr qq * (starRingEnd ℂ) (planeWave qq zz) *
          (freeOp EE tt rr xx yy * planeWave qq yy) := by
    intro yy
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun qq _ => ?_
    rw [planeWave_sub_right]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ qq : Fin d → ZMod L,
      ∑ yy : Fin d → ZMod L,
        gridPropagator EE tt rr qq * (starRingEnd ℂ) (planeWave qq zz) *
          (freeOp EE tt rr xx yy * planeWave qq yy) =
      planeWave qq (xx - zz) := by
    intro qq
    rw [← Finset.mul_sum, op_mulVec_planeWave EE tt rr qq xx]
    have hcancel :
        gridPropagator EE tt rr qq * ((gridDispersion qq : ℂ) - (EE : ℂ) - (tt : ℂ) * rr) = 1 := by
      unfold gridPropagator
      exact inv_mul_cancel₀ (propagator_denom_ne_zero EE tt rr ht hr qq)
    rw [planeWave_sub_right]
    calc
      gridPropagator EE tt rr qq * (starRingEnd ℂ) (planeWave qq zz) *
          (((gridDispersion qq : ℂ) - (EE : ℂ) - (tt : ℂ) * rr) * planeWave qq xx)
        = (gridPropagator EE tt rr qq * ((gridDispersion qq : ℂ) - (EE : ℂ) - (tt : ℂ) * rr)) *
            (planeWave qq xx * (starRingEnd ℂ) (planeWave qq zz)) := by ring
      _ = planeWave qq xx * (starRingEnd ℂ) (planeWave qq zz) := by rw [hcancel, one_mul]
  simp_rw [hinner]
  rw [sum_planeWave_sub_left]
  have hLd : (L : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
  by_cases hxz : xx = zz
  · rw [if_pos hxz, if_pos hxz, inv_mul_cancel₀ hLd]
  · rw [if_neg hxz, if_neg hxz, mul_zero]

private lemma freeGreen_eq_spec [NeZero L] (EE tt : ℝ) (rr : ℂ) (ht : 0 < tt)
    (hr : 0 < rr.im) :
    freeGreen (d := d) (L := L) EE tt rr = freeGreenSpec EE tt rr := by
  change (freeOp (d := d) (L := L) EE tt rr)⁻¹ = freeGreenSpec EE tt rr
  exact Matrix.inv_eq_right_inv (op_mul_freeGreenSpec EE tt rr ht hr)

private lemma freeGreen_symm [NeZero L] (EE tt : ℝ) (rr : ℂ) (ht : 0 < tt) (hr : 0 < rr.im)
    (xx yy : Fin d → ZMod L) :
    freeGreen EE tt rr yy xx = freeGreen EE tt rr xx yy := by
  rw [freeGreen_eq_spec EE tt rr ht hr]
  unfold freeGreenSpec
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (Fin d → ZMod L)) _ _ fun qq => ?_
  change gridPropagator EE tt rr qq * planeWave qq (yy - xx) =
    gridPropagator EE tt rr (-qq) * planeWave (-qq) (xx - yy)
  rw [boltzmann_gridPropagator_neg, planeWave_neg_left, ← planeWave_neg_right, neg_sub]

private lemma ofReal_norm_sq (zz : ℂ) :
    ((‖zz‖ ^ 2 : ℝ) : ℂ) = zz * (starRingEnd ℂ) zz := by
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg zz), ← Complex.mul_conj]

private lemma freeKernel_mulVec_planeWave_eq_gridSymbol [NeZero L] (EE tt : ℝ) (rr : ℂ)
    (ht : 0 < tt) (hr : 0 < rr.im) (kk xx : Fin d → ZMod L) :
    ((freeKernel EE tt rr).map Complex.ofReal *ᵥ planeWave kk) xx =
      gridSymbol EE tt rr kk * planeWave kk xx := by
  have hLd : (L : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hLd_conj : (starRingEnd ℂ) (((L : ℂ) ^ d)⁻¹) = ((L : ℂ) ^ d)⁻¹ := by
    simp
  rw [Matrix.mulVec, dotProduct]
  have hrow_term : ∀ yy : Fin d → ZMod L,
      ((freeKernel EE tt rr).map Complex.ofReal) xx yy * planeWave kk yy =
        (tt : ℂ) * (((L : ℂ) ^ d)⁻¹ * ((L : ℂ) ^ d)⁻¹) *
          ∑ qq : Fin d → ZMod L, ∑ qp : Fin d → ZMod L,
            gridPropagator EE tt rr qq * (starRingEnd ℂ) (gridPropagator EE tt rr qp) *
              planeWave (qq - qp) xx * planeWave (kk - (qq - qp)) yy := by
    intro yy
    rw [Matrix.map_apply]
    unfold freeKernel
    rw [Complex.ofReal_mul, ofReal_norm_sq, freeGreen_eq_spec EE tt rr ht hr]
    unfold freeGreenSpec
    rw [map_mul, hLd_conj, map_sum]
    simp_rw [map_mul]
    have hsum_prod :
        (∑ qq : Fin d → ZMod L, gridPropagator EE tt rr qq * planeWave qq (xx - yy)) *
          (∑ qp : Fin d → ZMod L, (starRingEnd ℂ) (gridPropagator EE tt rr qp) *
            (starRingEnd ℂ) (planeWave qp (xx - yy))) =
        ∑ qq : Fin d → ZMod L, ∑ qp : Fin d → ZMod L,
          (gridPropagator EE tt rr qq * planeWave qq (xx - yy)) *
            ((starRingEnd ℂ) (gridPropagator EE tt rr qp) *
              (starRingEnd ℂ) (planeWave qp (xx - yy))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun qq _ => ?_
      rw [Finset.mul_sum]
    have hprod :
        (((L : ℂ) ^ d)⁻¹ * ∑ qq : Fin d → ZMod L,
            gridPropagator EE tt rr qq * planeWave qq (xx - yy)) *
          (((L : ℂ) ^ d)⁻¹ * ∑ qp : Fin d → ZMod L,
            (starRingEnd ℂ) (gridPropagator EE tt rr qp) *
              (starRingEnd ℂ) (planeWave qp (xx - yy))) =
        (((L : ℂ) ^ d)⁻¹ * ((L : ℂ) ^ d)⁻¹) *
          ∑ qq : Fin d → ZMod L, ∑ qp : Fin d → ZMod L,
            (gridPropagator EE tt rr qq * planeWave qq (xx - yy)) *
              ((starRingEnd ℂ) (gridPropagator EE tt rr qp) *
                (starRingEnd ℂ) (planeWave qp (xx - yy))) := by
      rw [← hsum_prod]
      ring
    have hassoc :
        (tt : ℂ) * ((((L : ℂ) ^ d)⁻¹ * ((L : ℂ) ^ d)⁻¹) *
            ∑ qq : Fin d → ZMod L, ∑ qp : Fin d → ZMod L,
              (gridPropagator EE tt rr qq * planeWave qq (xx - yy)) *
                ((starRingEnd ℂ) (gridPropagator EE tt rr qp) *
                  (starRingEnd ℂ) (planeWave qp (xx - yy)))) * planeWave kk yy =
        (tt : ℂ) * (((L : ℂ) ^ d)⁻¹ * ((L : ℂ) ^ d)⁻¹) *
          ((∑ qq : Fin d → ZMod L, ∑ qp : Fin d → ZMod L,
            (gridPropagator EE tt rr qq * planeWave qq (xx - yy)) *
              ((starRingEnd ℂ) (gridPropagator EE tt rr qp) *
                (starRingEnd ℂ) (planeWave qp (xx - yy)))) * planeWave kk yy) := by
      ring
    rw [hprod, hassoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun qq _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun qp _ => ?_
    have hpw :
        planeWave qq (xx - yy) * (starRingEnd ℂ) (planeWave qp (xx - yy)) * planeWave kk yy =
          planeWave (qq - qp) xx * planeWave (kk - (qq - qp)) yy := by
      rw [← planeWave_sub_left, planeWave_sub_right]
      calc
        planeWave (qq - qp) xx * (starRingEnd ℂ) (planeWave (qq - qp) yy) * planeWave kk yy
          = planeWave (qq - qp) xx * (planeWave kk yy * (starRingEnd ℂ) (planeWave (qq - qp) yy)) := by
              ring
        _ = planeWave (qq - qp) xx * planeWave (kk - (qq - qp)) yy := by
              rw [← planeWave_sub_left]
    calc
      (gridPropagator EE tt rr qq * planeWave qq (xx - yy)) *
          ((starRingEnd ℂ) (gridPropagator EE tt rr qp) *
            (starRingEnd ℂ) (planeWave qp (xx - yy))) * planeWave kk yy
        = gridPropagator EE tt rr qq * (starRingEnd ℂ) (gridPropagator EE tt rr qp) *
            (planeWave qq (xx - yy) * (starRingEnd ℂ) (planeWave qp (xx - yy)) *
              planeWave kk yy) := by ring
      _ = gridPropagator EE tt rr qq * (starRingEnd ℂ) (gridPropagator EE tt rr qp) *
            (planeWave (qq - qp) xx * planeWave (kk - (qq - qp)) yy) := by rw [hpw]
      _ = gridPropagator EE tt rr qq * (starRingEnd ℂ) (gridPropagator EE tt rr qp) *
            planeWave (qq - qp) xx * planeWave (kk - (qq - qp)) yy := by ring
  simp_rw [hrow_term]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap : ∀ qq : Fin d → ZMod L,
      ∑ yy : Fin d → ZMod L, ∑ qp : Fin d → ZMod L,
        gridPropagator EE tt rr qq * (starRingEnd ℂ) (gridPropagator EE tt rr qp) *
          planeWave (qq - qp) xx * planeWave (kk - (qq - qp)) yy =
      (L : ℂ) ^ d * (gridPropagator EE tt rr qq *
        (starRingEnd ℂ) (gridPropagator EE tt rr (qq - kk)) * planeWave kk xx) := by
    intro qq
    rw [Finset.sum_comm]
    have hinner : ∀ qp : Fin d → ZMod L,
        ∑ yy : Fin d → ZMod L,
          gridPropagator EE tt rr qq * (starRingEnd ℂ) (gridPropagator EE tt rr qp) *
            planeWave (qq - qp) xx * planeWave (kk - (qq - qp)) yy =
        if qp = qq - kk then
          (L : ℂ) ^ d * (gridPropagator EE tt rr qq *
            (starRingEnd ℂ) (gridPropagator EE tt rr (qq - kk)) * planeWave kk xx)
        else 0 := by
      intro qp
      rw [← Finset.mul_sum, sum_planeWave]
      have hiff : kk - (qq - qp) = 0 ↔ qp = qq - kk := by
        constructor
        · intro heq
          have hsub : kk = qq - qp := sub_eq_zero.mp heq
          rw [hsub, sub_sub_cancel]
        · intro heq
          rw [heq, sub_sub_cancel, sub_self]
      by_cases hqp : qp = qq - kk
      · rw [if_pos (hiff.mpr hqp), if_pos hqp, hqp, sub_sub_cancel, mul_comm]
      · rw [if_neg (mt hiff.mp hqp), if_neg hqp, mul_zero]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  simp_rw [hswap]
  rw [← Finset.mul_sum]
  unfold gridSymbol
  rw [← Finset.sum_mul]
  calc
    (tt : ℂ) * (((L : ℂ) ^ d)⁻¹ * ((L : ℂ) ^ d)⁻¹) *
        ((L : ℂ) ^ d * ((∑ qq : Fin d → ZMod L,
          gridPropagator EE tt rr qq * (starRingEnd ℂ) (gridPropagator EE tt rr (qq - kk))) *
          planeWave kk xx))
      = (tt : ℂ) * ((L : ℂ) ^ d)⁻¹ * (((L : ℂ) ^ d)⁻¹ * (L : ℂ) ^ d) *
          (∑ qq : Fin d → ZMod L,
            gridPropagator EE tt rr qq * (starRingEnd ℂ) (gridPropagator EE tt rr (qq - kk))) *
          planeWave kk xx := by ring
    _ = (tt : ℂ) / (L : ℂ) ^ d *
          (∑ qq : Fin d → ZMod L,
            gridPropagator EE tt rr qq * (starRingEnd ℂ) (gridPropagator EE tt rr (qq - kk))) *
          planeWave kk xx := by rw [inv_mul_cancel₀ hLd, mul_one, div_eq_mul_inv]

private lemma freeKernel_mulVec_planeWave [NeZero L] (EE tt : ℝ) (rr : ℂ) (ht : 0 < tt)
    (hr : 0 < rr.im)
    (hfix : rr = (∑ qq : Fin d → ZMod L, gridPropagator EE tt rr qq) / (L : ℂ) ^ d)
    (kk : Fin d → ZMod L) :
    (freeKernel EE tt rr).map Complex.ofReal *ᵥ planeWave kk =
      ((gridSymbol EE tt rr kk).re : ℂ) • planeWave kk := by
  ext xx
  rw [freeKernel_mulVec_planeWave_eq_gridSymbol EE tt rr ht hr kk xx,
    Pi.smul_apply, smul_eq_mul]
  have hreal : ((gridSymbol EE tt rr kk).re : ℂ) = gridSymbol EE tt rr kk := by
    apply Complex.ext
    · simp
    · simp [(eq_3_1_symbol EE tt rr ht hr hfix kk).2.1]
  rw [hreal]

private lemma freeKernel_row_sum [NeZero L] (EE tt : ℝ) (rr : ℂ) (ht : 0 < tt)
    (hr : 0 < rr.im)
    (hfix : rr = (∑ qq : Fin d → ZMod L, gridPropagator EE tt rr qq) / (L : ℂ) ^ d)
    (xx : Fin d → ZMod L) :
    ∑ yy : Fin d → ZMod L, freeKernel EE tt rr xx yy = 1 := by
  have hpt := congr_fun (freeKernel_mulVec_planeWave EE tt rr ht hr hfix 0) xx
  have hsym0 : gridSymbol (d := d) (L := L) EE tt rr 0 = 1 :=
    (eq_3_1_symbol EE tt rr ht hr hfix 0).1
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hsym0] at hpt
  simp only [Matrix.map_apply, planeWave_zero_left, mul_one, Complex.one_re,
    Complex.ofReal_one] at hpt
  apply Complex.ofReal_injective
  push_cast
  exact hpt

private lemma re_finset_sum {ι : Type*} (ss : Finset ι) (gg : ι → ℂ) :
    (∑ ii ∈ ss, gg ii).re = ∑ ii ∈ ss, (gg ii).re := by
  induction ss using Finset.cons_induction with
  | empty => simp
  | cons aa tt hmem ih => simp [Finset.sum_cons, ih]

private lemma norm_sub_sq_complex (uu vv : ℂ) :
    ‖uu - vv‖ ^ 2 = ‖uu‖ ^ 2 + ‖vv‖ ^ 2 - 2 * (uu * (starRingEnd ℂ) vv).re := by
  have h1 : ((‖uu - vv‖ ^ 2 : ℝ) : ℂ) =
      ((‖uu‖ ^ 2 : ℝ) : ℂ) + ((‖vv‖ ^ 2 : ℝ) : ℂ) -
        uu * (starRingEnd ℂ) vv - (starRingEnd ℂ) (uu * (starRingEnd ℂ) vv) := by
    rw [ofReal_norm_sq, ofReal_norm_sq, ofReal_norm_sq]
    simp only [map_sub, map_mul, starRingEnd_self_apply]
    ring
  have h2 := congr_arg Complex.re h1
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.conj_re] at h2
  linarith

private lemma one_sub_gridSymbol_re [NeZero L] (EE tt : ℝ) (rr : ℂ) (hr : 0 < rr.im)
    (hfix : rr = (∑ qq : Fin d → ZMod L, gridPropagator EE tt rr qq) / (L : ℂ) ^ d)
    (kk : Fin d → ZMod L) :
    1 - (gridSymbol EE tt rr kk).re =
      tt / (2 * (L : ℝ) ^ d) * ∑ qq : Fin d → ZMod L,
        ‖gridPropagator EE tt rr qq - gridPropagator EE tt rr (qq - kk)‖ ^ 2 := by
  have hre :
      (gridSymbol EE tt rr kk).re =
        tt / (L : ℝ) ^ d * ∑ qq : Fin d → ZMod L,
          (gridPropagator EE tt rr qq *
            (starRingEnd ℂ) (gridPropagator EE tt rr (qq - kk))).re := by
    unfold gridSymbol
    have hcoef : (tt : ℂ) / (L : ℂ) ^ d = ((tt / (L : ℝ) ^ d : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcoef, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_finset_sum]
  have hsum_diff :
      ∑ qq : Fin d → ZMod L,
          ‖gridPropagator EE tt rr qq - gridPropagator EE tt rr (qq - kk)‖ ^ 2 =
        2 * ∑ qq : Fin d → ZMod L, ‖gridPropagator EE tt rr qq‖ ^ 2 -
          2 * ∑ qq : Fin d → ZMod L,
            (gridPropagator EE tt rr qq *
              (starRingEnd ℂ) (gridPropagator EE tt rr (qq - kk))).re := by
    simp_rw [norm_sub_sq_complex]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift :
        ∑ qq : Fin d → ZMod L, ‖gridPropagator EE tt rr (qq - kk)‖ ^ 2 =
          ∑ qq : Fin d → ZMod L, ‖gridPropagator EE tt rr qq‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.addRight (-kk)) _ _ (fun qq => by simp [sub_eq_add_neg])
    rw [hshift]
    ring
  have hnorm : tt / (L : ℝ) ^ d * ∑ qq : Fin d → ZMod L, ‖gridPropagator EE tt rr qq‖ ^ 2 = 1 :=
    boltzmann_sum_sq EE tt rr hr hfix
  rw [hre, hsum_diff]
  have halg :
      tt / (2 * (L : ℝ) ^ d) *
          (2 * ∑ qq : Fin d → ZMod L, ‖gridPropagator EE tt rr qq‖ ^ 2 -
            2 * ∑ qq : Fin d → ZMod L,
              (gridPropagator EE tt rr qq *
                (starRingEnd ℂ) (gridPropagator EE tt rr (qq - kk))).re) =
        tt / (L : ℝ) ^ d * ∑ qq : Fin d → ZMod L, ‖gridPropagator EE tt rr qq‖ ^ 2 -
          tt / (L : ℝ) ^ d * ∑ qq : Fin d → ZMod L,
            (gridPropagator EE tt rr qq *
              (starRingEnd ℂ) (gridPropagator EE tt rr (qq - kk))).re := by
    have htwo : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    linear_combination (tt * ((L : ℝ) ^ d)⁻¹ *
      (∑ qq : Fin d → ZMod L, ‖gridPropagator EE tt rr qq‖ ^ 2 -
        ∑ qq : Fin d → ZMod L,
          (gridPropagator EE tt rr qq *
            (starRingEnd ℂ) (gridPropagator EE tt rr (qq - kk))).re)) * htwo
  rw [halg, hnorm]

private lemma gridSymbol_re_lt_one [NeZero L] (EE tt : ℝ) (rr : ℂ) (ht : 0 < tt)
    (hr : 0 < rr.im)
    (hfix : rr = (∑ qq : Fin d → ZMod L, gridPropagator EE tt rr qq) / (L : ℂ) ^ d)
    {kk : Fin d → ZMod L} (hkk : kk ≠ 0) :
    (gridSymbol EE tt rr kk).re < 1 := by
  have hdiff := one_sub_gridSymbol_re EE tt rr hr hfix kk
  have hex : ∃ jj : Fin d, kk jj ≠ 0 := by
    by_contra hall
    apply hkk
    ext jj
    by_contra hjj
    exact hall ⟨jj, hjj⟩
  rcases hex with ⟨jj0, hjj0⟩
  have hsum_lt : ∑ jj : Fin d, Real.cos (2 * Real.pi * ((kk jj).val : ℝ) / (L : ℝ)) <
      ∑ _jj : Fin d, (1 : ℝ) :=
    Finset.sum_lt_sum (fun jj _ => Real.cos_le_one _)
      ⟨jj0, Finset.mem_univ jj0, cos_zmod_lt_one hjj0⟩
  have hdisp0 : gridDispersion (0 : Fin d → ZMod L) = -2 * ∑ _jj : Fin d, (1 : ℝ) := by
    unfold gridDispersion
    simp
  have hdisp_lt : gridDispersion (0 : Fin d → ZMod L) < gridDispersion kk := by
    rw [hdisp0, gridDispersion]
    linarith
  have hprop_ne :
      gridPropagator EE tt rr (0 : Fin d → ZMod L) ≠
        gridPropagator EE tt rr ((0 : Fin d → ZMod L) - kk) := by
    intro heq
    rw [zero_sub, boltzmann_gridPropagator_neg] at heq
    unfold gridPropagator at heq
    have hden : (gridDispersion (0 : Fin d → ZMod L) : ℂ) - (EE : ℂ) - (tt : ℂ) * rr =
        (gridDispersion kk : ℂ) - (EE : ℂ) - (tt : ℂ) * rr := by
      have hinv := congr_arg Inv.inv heq
      simpa only [_root_.inv_inv] using hinv
    have hdisp_c : (gridDispersion (0 : Fin d → ZMod L) : ℂ) = (gridDispersion kk : ℂ) := by
      linear_combination hden
    have hdisp_eq : gridDispersion (0 : Fin d → ZMod L) = gridDispersion kk :=
      Complex.ofReal_injective hdisp_c
    linarith
  have hterm_pos :
      0 < ‖gridPropagator EE tt rr (0 : Fin d → ZMod L) -
            gridPropagator EE tt rr ((0 : Fin d → ZMod L) - kk)‖ ^ 2 := by
    have hnorm_pos :
        0 < ‖gridPropagator EE tt rr (0 : Fin d → ZMod L) -
              gridPropagator EE tt rr ((0 : Fin d → ZMod L) - kk)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hprop_ne)
    positivity
  have hsum_pos :
      0 < ∑ qq : Fin d → ZMod L,
        ‖gridPropagator EE tt rr qq - gridPropagator EE tt rr (qq - kk)‖ ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum
        (fun (qq : Fin d → ZMod L) _ =>
          sq_nonneg ‖gridPropagator EE tt rr qq - gridPropagator EE tt rr (qq - kk)‖)
        (Finset.mem_univ (0 : Fin d → ZMod L)))
  have hcoef_pos : 0 < tt / (2 * (L : ℝ) ^ d) := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
    positivity
  have hpos : 0 < 1 - (gridSymbol EE tt rr kk).re := by
    rw [hdiff]
    exact mul_pos hcoef_pos hsum_pos
  linarith

private lemma freeKernel_fixed_const [NeZero L] (EE tt : ℝ) (rr : ℂ) (ht : 0 < tt)
    (hr : 0 < rr.im)
    (hfix : rr = (∑ qq : Fin d → ZMod L, gridPropagator EE tt rr qq) / (L : ℂ) ^ d)
    (ff : (Fin d → ZMod L) → ℝ) (hff : freeKernel EE tt rr *ᵥ ff = ff)
    (xx yy : Fin d → ZMod L) : ff xx = ff yy := by
  let coeff : (Fin d → ZMod L) → ℂ :=
    fun kk => ∑ zz : Fin d → ZMod L, (ff zz : ℂ) * (starRingEnd ℂ) (planeWave kk zz)
  have hcoeff_eig : ∀ kk : Fin d → ZMod L,
      ((gridSymbol EE tt rr kk).re : ℂ) * coeff kk = coeff kk := by
    intro kk
    have hstep : coeff kk =
        ∑ uu : Fin d → ZMod L,
          (∑ zz : Fin d → ZMod L,
            ((freeKernel EE tt rr uu zz : ℝ) : ℂ) * (ff zz : ℂ)) *
            (starRingEnd ℂ) (planeWave kk uu) := by
      refine Finset.sum_congr rfl fun uu _ => ?_
      have hfu : ff uu = ∑ zz : Fin d → ZMod L, freeKernel EE tt rr uu zz * ff zz := by
        have hpt := congr_fun hff uu
        simpa [Matrix.mulVec, dotProduct] using hpt.symm
      rw [hfu]
      push_cast
      rfl
    have hsymm : ∀ uu zz : Fin d → ZMod L,
        freeKernel EE tt rr uu zz = freeKernel EE tt rr zz uu := by
      intro uu zz
      unfold freeKernel
      rw [freeGreen_symm EE tt rr ht hr]
    have hcalc : coeff kk = ((gridSymbol EE tt rr kk).re : ℂ) * coeff kk := by
      calc
        coeff kk
          = ∑ uu : Fin d → ZMod L,
              (∑ zz : Fin d → ZMod L,
                ((freeKernel EE tt rr uu zz : ℝ) : ℂ) * (ff zz : ℂ)) *
                (starRingEnd ℂ) (planeWave kk uu) := hstep
        _ = ∑ uu : Fin d → ZMod L, ∑ zz : Fin d → ZMod L,
              ((freeKernel EE tt rr uu zz : ℝ) : ℂ) * (ff zz : ℂ) *
                (starRingEnd ℂ) (planeWave kk uu) := by
              simp_rw [Finset.sum_mul]
        _ = ∑ zz : Fin d → ZMod L, ∑ uu : Fin d → ZMod L,
              ((freeKernel EE tt rr uu zz : ℝ) : ℂ) * (ff zz : ℂ) *
                (starRingEnd ℂ) (planeWave kk uu) := Finset.sum_comm
        _ = ∑ zz : Fin d → ZMod L,
              ((gridSymbol EE tt rr kk).re : ℂ) *
                ((ff zz : ℂ) * (starRingEnd ℂ) (planeWave kk zz)) := by
              refine Finset.sum_congr rfl fun zz _ => ?_
              have hrew : ∀ uu : Fin d → ZMod L,
                  ((freeKernel EE tt rr uu zz : ℝ) : ℂ) * (ff zz : ℂ) *
                    (starRingEnd ℂ) (planeWave kk uu) =
                  (ff zz : ℂ) * (((freeKernel EE tt rr).map Complex.ofReal) zz uu *
                    planeWave (-kk) uu) := by
                intro uu
                rw [Matrix.map_apply, hsymm uu zz, planeWave_neg_left]
                ring
              simp_rw [hrew]
              rw [← Finset.mul_sum]
              have hmv :
                  ∑ uu : Fin d → ZMod L,
                    ((freeKernel EE tt rr).map Complex.ofReal) zz uu * planeWave (-kk) uu =
                  ((gridSymbol EE tt rr (-kk)).re : ℂ) * planeWave (-kk) zz := by
                have hpt := congr_fun
                  (freeKernel_mulVec_planeWave EE tt rr ht hr hfix (-kk)) zz
                simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using hpt
              rw [hmv, (eq_3_1_symbol EE tt rr ht hr hfix kk).2.2.1, planeWave_neg_left]
              ring
        _ = ((gridSymbol EE tt rr kk).re : ℂ) * coeff kk := by
              rw [← Finset.mul_sum]
    exact hcalc.symm
  have hcoeff_zero : ∀ kk : Fin d → ZMod L, kk ≠ 0 → coeff kk = 0 := by
    intro kk hkk
    have hlt : (gridSymbol EE tt rr kk).re < 1 :=
      gridSymbol_re_lt_one EE tt rr ht hr hfix hkk
    have hne : ((gridSymbol EE tt rr kk).re : ℂ) - 1 ≠ 0 := by
      intro hzero
      have hre : (gridSymbol EE tt rr kk).re = 1 := by
        have hre0 := congr_arg Complex.re hzero
        simp at hre0
        linarith
      linarith
    have hmul : (((gridSymbol EE tt rr kk).re : ℂ) - 1) * coeff kk = 0 := by
      linear_combination hcoeff_eig kk
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hinv : ∀ uu : Fin d → ZMod L, (ff uu : ℂ) * (L : ℂ) ^ d = coeff 0 := by
    intro uu
    have hsum1 : ∑ kk : Fin d → ZMod L, coeff kk * planeWave kk uu = coeff 0 := by
      rw [Finset.sum_eq_single (0 : Fin d → ZMod L)]
      · rw [planeWave_zero_left, mul_one]
      · intro kk _ hkk
        rw [hcoeff_zero kk hkk, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hsum2 :
        ∑ kk : Fin d → ZMod L, coeff kk * planeWave kk uu = (ff uu : ℂ) * (L : ℂ) ^ d := by
      have hexp : ∀ kk : Fin d → ZMod L,
          coeff kk * planeWave kk uu =
            ∑ zz : Fin d → ZMod L, (ff zz : ℂ) * planeWave kk (uu - zz) := by
        intro kk
        dsimp only [coeff]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun zz _ => ?_
        rw [planeWave_sub_right]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hinner : ∀ zz : Fin d → ZMod L,
          ∑ kk : Fin d → ZMod L, (ff zz : ℂ) * planeWave kk (uu - zz) =
            if uu = zz then (ff zz : ℂ) * (L : ℂ) ^ d else 0 := by
        intro zz
        rw [← Finset.mul_sum, sum_planeWave_sub_left]
        by_cases huz : uu = zz
        · simp [huz]
        · simp [huz]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [← hsum2, hsum1]
  have hLd : (L : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have heq_c : (ff xx : ℂ) = (ff yy : ℂ) :=
    mul_right_cancel₀ hLd ((hinv xx).trans (hinv yy).symm)
  exact Complex.ofReal_injective heq_c

/-- For `t₀ > 0` and at a fixed point `r` with `Im r > 0`, the free kernel is a symmetric random walk with
only constant harmonic functions, and it acts on plane waves by the real part of the symbol `gridSymbol` of
(3.1). -/
theorem free_kernel [NeZero L] (E t₀ : ℝ) (r : ℂ) (ht : 0 < t₀) (hr : 0 < r.im)
    (hfix : r = (∑ q : Fin d → ZMod L, gridPropagator E t₀ r q) / (L : ℂ) ^ d) :
    (freeKernel (d := d) (L := L) E t₀ r).IsSymm ∧ (∀ x y, 0 ≤ freeKernel (d := d) (L := L) E t₀ r x y) ∧
      (∀ x, ∑ y, freeKernel (d := d) (L := L) E t₀ r x y = 1) ∧
      (∀ f : (Fin d → ZMod L) → ℝ, freeKernel E t₀ r *ᵥ f = f → ∀ x y, f x = f y) ∧
      (∀ x, freeGreen (d := d) (L := L) E t₀ r x x = r) ∧
      ∀ k : Fin d → ZMod L, (freeKernel E t₀ r).map Complex.ofReal *ᵥ planeWave k =
        ((gridSymbol E t₀ r k).re : ℂ) • planeWave k := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext xx yy
    simp only [Matrix.transpose_apply]
    unfold freeKernel
    rw [freeGreen_symm E t₀ r ht hr]
  · intro xx yy
    unfold freeKernel
    positivity
  · exact freeKernel_row_sum E t₀ r ht hr hfix
  · exact freeKernel_fixed_const E t₀ r ht hr hfix
  · intro xx
    rw [freeGreen_eq_spec E t₀ r ht hr]
    unfold freeGreenSpec
    simp only [sub_self, planeWave_zero_right, mul_one]
    rw [← div_eq_inv_mul]
    exact hfix.symm
  · exact freeKernel_mulVec_planeWave E t₀ r ht hr hfix

end AndersonDiffusion.Walk
