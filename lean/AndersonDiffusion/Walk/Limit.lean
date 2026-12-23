-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.Symbol
public import AndersonDiffusion.Walk.SelfEnergy

/-!
# Proposition 3.3, the limit (3.8) of the walk

The number `1 - m_τ(k)` of the walk with the first damping `t₀ = g²/3 + η` tends to
`1 / (1 + D₀ |ξ|² / α)` when `g → 0` and `η / g² → 0`, uniformly in the energy and in the size of
the torus, if its side is at least `η⁻¹⁰`.
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open MeasureTheory Filter Topology

variable {d : ℕ}

private lemma walk_one_sub_mTau_sub_inv_le (tauVal fVal diffVal : ℝ)
    (htau_pos : 0 < tauVal) (htau_half : tauVal ≤ 1 / 2) (hf_le : fVal ≤ 1) (hdiff_nn : 0 ≤ diffVal) :
    |(1 - mTau tauVal fVal) - 1 / (1 + diffVal)| ≤ |(1 - fVal) / tauVal - diffVal| + 2 * tauVal := by
  set xVal : ℝ := (1 - fVal) / tauVal
  have hx_nn : 0 ≤ xVal := div_nonneg (sub_nonneg.mpr hf_le) htau_pos.le
  have h1mf : 1 - fVal = tauVal * xVal := by
    dsimp [xVal]
    rw [mul_comm, div_mul_cancel₀ _ htau_pos.ne']
  have hden1_ge : 1 ≤ 1 + (1 - tauVal) * xVal := by nlinarith only [htau_half, hx_nn]
  have hden1_pos : 0 < 1 + (1 - tauVal) * xVal := by linarith only [hden1_ge]
  have hden2_ge : 1 ≤ 1 + diffVal := by linarith only [hdiff_nn]
  have hden2_pos : 0 < 1 + diffVal := by linarith only [hden2_ge]
  have hden1_ne : 1 + (1 - tauVal) * xVal ≠ 0 := hden1_pos.ne'
  have hden2_ne : 1 + diffVal ≠ 0 := hden2_pos.ne'
  have hmtau : 1 - mTau tauVal fVal = (1 - tauVal * xVal) / (1 + (1 - tauVal) * xVal) := by
    unfold mTau
    have hdenom : tauVal + (1 - tauVal) * (1 - fVal) = tauVal * (1 + (1 - tauVal) * xVal) := by
      rw [h1mf]
      ring
    rw [hdenom, h1mf]
    have hcancel : tauVal * xVal / (tauVal * (1 + (1 - tauVal) * xVal)) =
        xVal / (1 + (1 - tauVal) * xVal) := by
      rw [div_eq_iff (mul_ne_zero htau_pos.ne' hden1_ne),
        mul_comm tauVal (1 + (1 - tauVal) * xVal), ← mul_assoc,
        div_mul_cancel₀ _ hden1_ne, mul_comm]
    rw [hcancel, eq_div_iff hden1_ne, sub_mul, one_mul, div_mul_cancel₀ _ hden1_ne]
    ring
  rw [hmtau]
  have hdiff_eq :
      (1 - tauVal * xVal) / (1 + (1 - tauVal) * xVal) - 1 / (1 + diffVal) =
        ((diffVal - xVal) - tauVal * xVal * diffVal) /
          ((1 + (1 - tauVal) * xVal) * (1 + diffVal)) := by
    rw [eq_div_iff (mul_ne_zero hden1_ne hden2_ne)]
    have hleft : (1 - tauVal * xVal) / (1 + (1 - tauVal) * xVal) *
        ((1 + (1 - tauVal) * xVal) * (1 + diffVal)) = (1 - tauVal * xVal) * (1 + diffVal) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hden1_ne]
    have hright : 1 / (1 + diffVal) * ((1 + (1 - tauVal) * xVal) * (1 + diffVal)) =
        1 + (1 - tauVal) * xVal := by
      rw [mul_comm (1 + (1 - tauVal) * xVal), ← mul_assoc, div_mul_cancel₀ _ hden2_ne, one_mul]
    rw [sub_mul, hleft, hright]
    ring
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hden1_pos hden2_pos),
    div_le_iff₀ (mul_pos hden1_pos hden2_pos)]
  have htri : |(diffVal - xVal) - tauVal * xVal * diffVal| ≤
      |xVal - diffVal| + tauVal * xVal * diffVal := by
    have hterm_nn : 0 ≤ tauVal * xVal * diffVal := by positivity
    calc |(diffVal - xVal) - tauVal * xVal * diffVal|
        ≤ |diffVal - xVal| + |tauVal * xVal * diffVal| := abs_sub _ _
      _ = |xVal - diffVal| + tauVal * xVal * diffVal := by
          rw [abs_sub_comm, abs_of_nonneg hterm_nn]
  have hprod_ge : 1 ≤ (1 + (1 - tauVal) * xVal) * (1 + diffVal) := by
    nlinarith only [hden1_ge, hden2_ge]
  have hxd_le : xVal * diffVal ≤ 2 * ((1 + (1 - tauVal) * xVal) * (1 + diffVal)) := by
    have hx_le : xVal ≤ 2 * (1 + (1 - tauVal) * xVal) := by nlinarith only [htau_half, hx_nn]
    have hd_le : diffVal ≤ 1 + diffVal := by linarith only []
    nlinarith only [hx_le, hd_le, hx_nn, hdiff_nn, hden1_ge, hden2_ge]
  have habs_le : |xVal - diffVal| ≤
      |xVal - diffVal| * ((1 + (1 - tauVal) * xVal) * (1 + diffVal)) :=
    le_mul_of_one_le_right (abs_nonneg _) hprod_ge
  have htxd : tauVal * xVal * diffVal ≤
      2 * tauVal * ((1 + (1 - tauVal) * xVal) * (1 + diffVal)) := by
    calc tauVal * xVal * diffVal = tauVal * (xVal * diffVal) := by ring
      _ ≤ tauVal * (2 * ((1 + (1 - tauVal) * xVal) * (1 + diffVal))) :=
          mul_le_mul_of_nonneg_left hxd_le htau_pos.le
      _ = 2 * tauVal * ((1 + (1 - tauVal) * xVal) * (1 + diffVal)) := by ring
  rw [add_mul]
  linarith only [htri, habs_le, htxd]

private lemma walk_one_sub_gridSymbol_re {Lval : ℕ} [NeZero Lval] (energy damp : ℝ) (rVal : ℂ)
    (hr_im : 0 < rVal.im)
    (hfix : rVal = (∑ qpt : Fin d → ZMod Lval, gridPropagator energy damp rVal qpt) / (Lval : ℂ) ^ d)
    (kVec : Fin d → ZMod Lval) :
    1 - (gridSymbol energy damp rVal kVec).re =
      damp / (Lval : ℝ) ^ d * ∑ qpt : Fin d → ZMod Lval,
        (‖gridPropagator energy damp rVal qpt‖ ^ 2 -
          (gridPropagator energy damp rVal qpt *
            (starRingEnd ℂ) (gridPropagator energy damp rVal (qpt - kVec))).re) := by
  have hsum_one : damp / (Lval : ℝ) ^ d * ∑ qpt : Fin d → ZMod Lval,
      ‖gridPropagator energy damp rVal qpt‖ ^ 2 = 1 :=
    boltzmann_sum_sq energy damp rVal hr_im hfix
  have hsym_re : (gridSymbol energy damp rVal kVec).re =
      damp / (Lval : ℝ) ^ d * ∑ qpt : Fin d → ZMod Lval,
        (gridPropagator energy damp rVal qpt *
          (starRingEnd ℂ) (gridPropagator energy damp rVal (qpt - kVec))).re := by
    unfold gridSymbol
    have hcoeff : (damp : ℂ) / (Lval : ℂ) ^ d = ((damp / (Lval : ℝ) ^ d : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
  rw [← hsum_one, hsym_re, ← mul_sub, ← Finset.sum_sub_distrib]

private lemma walk_sqrt_sum_sq_add_le (vecA vecB : Fin d → ℝ) :
    √(∑ idx, (vecA idx + vecB idx) ^ 2) ≤ √(∑ idx, vecA idx ^ 2) + √(∑ idx, vecB idx ^ 2) := by
  have hsumA : 0 ≤ ∑ idx, vecA idx ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsumB : 0 ≤ ∑ idx, vecB idx ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ idx, vecA idx * vecB idx) ^ 2 ≤ (∑ idx, vecA idx ^ 2) * (∑ idx, vecB idx ^ 2) := by
    have hnn : (0 : ℝ) ≤ ∑ idx₁, ∑ idx₂, (vecA idx₁ * vecB idx₂ - vecA idx₂ * vecB idx₁) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hterm1 : ∑ idx₁ : Fin d, ∑ idx₂ : Fin d, (vecA idx₁ * vecB idx₂) ^ 2 =
        (∑ idx, vecA idx ^ 2) * (∑ idx, vecB idx ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have hterm2 : ∑ idx₁ : Fin d, ∑ idx₂ : Fin d, (vecA idx₂ * vecB idx₁) ^ 2 =
        (∑ idx, vecA idx ^ 2) * (∑ idx, vecB idx ^ 2) := by
      simp_rw [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
    have hcross : ∑ idx₁ : Fin d, ∑ idx₂ : Fin d,
        2 * (vecA idx₁ * vecB idx₂) * (vecA idx₂ * vecB idx₁) =
        2 * (∑ idx, vecA idx * vecB idx) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx₂ _ => ?_
      ring
    have hexp : ∑ idx₁, ∑ idx₂, (vecA idx₁ * vecB idx₂ - vecA idx₂ * vecB idx₁) ^ 2 =
        2 * ((∑ idx, vecA idx ^ 2) * (∑ idx, vecB idx ^ 2) - (∑ idx, vecA idx * vecB idx) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hterm1, hterm2, hcross]
      ring
    linarith only [hnn, hexp]
  have hinner : ∑ idx, vecA idx * vecB idx ≤ √(∑ idx, vecA idx ^ 2) * √(∑ idx, vecB idx ^ 2) := by
    rw [← Real.sqrt_mul hsumA]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : ∑ idx, (vecA idx + vecB idx) ^ 2 ≤
      (√(∑ idx, vecA idx ^ 2) + √(∑ idx, vecB idx ^ 2)) ^ 2 := by
    have hlhs : ∑ idx, (vecA idx + vecB idx) ^ 2 =
        (∑ idx, vecA idx ^ 2) + 2 * (∑ idx, vecA idx * vecB idx) + (∑ idx, vecB idx ^ 2) := by
      simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hlhs, add_sq, Real.sq_sqrt hsumA, Real.sq_sqrt hsumB]
    linarith only [hinner]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private lemma walk_abs_sqrt_sum_sq_sub_le (vecA vecB : Fin d → ℝ) :
    |√(∑ idx, vecA idx ^ 2) - √(∑ idx, vecB idx ^ 2)| ≤
      √(∑ idx, (vecA idx - vecB idx) ^ 2) := by
  rw [abs_sub_le_iff]
  constructor
  · have hadd1 := walk_sqrt_sum_sq_add_le vecB (fun idx => vecA idx - vecB idx)
    have heq1 : ∑ idx, (vecB idx + (vecA idx - vecB idx)) ^ 2 = ∑ idx, vecA idx ^ 2 :=
      Finset.sum_congr rfl fun idx _ => by ring
    rw [heq1] at hadd1
    linarith only [hadd1]
  · have hadd2 := walk_sqrt_sum_sq_add_le vecA (fun idx => vecB idx - vecA idx)
    have heq2 : ∑ idx, (vecA idx + (vecB idx - vecA idx)) ^ 2 = ∑ idx, vecB idx ^ 2 :=
      Finset.sum_congr rfl fun idx _ => by ring
    have heq3 : ∑ idx, (vecB idx - vecA idx) ^ 2 = ∑ idx, (vecA idx - vecB idx) ^ 2 :=
      Finset.sum_congr rfl fun idx _ => by ring
    rw [heq2, heq3] at hadd2
    linarith only [hadd2]

private lemma walk_sum_sq_vec (xiVec : Vec d) :
    ∑ idx : Fin d, (xiVec idx) ^ 2 = ‖xiVec‖ ^ 2 := by
  have hnorm : ‖xiVec‖ = √(∑ idx : Fin d, ‖xiVec idx‖ ^ 2) := EuclideanSpace.norm_eq xiVec
  rw [hnorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma walk_gridLength_sub_abs_le {Lval : ℕ} (scaleVal : ℝ) (hscale : 0 ≤ scaleVal)
    (xiVec : Vec d) (kVec : Fin d → ZMod Lval)
    (hkVec : ∀ idx, |2 * Real.pi * ((kVec idx).valMinAbs : ℝ) / Lval - scaleVal * xiVec idx| ≤
      2 * Real.pi / Lval) :
    |gridLength kVec - scaleVal * ‖xiVec‖| ≤ √(d : ℝ) * (2 * Real.pi / Lval) := by
  have hL_nn : (0 : ℝ) ≤ 2 * Real.pi / Lval := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    positivity
  have hm_eq : √(∑ idx : Fin d, (scaleVal * xiVec idx) ^ 2) = scaleVal * ‖xiVec‖ := by
    have hsum : ∑ idx : Fin d, (scaleVal * xiVec idx) ^ 2 = (scaleVal * ‖xiVec‖) ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum, walk_sum_sq_vec]
    rw [hsum, Real.sqrt_sq (mul_nonneg hscale (norm_nonneg xiVec))]
  rw [gridLength, ← hm_eq]
  refine (walk_abs_sqrt_sum_sq_sub_le
    (fun idx => 2 * Real.pi * ((kVec idx).valMinAbs : ℝ) / Lval)
    (fun idx => scaleVal * xiVec idx)).trans ?_
  have hsum_le : ∑ idx : Fin d,
      (2 * Real.pi * ((kVec idx).valMinAbs : ℝ) / Lval - scaleVal * xiVec idx) ^ 2 ≤
      (d : ℝ) * (2 * Real.pi / Lval) ^ 2 := by
    calc ∑ idx : Fin d,
          (2 * Real.pi * ((kVec idx).valMinAbs : ℝ) / Lval - scaleVal * xiVec idx) ^ 2
        ≤ ∑ _idx : Fin d, (2 * Real.pi / Lval) ^ 2 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hkVec idx) 2
      _ = (d : ℝ) * (2 * Real.pi / Lval) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc √(∑ idx : Fin d,
        (2 * Real.pi * ((kVec idx).valMinAbs : ℝ) / Lval - scaleVal * xiVec idx) ^ 2)
      ≤ √((d : ℝ) * (2 * Real.pi / Lval) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = √(d : ℝ) * (2 * Real.pi / Lval) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hL_nn]

private lemma walk_inv_cube_sub_abs_le {bLow bHigh rIm bIm epsVal : ℝ}
    (hbLow : 0 < bLow) (hbLow_le : bLow ≤ bIm) (hbIm_le : bIm ≤ bHigh)
    (heps_half : epsVal ≤ bLow / 2) (hclose : |rIm - bIm| ≤ epsVal) :
    bLow / 2 ≤ rIm ∧ |1 / rIm ^ 3 - 1 / bIm ^ 3| ≤ 56 * bHigh ^ 2 / bLow ^ 6 * epsVal := by
  have hr_ge : bLow / 2 ≤ rIm := by
    have hlow := (abs_sub_le_iff.mp hclose).2
    linarith only [hbLow_le, heps_half, hlow]
  have hr_pos : 0 < rIm := by linarith only [hbLow, hr_ge]
  have hbIm_pos : 0 < bIm := by linarith only [hbLow, hbLow_le]
  have hbHigh_pos : 0 < bHigh := by linarith only [hbIm_pos, hbIm_le]
  have hr_le : rIm ≤ 2 * bHigh := by
    have hupp := (abs_sub_le_iff.mp hclose).1
    linarith only [hbLow_le, hbIm_le, heps_half, hupp, hbHigh_pos]
  refine ⟨hr_ge, ?_⟩
  have hdiff : 1 / rIm ^ 3 - 1 / bIm ^ 3 =
      (bIm - rIm) * (bIm ^ 2 + bIm * rIm + rIm ^ 2) / (rIm ^ 3 * bIm ^ 3) := by
    have hr3 : rIm ^ 3 ≠ 0 := pow_ne_zero 3 hr_pos.ne'
    have hb3 : bIm ^ 3 ≠ 0 := pow_ne_zero 3 hbIm_pos.ne'
    field_simp <;> ring
  rw [hdiff, abs_div, abs_mul, abs_sub_comm]
  have hquad_nn : 0 ≤ bIm ^ 2 + bIm * rIm + rIm ^ 2 := by positivity
  have hden_pos : 0 < rIm ^ 3 * bIm ^ 3 := by positivity
  rw [abs_of_nonneg hquad_nn, abs_of_pos hden_pos]
  have hquad_le : bIm ^ 2 + bIm * rIm + rIm ^ 2 ≤ 7 * bHigh ^ 2 := by
    nlinarith only [hbIm_pos, hbIm_le, hr_pos, hr_le]
  have hden_ge : bLow ^ 6 / 8 ≤ rIm ^ 3 * bIm ^ 3 := by
    have hr3_ge : (bLow / 2) ^ 3 ≤ rIm ^ 3 := pow_le_pow_left₀ (by positivity) hr_ge 3
    have hb3_ge : bLow ^ 3 ≤ bIm ^ 3 := pow_le_pow_left₀ hbLow.le hbLow_le 3
    have hmul : (bLow / 2) ^ 3 * bLow ^ 3 ≤ rIm ^ 3 * bIm ^ 3 :=
      mul_le_mul hr3_ge hb3_ge (by positivity) (by positivity)
    linarith only [hmul, show (bLow / 2) ^ 3 * bLow ^ 3 = bLow ^ 6 / 8 by ring]
  have heps_nn : 0 ≤ epsVal := le_trans (abs_nonneg _) hclose
  have hnum_le : |rIm - bIm| * (bIm ^ 2 + bIm * rIm + rIm ^ 2) ≤ epsVal * (7 * bHigh ^ 2) :=
    mul_le_mul hclose hquad_le hquad_nn heps_nn
  have hden_inv : (rIm ^ 3 * bIm ^ 3)⁻¹ ≤ (bLow ^ 6 / 8)⁻¹ :=
    inv_anti₀ (by positivity) hden_ge
  calc |rIm - bIm| * (bIm ^ 2 + bIm * rIm + rIm ^ 2) / (rIm ^ 3 * bIm ^ 3)
      = |rIm - bIm| * (bIm ^ 2 + bIm * rIm + rIm ^ 2) * (rIm ^ 3 * bIm ^ 3)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (epsVal * (7 * bHigh ^ 2)) * (bLow ^ 6 / 8)⁻¹ :=
        mul_le_mul hnum_le hden_inv (by positivity) (by positivity)
    _ = 56 * bHigh ^ 2 / bLow ^ 6 * epsVal := by
        have hb6 : bLow ^ 6 ≠ 0 := pow_ne_zero 6 hbLow.ne'
        field_simp <;> ring

private lemma walk_gridLength_bounds
    {constL constM constA kappa kappa2 gVal etaVal damp mVal kLen : ℝ}
    (hconstL_pos : 0 < constL) (hconstM_pos : 0 < constM)
    (hconstA_eq : constA = constL * (2 * constM + constL))
    (hkappa_pos : 0 < kappa) (hkappa_le_one : kappa ≤ 1) (hkappa2_pos : 0 < kappa2)
    (hkappa_m : kappa ≤ (kappa2 / 6) ^ 2 / constM ^ 2)
    (hkappa_L : kappa ≤ kappa2 / (6 * constL))
    (hkappa_constA : kappa ≤ 1 / constA)
    (hg_pos : 0 < gVal) (hg_lt : gVal < kappa)
    (heta_pos : 0 < etaVal) (heta_lt : etaVal < kappa * gVal ^ 2)
    (hdamp_ge : gVal ^ 2 / 3 ≤ damp)
    (hm_nn : 0 ≤ mVal) (hm_le : mVal ≤ constM * gVal * √etaVal)
    (hk_nn : 0 ≤ kLen) (hk_sub_m : |kLen - mVal| ≤ constL * etaVal ^ 10) :
    kLen ≤ kappa2 * damp ∧
      |kLen ^ 2 - mVal ^ 2| ≤ constA * kappa * (gVal ^ 2 * etaVal) ∧
      kLen ^ 2 ≤ (constM ^ 2 + 1) * (gVal ^ 2 * etaVal) := by
  have hconstA_pos : 0 < constA := by rw [hconstA_eq]; positivity
  have hg_le_one : gVal ≤ 1 := by linarith only [hg_lt, hkappa_le_one]
  have hg_sq_le_g : gVal ^ 2 ≤ gVal := by nlinarith only [hg_pos, hg_le_one]
  have heta_le_one : etaVal ≤ 1 := by
    have hkg_le : kappa * gVal ^ 2 ≤ 1 :=
      mul_le_one₀ hkappa_le_one (sq_nonneg gVal) (le_trans hg_sq_le_g hg_le_one)
    linarith only [heta_lt, hkg_le]
  have hsqrt_eta_le_one : √etaVal ≤ 1 := by
    calc √etaVal ≤ √1 := Real.sqrt_le_sqrt heta_le_one
      _ = 1 := Real.sqrt_one
  have hm_sq_le : mVal ^ 2 ≤ constM ^ 2 * (gVal ^ 2 * etaVal) := by
    have hsq_m : mVal ^ 2 ≤ (constM * gVal * √etaVal) ^ 2 := pow_le_pow_left₀ hm_nn hm_le 2
    have hsq_rhs : (constM * gVal * √etaVal) ^ 2 = constM ^ 2 * (gVal ^ 2 * etaVal) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt heta_pos.le]
      ring
    linarith only [hsq_m, hsq_rhs]
  have heta10_le_eta : etaVal ^ 10 ≤ etaVal := by
    have hpow9 : etaVal ^ 9 ≤ 1 := pow_le_one₀ heta_pos.le heta_le_one
    calc etaVal ^ 10 = etaVal ^ 9 * etaVal := by ring
      _ ≤ 1 * etaVal := mul_le_mul_of_nonneg_right hpow9 heta_pos.le
      _ = etaVal := one_mul _
  have heta10_le_prod : etaVal ^ 10 ≤ kappa * (gVal ^ 2 * etaVal) := by
    have hpow8 : etaVal ^ 8 ≤ 1 := pow_le_one₀ heta_pos.le heta_le_one
    calc etaVal ^ 10 = etaVal ^ 8 * etaVal * etaVal := by ring
      _ ≤ 1 * (kappa * gVal ^ 2) * etaVal :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hpow8 heta_lt.le heta_pos.le zero_le_one) heta_pos.le
      _ = kappa * (gVal ^ 2 * etaVal) := by ring
  have hk_le_sum : kLen ≤ mVal + constL * etaVal ^ 10 := by
    have habs1 := (abs_sub_le_iff.mp hk_sub_m).1
    linarith only [habs1]
  have hk_le_k2_damp : kLen ≤ kappa2 * damp := by
    have hpart1 : constM * gVal * √etaVal ≤ kappa2 / 6 * gVal ^ 2 := by
      have hsq1 : (constM * √etaVal) ^ 2 ≤ (kappa2 / 6 * gVal) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt heta_pos.le, mul_pow]
        have hkm : kappa * constM ^ 2 ≤ (kappa2 / 6) ^ 2 :=
          (le_div_iff₀ (by positivity)).mp hkappa_m
        have hprod1 : constM ^ 2 * etaVal ≤ constM ^ 2 * (kappa * gVal ^ 2) :=
          mul_le_mul_of_nonneg_left heta_lt.le (by positivity)
        calc constM ^ 2 * etaVal ≤ constM ^ 2 * (kappa * gVal ^ 2) := hprod1
          _ = (kappa * constM ^ 2) * gVal ^ 2 := by ring
          _ ≤ (kappa2 / 6) ^ 2 * gVal ^ 2 := mul_le_mul_of_nonneg_right hkm (by positivity)
      have hlin1 : constM * √etaVal ≤ kappa2 / 6 * gVal := by
        by_contra hnot
        have hlt : kappa2 / 6 * gVal < constM * √etaVal := lt_of_not_ge hnot
        have hnn_rhs : 0 ≤ kappa2 / 6 * gVal := by positivity
        nlinarith only [hlt, hnn_rhs, hsq1]
      calc constM * gVal * √etaVal = (constM * √etaVal) * gVal := by ring
        _ ≤ (kappa2 / 6 * gVal) * gVal := mul_le_mul_of_nonneg_right hlin1 hg_pos.le
        _ = kappa2 / 6 * gVal ^ 2 := by ring
    have hpart2 : constL * etaVal ^ 10 ≤ kappa2 / 6 * gVal ^ 2 := by
      have hkL : kappa * constL ≤ kappa2 / 6 := by
        have hkL_raw := (le_div_iff₀ (show (0 : ℝ) < 6 * constL by positivity)).mp hkappa_L
        linarith only [hkL_raw, show kappa * (6 * constL) = 6 * (kappa * constL) by ring]
      calc constL * etaVal ^ 10 ≤ constL * etaVal :=
            mul_le_mul_of_nonneg_left heta10_le_eta hconstL_pos.le
        _ ≤ constL * (kappa * gVal ^ 2) := mul_le_mul_of_nonneg_left heta_lt.le hconstL_pos.le
        _ = (kappa * constL) * gVal ^ 2 := by ring
        _ ≤ (kappa2 / 6) * gVal ^ 2 := mul_le_mul_of_nonneg_right hkL (by positivity)
    calc kLen ≤ mVal + constL * etaVal ^ 10 := hk_le_sum
      _ ≤ constM * gVal * √etaVal + constL * etaVal ^ 10 := by linarith only [hm_le]
      _ ≤ kappa2 / 6 * gVal ^ 2 + kappa2 / 6 * gVal ^ 2 := by linarith only [hpart1, hpart2]
      _ = kappa2 * (gVal ^ 2 / 3) := by ring
      _ ≤ kappa2 * damp := mul_le_mul_of_nonneg_left hdamp_ge hkappa2_pos.le
  have hk_sq_sub_m_sq : |kLen ^ 2 - mVal ^ 2| ≤ constA * kappa * (gVal ^ 2 * etaVal) := by
    have hsum_le : kLen + mVal ≤ 2 * constM + constL := by
      have hm_le_c : mVal ≤ constM := by
        calc mVal ≤ constM * gVal * √etaVal := hm_le
          _ ≤ constM * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hg_le_one hconstM_pos.le)
                hsqrt_eta_le_one (Real.sqrt_nonneg _) (by positivity)
          _ = constM := by ring
      have heta10_le_one : etaVal ^ 10 ≤ 1 := pow_le_one₀ heta_pos.le heta_le_one
      have hL_le : constL * etaVal ^ 10 ≤ constL := by
        calc constL * etaVal ^ 10 ≤ constL * 1 :=
              mul_le_mul_of_nonneg_left heta10_le_one hconstL_pos.le
          _ = constL := mul_one _
      linarith only [hk_le_sum, hm_le_c, hL_le]
    have hfact : kLen ^ 2 - mVal ^ 2 = (kLen - mVal) * (kLen + mVal) := by ring
    rw [hfact, abs_mul, abs_of_nonneg (add_nonneg hk_nn hm_nn)]
    calc |kLen - mVal| * (kLen + mVal)
        ≤ (constL * etaVal ^ 10) * (2 * constM + constL) :=
          mul_le_mul hk_sub_m hsum_le (add_nonneg hk_nn hm_nn) (by positivity)
      _ ≤ (constL * (kappa * (gVal ^ 2 * etaVal))) * (2 * constM + constL) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left heta10_le_prod hconstL_pos.le) (by positivity)
      _ = constA * kappa * (gVal ^ 2 * etaVal) := by rw [hconstA_eq]; ring
  have hk_sq_le : kLen ^ 2 ≤ (constM ^ 2 + 1) * (gVal ^ 2 * etaVal) := by
    have habs2 := (abs_sub_le_iff.mp hk_sq_sub_m_sq).1
    have hAk : constA * kappa ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hconstA_pos).mp hkappa_constA
    have hdiff_le : constA * kappa * (gVal ^ 2 * etaVal) ≤ 1 * (gVal ^ 2 * etaVal) :=
      mul_le_mul_of_nonneg_right hAk (by positivity)
    rw [add_mul]
    linarith only [habs2, hm_sq_le, hdiff_le]
  exact ⟨hk_le_k2_damp, hk_sq_sub_m_sq, hk_sq_le⟩

private lemma walk_xVal_sub_diffVal_le
    {bLow bHigh sigHigh boundXi alpha0 deltaTarget
      constM constP constA constB constC1 constC2 eps1 eps2 kappa
      gVal etaVal damp tauVal alphaVal sigVal rhoVal bIm rIm xiNorm mVal kLen fVal : ℝ}
    (hbLow_pos : 0 < bLow) (hbHigh_pos : 0 < bHigh)
    (hsigHigh_pos : 0 < sigHigh) (hboundXi_pos : 0 < boundXi)
    (halpha0_pos : 0 < alpha0) (hdelta_pos : 0 < deltaTarget)
    (hconstP_eq : constP = 3 * Real.pi * sigHigh * boundXi ^ 2 / (2 * alpha0))
    (hconstB_eq : constB = 6 * Real.pi * sigHigh * constA / bLow ^ 3)
    (hconstC1_eq : constC1 = 56 * constP * bHigh ^ 3 / bLow ^ 6)
    (hconstC2_eq : constC2 = 24 * constP * bHigh / bLow ^ 3)
    (hconstA_pos : 0 < constA) (hconstB_pos : 0 < constB)
    (hconstC1_pos : 0 < constC1) (hconstC2_pos : 0 < constC2)
    (heps1_c1 : eps1 ≤ deltaTarget / (6 * constC1))
    (heps2_eq : eps2 = deltaTarget / (9 * (constM ^ 2 + 1)))
    (hkappa_pos : 0 < kappa)
    (hkappa_constB : kappa ≤ deltaTarget / (3 * constB))
    (hkappa_constC2 : kappa ≤ deltaTarget / (6 * constC2))
    (hg_pos : 0 < gVal) (heta_pos : 0 < etaVal) (hdamp_pos : 0 < damp)
    (hdamp_ge : gVal ^ 2 / 3 ≤ damp)
    (htau_eq : tauVal = etaVal / damp) (htau_pos : 0 < tauVal) (htau_lt : tauVal < 3 * kappa)
    (hg_sq_div_damp : gVal ^ 2 / damp = 3 * (1 - tauVal))
    (halpha_ge : alpha0 ≤ alphaVal) (hsig_nn : 0 ≤ sigVal) (hsig_le : sigVal ≤ sigHigh)
    (hrho_pos : 0 < rhoVal) (hbim_eq : bIm = Real.pi * rhoVal)
    (hbIm_pos : 0 < bIm) (hbIm_le : bIm ≤ bHigh)
    (hr_im_pos : 0 < rIm) (hr_im_half : bLow / 2 ≤ rIm)
    (hinv_cube : |1 / rIm ^ 3 - 1 / bIm ^ 3| ≤ 56 * bHigh ^ 2 / bLow ^ 6 * eps1)
    (hxi_nn : 0 ≤ xiNorm) (hxi_bound : xiNorm ≤ boundXi)
    (hm_sq : mVal ^ 2 = gVal ^ 2 * (2 * etaVal * bIm / alphaVal) * xiNorm ^ 2)
    (hk_sq_sub_m_sq : |kLen ^ 2 - mVal ^ 2| ≤ constA * kappa * (gVal ^ 2 * etaVal))
    (hk_sq_le : kLen ^ 2 ≤ (constM ^ 2 + 1) * (gVal ^ 2 * etaVal))
    (hquad_raw : |(1 - fVal) - Real.pi * sigVal * damp * kLen ^ 2 / (4 * (damp * rIm) ^ 3)| ≤
      eps2 * kLen ^ 2 / damp ^ 2) :
    |(1 - fVal) / tauVal - (3 * sigVal / (2 * Real.pi * rhoVal ^ 2) * xiNorm ^ 2 / alphaVal)| ≤
      deltaTarget := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have halpha_pos : 0 < alphaVal := lt_of_lt_of_le halpha0_pos halpha_ge
  have heps2_pos : 0 < eps2 := by rw [heps2_eq]; positivity
  have hconstP_pos : 0 < constP := by rw [hconstP_eq]; positivity
  set xVal : ℝ := (1 - fVal) / tauVal
  set main1 : ℝ := Real.pi * sigVal * kLen ^ 2 / (4 * damp * etaVal * rIm ^ 3)
  set main2 : ℝ := Real.pi * sigVal * mVal ^ 2 / (4 * damp * etaVal * rIm ^ 3)
  set diffVal : ℝ := 3 * sigVal / (2 * Real.pi * rhoVal ^ 2) * xiNorm ^ 2 / alphaVal
  have hterm1 : |xVal - main1| ≤ deltaTarget / 3 := by
    have hdiv : |((1 - fVal) - Real.pi * sigVal * damp * kLen ^ 2 /
        (4 * (damp * rIm) ^ 3)) / tauVal| ≤
        (eps2 * kLen ^ 2 / damp ^ 2) / tauVal := by
      rw [abs_div, abs_of_pos htau_pos]
      exact div_le_div_of_nonneg_right hquad_raw htau_pos.le
    have hlhs_eq : ((1 - fVal) - Real.pi * sigVal * damp * kLen ^ 2 /
        (4 * (damp * rIm) ^ 3)) / tauVal = xVal - main1 := by
      dsimp [xVal, main1]
      rw [sub_div]
      congr 1
      rw [htau_eq, div_div,
        div_eq_div_iff (mul_ne_zero (by positivity) (div_ne_zero heta_pos.ne' hdamp_pos.ne'))
          (by positivity)]
      have hmul : 4 * (damp * rIm) ^ 3 * (etaVal / damp) = 4 * damp ^ 2 * etaVal * rIm ^ 3 := by
        rw [mul_pow, ← mul_div_assoc, div_eq_iff hdamp_pos.ne']
        ring
      rw [hmul]
      ring
    have hrhs_eq : (eps2 * kLen ^ 2 / damp ^ 2) / tauVal =
        eps2 * (kLen ^ 2 / (damp * etaVal)) := by
      have hmul : damp ^ 2 * (etaVal / damp) = damp * etaVal := by
        rw [← mul_div_assoc, div_eq_iff hdamp_pos.ne']
        ring
      rw [htau_eq, div_div, hmul, mul_div_assoc]
    rw [hlhs_eq, hrhs_eq] at hdiv
    have hfrac_k : kLen ^ 2 / (damp * etaVal) ≤ 3 * (constM ^ 2 + 1) := by
      rw [div_le_iff₀ (mul_pos hdamp_pos heta_pos)]
      have hg_eta_le : gVal ^ 2 * etaVal ≤ 3 * (damp * etaVal) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hdamp_ge]) heta_pos.le
      calc kLen ^ 2 ≤ (constM ^ 2 + 1) * (gVal ^ 2 * etaVal) := hk_sq_le
        _ ≤ (constM ^ 2 + 1) * (3 * (damp * etaVal)) :=
            mul_le_mul_of_nonneg_left hg_eta_le (by positivity)
        _ = 3 * (constM ^ 2 + 1) * (damp * etaVal) := by ring
    calc |xVal - main1| ≤ eps2 * (kLen ^ 2 / (damp * etaVal)) := hdiv
      _ ≤ eps2 * (3 * (constM ^ 2 + 1)) := mul_le_mul_of_nonneg_left hfrac_k heps2_pos.le
      _ = deltaTarget / 3 := by
          rw [heps2_eq, eq_div_iff (by norm_num : (3 : ℝ) ≠ 0), mul_assoc]
          have hmul : (3 * (constM ^ 2 + 1)) * 3 = 9 * (constM ^ 2 + 1) := by ring
          rw [hmul, div_mul_cancel₀ _ (by positivity)]
  have hterm2 : |main1 - main2| ≤ deltaTarget / 3 := by
    have hdiff_eq : main1 - main2 =
        Real.pi * sigVal / (4 * damp * etaVal * rIm ^ 3) * (kLen ^ 2 - mVal ^ 2) := by
      dsimp [main1, main2]
      ring
    have hcoeff_nn : 0 ≤ Real.pi * sigVal / (4 * damp * etaVal * rIm ^ 3) := by positivity
    rw [hdiff_eq, abs_mul, abs_of_nonneg hcoeff_nn]
    have hden_ge : gVal ^ 2 * etaVal * bLow ^ 3 / 6 ≤ 4 * damp * etaVal * rIm ^ 3 := by
      have hr3_ge : (bLow / 2) ^ 3 ≤ rIm ^ 3 := pow_le_pow_left₀ (by positivity) hr_im_half 3
      have hden1 : 4 * (gVal ^ 2 / 3) * etaVal * (bLow / 2) ^ 3 ≤
          4 * damp * etaVal * rIm ^ 3 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdamp_ge (by positivity)) heta_pos.le)
          hr3_ge (by positivity) (by positivity)
      linarith only [hden1, show 4 * (gVal ^ 2 / 3) * etaVal * (bLow / 2) ^ 3 =
        gVal ^ 2 * etaVal * bLow ^ 3 / 6 by ring]
    have hcoeff_le : Real.pi * sigVal / (4 * damp * etaVal * rIm ^ 3) ≤
        6 * Real.pi * sigHigh / (gVal ^ 2 * etaVal * bLow ^ 3) := by
      have hcoeff1 : Real.pi * sigVal / (4 * damp * etaVal * rIm ^ 3) ≤
          Real.pi * sigHigh / (gVal ^ 2 * etaVal * bLow ^ 3 / 6) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsig_le hpi_pos.le)
          (by positivity) hden_ge
      have hcoeff2 : Real.pi * sigHigh / (gVal ^ 2 * etaVal * bLow ^ 3 / 6) =
          6 * Real.pi * sigHigh / (gVal ^ 2 * etaVal * bLow ^ 3) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      linarith only [hcoeff1, hcoeff2]
    calc Real.pi * sigVal / (4 * damp * etaVal * rIm ^ 3) * |kLen ^ 2 - mVal ^ 2|
        ≤ (6 * Real.pi * sigHigh / (gVal ^ 2 * etaVal * bLow ^ 3)) *
            (constA * kappa * (gVal ^ 2 * etaVal)) :=
          mul_le_mul hcoeff_le hk_sq_sub_m_sq (abs_nonneg _) (by positivity)
      _ = constB * kappa := by
          rw [hconstB_eq, div_mul_eq_mul_div, div_mul_eq_mul_div,
            div_eq_div_iff (by positivity) (by positivity)]
          ring
      _ ≤ deltaTarget / 3 := by
          have hkB_raw := (le_div_iff₀ (show (0 : ℝ) < 3 * constB by positivity)).mp hkappa_constB
          linarith only [hkB_raw, show kappa * (3 * constB) = 3 * (constB * kappa) by ring]
  have hterm3 : |main2 - diffVal| ≤ deltaTarget / 3 := by
    set factorP : ℝ := 3 * Real.pi * sigVal * xiNorm ^ 2 / (2 * alphaVal)
    have hP_nn : 0 ≤ factorP := by dsimp [factorP]; positivity
    have hP_le : factorP ≤ constP := by
      dsimp [factorP]
      rw [hconstP_eq]
      have hnum_P : 3 * Real.pi * sigVal * xiNorm ^ 2 ≤ 3 * Real.pi * sigHigh * boundXi ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsig_le (by positivity))
          (pow_le_pow_left₀ hxi_nn hxi_bound 2) (sq_nonneg _) (by positivity)
      exact div_le_div₀ (by positivity) hnum_P (by positivity) (by linarith only [halpha_ge])
    have hmain2_eq : main2 = factorP * bIm * ((1 - tauVal) / rIm ^ 3) := by
      dsimp [main2, factorP]
      rw [hm_sq]
      have hstepA :
          Real.pi * sigVal * (gVal ^ 2 * (2 * etaVal * bIm / alphaVal) * xiNorm ^ 2) /
            (4 * damp * etaVal * rIm ^ 3) =
          (Real.pi * sigVal * xiNorm ^ 2 / (2 * alphaVal)) * bIm *
              (gVal ^ 2 / damp) / rIm ^ 3 := by
        have hlhs :
            Real.pi * sigVal * (gVal ^ 2 * (2 * etaVal * bIm / alphaVal) * xiNorm ^ 2) /
              (4 * damp * etaVal * rIm ^ 3) =
            (Real.pi * sigVal * gVal ^ 2 * (2 * etaVal * bIm) * xiNorm ^ 2) /
              (alphaVal * (4 * damp * etaVal * rIm ^ 3)) := by
          rw [← mul_div_assoc (gVal ^ 2), div_mul_eq_mul_div, ← mul_div_assoc (Real.pi * sigVal),
            div_div]
          ring
        have hrhs :
            (Real.pi * sigVal * xiNorm ^ 2 / (2 * alphaVal)) * bIm *
                (gVal ^ 2 / damp) / rIm ^ 3 =
            (Real.pi * sigVal * xiNorm ^ 2 * bIm * gVal ^ 2) /
              (2 * alphaVal * damp * rIm ^ 3) := by
          rw [div_mul_eq_mul_div, div_mul_div_comm, div_div]
        rw [hlhs, hrhs, div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hstepA, hg_sq_div_damp]
      ring
    have hdiff_eq3 : diffVal = factorP * bIm * (1 / bIm ^ 3) := by
      dsimp [diffVal, factorP]
      rw [hbim_eq]
      have hlhs : 3 * sigVal / (2 * Real.pi * rhoVal ^ 2) * xiNorm ^ 2 / alphaVal =
          (3 * sigVal * xiNorm ^ 2) / (2 * Real.pi * rhoVal ^ 2 * alphaVal) := by
        rw [div_mul_eq_mul_div, div_div]
      have hrhs : 3 * Real.pi * sigVal * xiNorm ^ 2 / (2 * alphaVal) * (Real.pi * rhoVal) *
            (1 / (Real.pi * rhoVal) ^ 3) =
          (3 * Real.pi * sigVal * xiNorm ^ 2 * (Real.pi * rhoVal)) /
            (2 * alphaVal * (Real.pi * rhoVal) ^ 3) := by
        rw [div_mul_eq_mul_div, div_mul_div_comm, mul_one]
      rw [hlhs, hrhs, div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hsplit : main2 - diffVal =
        factorP * bIm * ((1 / rIm ^ 3 - 1 / bIm ^ 3) - tauVal / rIm ^ 3) := by
      rw [hmain2_eq, hdiff_eq3]
      ring
    rw [hsplit, abs_mul, abs_of_nonneg (mul_nonneg hP_nn hbIm_pos.le)]
    have htri : |(1 / rIm ^ 3 - 1 / bIm ^ 3) - tauVal / rIm ^ 3| ≤
        |1 / rIm ^ 3 - 1 / bIm ^ 3| + tauVal / rIm ^ 3 := by
      have htr_nn : 0 ≤ tauVal / rIm ^ 3 := by positivity
      calc |(1 / rIm ^ 3 - 1 / bIm ^ 3) - tauVal / rIm ^ 3|
          ≤ |1 / rIm ^ 3 - 1 / bIm ^ 3| + |tauVal / rIm ^ 3| := abs_sub _ _
        _ = |1 / rIm ^ 3 - 1 / bIm ^ 3| + tauVal / rIm ^ 3 := by rw [abs_of_nonneg htr_nn]
    have htau_rim : tauVal / rIm ^ 3 ≤ 24 * kappa / bLow ^ 3 := by
      have hr3_ge3 : bLow ^ 3 / 8 ≤ rIm ^ 3 := by
        have hr3_raw : (bLow / 2) ^ 3 ≤ rIm ^ 3 := pow_le_pow_left₀ (by positivity) hr_im_half 3
        linarith only [hr3_raw, show (bLow / 2) ^ 3 = bLow ^ 3 / 8 by ring]
      have htau1 : tauVal / rIm ^ 3 ≤ (3 * kappa) / (bLow ^ 3 / 8) :=
        div_le_div₀ (by positivity) htau_lt.le (by positivity) hr3_ge3
      have htau2 : (3 * kappa) / (bLow ^ 3 / 8) = 24 * kappa / bLow ^ 3 := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      linarith only [htau1, htau2]
    have hPb_le : factorP * bIm ≤ constP * bHigh :=
      mul_le_mul hP_le hbIm_le hbIm_pos.le hconstP_pos.le
    have hterm3a : constP * bHigh * (56 * bHigh ^ 2 / bLow ^ 6 * eps1) ≤ deltaTarget / 6 := by
      have h3a_eq : constP * bHigh * (56 * bHigh ^ 2 / bLow ^ 6 * eps1) = constC1 * eps1 := by
        rw [hconstC1_eq]
        ring
      rw [h3a_eq]
      have h3a_raw := (le_div_iff₀ (show (0 : ℝ) < 6 * constC1 by positivity)).mp heps1_c1
      linarith only [h3a_raw, show eps1 * (6 * constC1) = 6 * (constC1 * eps1) by ring]
    have hterm3b : constP * bHigh * (24 * kappa / bLow ^ 3) ≤ deltaTarget / 6 := by
      have h3b_eq : constP * bHigh * (24 * kappa / bLow ^ 3) = constC2 * kappa := by
        rw [hconstC2_eq]
        ring
      rw [h3b_eq]
      have h3b_raw := (le_div_iff₀ (show (0 : ℝ) < 6 * constC2 by positivity)).mp hkappa_constC2
      linarith only [h3b_raw, show kappa * (6 * constC2) = 6 * (constC2 * kappa) by ring]
    calc factorP * bIm * |(1 / rIm ^ 3 - 1 / bIm ^ 3) - tauVal / rIm ^ 3|
        ≤ (constP * bHigh) * (56 * bHigh ^ 2 / bLow ^ 6 * eps1 + 24 * kappa / bLow ^ 3) := by
          refine mul_le_mul hPb_le ?_ (abs_nonneg _) (by positivity)
          linarith only [htri, hinv_cube, htau_rim]
      _ = constP * bHigh * (56 * bHigh ^ 2 / bLow ^ 6 * eps1) +
            constP * bHigh * (24 * kappa / bLow ^ 3) := by ring
      _ ≤ deltaTarget / 6 + deltaTarget / 6 := add_le_add hterm3a hterm3b
      _ = deltaTarget / 3 := by ring
  have hstep1 : |xVal - diffVal| ≤ |xVal - main1| + |main1 - diffVal| :=
    abs_sub_le xVal main1 diffVal
  have hstep2 : |main1 - diffVal| ≤ |main1 - main2| + |main2 - diffVal| :=
    abs_sub_le main1 main2 diffVal
  linarith only [hstep1, hstep2, hterm1, hterm2, hterm3]

/-- The limit of the walk, from a density `ρ` of the free energy, a density `σ` of the velocity and the boundary values
`b` of the free resolvent with `Im b = π ρ`. The number `r` is the average of the propagator over the momentum grid, with
`Im r ≥ c > 0` and `|r| ≤ C`, and the side of the torus is at least `η⁻¹⁰`. -/
theorem walk_limit (hd : 1 ≤ d) (U : Set ℝ) (hU : IsOpen U) (K : Set ℝ) (hK : IsCompact K) (hKU : K ⊆ U)
    (ρ σ : ℝ → ℝ) (hρ : ∀ E ∈ U, 0 < ρ E) (hσ : IsVelocityDensity d U σ) (hσ0 : ∀ E ∈ U, 0 ≤ σ E)
    (b : ℝ → ℂ) (hbc : ContinuousOn b U) (hbim : ∀ E ∈ U, (b E).im = Real.pi * ρ E)
    (hb : ∀ E ∈ U, Tendsto (fun z : ℂ => ∫ q, ((dispersion q : ℂ) - z)⁻¹ ∂momentum d)
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 (b E)))
    (c C : ℝ) (hc : 0 < c) (B α₀ α₁ : ℝ) (hα₀ : 0 < α₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ κ > 0, ∀ (L : ℕ) [NeZero L] (g η E α t₀ : ℝ) (r : ℂ) (ξ : Vec d) (k : Fin d → ZMod L),
      0 < g → g < κ → 0 < η → η < κ * g ^ 2 → E ∈ K → ‖ξ‖ ≤ B → α₀ ≤ α → α ≤ α₁ → t₀ = g ^ 2 / 3 + η →
      η⁻¹ ^ 10 ≤ L → r = (∑ q : Fin d → ZMod L, gridPropagator E t₀ r q) / (L : ℂ) ^ d →
      c ≤ r.im → ‖r‖ ≤ C →
      (∀ j, |2 * Real.pi * ((k j).valMinAbs : ℝ) / L - g * √(2 * η * (b E).im / α) * ξ j| ≤ 2 * Real.pi / L) →
      |(1 - mTau (η / t₀) (gridSymbol E t₀ r k).re) -
          1 / (1 + 3 * σ E / (2 * Real.pi * ρ E ^ 2) * ‖ξ‖ ^ 2 / α)| ≤ ε ∧
        ‖r - b E‖ ≤ ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1, one_pos, ?_⟩
    intro gridN _ gVal etaVal energy alphaVal damp rVal xiVec kVec _ _ _ _ hmem
    exact False.elim hmem
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have him_cont : ContinuousOn (fun energy => (b energy).im) K :=
    Complex.continuous_im.comp_continuousOn (hbc.mono hKU)
  obtain ⟨eMin, heMinK, heMin⟩ := hK.exists_isMinOn hKne him_cont
  obtain ⟨eMax, heMaxK, heMax⟩ := hK.exists_isMaxOn hKne him_cont
  obtain ⟨eSig, heSigK, heSig⟩ := hK.exists_isMaxOn hKne (hσ.1.mono hKU)
  obtain ⟨bLow, hbLow_eq⟩ : ∃ val : ℝ, val = (b eMin).im := ⟨_, rfl⟩
  obtain ⟨bHigh, hbHigh_eq⟩ : ∃ val : ℝ, val = (b eMax).im := ⟨_, rfl⟩
  obtain ⟨sigHigh, hsigHigh_eq⟩ : ∃ val : ℝ, val = max (σ eSig) 1 := ⟨_, rfl⟩
  obtain ⟨boundXi, hboundXi_eq⟩ : ∃ val : ℝ, val = max B 1 := ⟨_, rfl⟩
  have hbLow_pos : 0 < bLow := by
    rw [hbLow_eq, hbim eMin (hKU heMinK)]
    exact mul_pos hpi_pos (hρ eMin (hKU heMinK))
  have hbLow_le_high : bLow ≤ bHigh := by
    rw [hbLow_eq, hbHigh_eq]
    exact heMin heMaxK
  have hbHigh_pos : 0 < bHigh := lt_of_lt_of_le hbLow_pos hbLow_le_high
  have hsigHigh_pos : 0 < sigHigh := by
    rw [hsigHigh_eq]
    exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hboundXi_pos : 0 < boundXi := by
    rw [hboundXi_eq]
    exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hd)
  obtain ⟨deltaTarget, hdelta_eq⟩ : ∃ val : ℝ, val = ε / 2 := ⟨_, rfl⟩
  have hdelta_pos : 0 < deltaTarget := by rw [hdelta_eq]; positivity
  obtain ⟨constL, hconstL_eq⟩ : ∃ val : ℝ, val = √(d : ℝ) * (2 * Real.pi) := ⟨_, rfl⟩
  have hconstL_pos : 0 < constL := by rw [hconstL_eq]; positivity
  obtain ⟨constM, hconstM_eq⟩ : ∃ val : ℝ, val = √(2 * bHigh / α₀) * boundXi := ⟨_, rfl⟩
  have hconstM_pos : 0 < constM := by rw [hconstM_eq]; positivity
  obtain ⟨constP, hconstP_eq⟩ : ∃ val : ℝ, val = 3 * Real.pi * sigHigh * boundXi ^ 2 / (2 * α₀) :=
    ⟨_, rfl⟩
  have hconstP_pos : 0 < constP := by rw [hconstP_eq]; positivity
  obtain ⟨constA, hconstA_eq⟩ : ∃ val : ℝ, val = constL * (2 * constM + constL) := ⟨_, rfl⟩
  have hconstA_pos : 0 < constA := by rw [hconstA_eq]; positivity
  obtain ⟨constB, hconstB_eq⟩ : ∃ val : ℝ, val = 6 * Real.pi * sigHigh * constA / bLow ^ 3 :=
    ⟨_, rfl⟩
  have hconstB_pos : 0 < constB := by rw [hconstB_eq]; positivity
  obtain ⟨constC1, hconstC1_eq⟩ : ∃ val : ℝ, val = 56 * constP * bHigh ^ 3 / bLow ^ 6 := ⟨_, rfl⟩
  have hconstC1_pos : 0 < constC1 := by rw [hconstC1_eq]; positivity
  obtain ⟨constC2, hconstC2_eq⟩ : ∃ val : ℝ, val = 24 * constP * bHigh / bLow ^ 3 := ⟨_, rfl⟩
  have hconstC2_pos : 0 < constC2 := by rw [hconstC2_eq]; positivity
  obtain ⟨eps1, heps1_eq⟩ : ∃ val : ℝ, val = min ε (min (bLow / 2) (deltaTarget / (6 * constC1))) :=
    ⟨_, rfl⟩
  have heps1_pos : 0 < eps1 := by
    rw [heps1_eq]
    exact lt_min hε (lt_min (by positivity) (by positivity))
  have heps1_eps : eps1 ≤ ε := by rw [heps1_eq]; exact min_le_left _ _
  have heps1_half : eps1 ≤ bLow / 2 := by
    rw [heps1_eq]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have heps1_c1 : eps1 ≤ deltaTarget / (6 * constC1) := by
    rw [heps1_eq]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨eps2, heps2_eq⟩ : ∃ val : ℝ, val = deltaTarget / (9 * (constM ^ 2 + 1)) := ⟨_, rfl⟩
  have heps2_pos : 0 < eps2 := by rw [heps2_eq]; positivity
  obtain ⟨kappa1, hkappa1_pos, hgridAvg⟩ :=
    grid_average_limit U hU K hK hKU b hb c C hc eps1 heps1_pos
  obtain ⟨kappa2, hkappa2_pos, hsymQuad⟩ :=
    symbol_quadratic U hU K hK hKU σ hσ c C hc eps2 heps2_pos
  obtain ⟨kappaA, hkappaA_eq⟩ :
      ∃ val : ℝ, val = min (min (1 / 6) (ε / 12)) (min (kappa1 / 2) (kappa2 / 2)) := ⟨_, rfl⟩
  obtain ⟨kappaB, hkappaB_eq⟩ :
      ∃ val : ℝ, val = min ((kappa2 / 6) ^ 2 / constM ^ 2) (kappa2 / (6 * constL)) := ⟨_, rfl⟩
  obtain ⟨kappaC, hkappaC_eq⟩ :
      ∃ val : ℝ, val =
        min (1 / constA) (min (deltaTarget / (3 * constB)) (deltaTarget / (6 * constC2))) :=
    ⟨_, rfl⟩
  obtain ⟨kappa, hkappa_eq⟩ : ∃ val : ℝ, val = min kappaA (min kappaB kappaC) := ⟨_, rfl⟩
  have hkappaA_pos : 0 < kappaA := by
    rw [hkappaA_eq]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hkappaB_pos : 0 < kappaB := by
    rw [hkappaB_eq]
    exact lt_min (by positivity) (by positivity)
  have hkappaC_pos : 0 < kappaC := by
    rw [hkappaC_eq]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hkappa_pos : 0 < kappa := by
    rw [hkappa_eq]
    exact lt_min hkappaA_pos (lt_min hkappaB_pos hkappaC_pos)
  have hkappa_le_A : kappa ≤ kappaA := by rw [hkappa_eq]; exact min_le_left _ _
  have hkappa_le_B : kappa ≤ kappaB := by
    rw [hkappa_eq]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hkappa_le_C : kappa ≤ kappaC := by
    rw [hkappa_eq]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hkappa_sixth : kappa ≤ 1 / 6 := by
    refine le_trans hkappa_le_A ?_
    rw [hkappaA_eq]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hkappa_eps : kappa ≤ ε / 12 := by
    refine le_trans hkappa_le_A ?_
    rw [hkappaA_eq]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hkappa_k1 : kappa ≤ kappa1 / 2 := by
    refine le_trans hkappa_le_A ?_
    rw [hkappaA_eq]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hkappa_k2 : kappa ≤ kappa2 / 2 := by
    refine le_trans hkappa_le_A ?_
    rw [hkappaA_eq]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hkappa_m : kappa ≤ (kappa2 / 6) ^ 2 / constM ^ 2 := by
    refine le_trans hkappa_le_B ?_
    rw [hkappaB_eq]
    exact min_le_left _ _
  have hkappa_L : kappa ≤ kappa2 / (6 * constL) := by
    refine le_trans hkappa_le_B ?_
    rw [hkappaB_eq]
    exact min_le_right _ _
  have hkappa_constA : kappa ≤ 1 / constA := by
    refine le_trans hkappa_le_C ?_
    rw [hkappaC_eq]
    exact min_le_left _ _
  have hkappa_constB : kappa ≤ deltaTarget / (3 * constB) := by
    refine le_trans hkappa_le_C ?_
    rw [hkappaC_eq]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hkappa_constC2 : kappa ≤ deltaTarget / (6 * constC2) := by
    refine le_trans hkappa_le_C ?_
    rw [hkappaC_eq]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨kappa, hkappa_pos, ?_⟩
  intro gridN hNeZero gVal etaVal energy alphaVal damp rVal xiVec kVec
    hg_pos hg_lt heta_pos heta_lt henergy hxi_le halpha_ge _halpha_le hdamp_eq hgridN_ge hfix
    hr_im_ge hr_norm_le hkVec
  have hkappa_le_one : kappa ≤ 1 := by linarith only [hkappa_sixth]
  have hg_le_one : gVal ≤ 1 := by linarith only [hg_lt, hkappa_le_one]
  have hg_sq_le_g : gVal ^ 2 ≤ gVal := by nlinarith only [hg_pos, hg_le_one]
  have hdamp_ge : gVal ^ 2 / 3 ≤ damp := by linarith only [hdamp_eq, heta_pos]
  have hdamp_pos : 0 < damp := lt_of_lt_of_le (by positivity) hdamp_ge
  have hdamp_lt_two_g : damp < 2 * gVal := by
    have hkg_le : kappa * gVal ^ 2 ≤ gVal := by
      have hmul : kappa * gVal ^ 2 ≤ 1 * gVal :=
        mul_le_mul hkappa_le_one hg_sq_le_g (sq_nonneg gVal) zero_le_one
      linarith only [hmul]
    linarith only [hdamp_eq, heta_lt, hkg_le, hg_sq_le_g, hg_pos]
  have hdamp_lt_k1 : damp < kappa1 := by linarith only [hdamp_lt_two_g, hg_lt, hkappa_k1]
  have hdamp_lt_k2 : damp < kappa2 := by linarith only [hdamp_lt_two_g, hg_lt, hkappa_k2]
  have heta_lt_damp : etaVal < damp := by
    have hg3 : 0 < gVal ^ 2 / 3 := by positivity
    linarith only [hdamp_eq, hg3]
  have hdamp_inv10_le : damp⁻¹ ^ 10 ≤ (gridN : ℝ) := by
    have hinv : damp⁻¹ ≤ etaVal⁻¹ := inv_anti₀ heta_pos heta_lt_damp.le
    exact le_trans (pow_le_pow_left₀ (by positivity) hinv 10) hgridN_ge
  have hgridN_inv_le : (gridN : ℝ)⁻¹ ≤ etaVal ^ 10 := by
    have hinv1 : (gridN : ℝ)⁻¹ ≤ (etaVal⁻¹ ^ 10)⁻¹ := inv_anti₀ (by positivity) hgridN_ge
    rw [inv_pow, inv_inv] at hinv1
    exact hinv1
  have henergyU : energy ∈ U := hKU henergy
  have hbIm_ge : bLow ≤ (b energy).im := by rw [hbLow_eq]; exact heMin henergy
  have hbIm_le : (b energy).im ≤ bHigh := by rw [hbHigh_eq]; exact heMax henergy
  have hbIm_pos : 0 < (b energy).im := lt_of_lt_of_le hbLow_pos hbIm_ge
  have hsig_nn : 0 ≤ σ energy := hσ0 energy henergyU
  have hsig_le : σ energy ≤ sigHigh := by
    rw [hsigHigh_eq]
    exact le_trans (heSig henergy) (le_max_left _ _)
  have hrho_pos : 0 < ρ energy := hρ energy henergyU
  have halpha_pos : 0 < alphaVal := lt_of_lt_of_le hα₀ halpha_ge
  have hxi_bound : ‖xiVec‖ ≤ boundXi := by
    rw [hboundXi_eq]
    exact le_trans hxi_le (le_max_left _ _)
  have hr_im_pos : 0 < rVal.im := lt_of_lt_of_le hc hr_im_ge
  have hr_close : ‖rVal - b energy‖ ≤ eps1 := by
    have hlim := hgridAvg gridN energy damp rVal henergy hdamp_pos hdamp_lt_k1 hr_im_ge hr_norm_le
      hdamp_inv10_le
    rwa [← hfix] at hlim
  have hr_close_eps : ‖rVal - b energy‖ ≤ ε := le_trans hr_close heps1_eps
  have hr_im_close : |rVal.im - (b energy).im| ≤ eps1 := by
    calc |rVal.im - (b energy).im| = |(rVal - b energy).im| := by simp
      _ ≤ ‖rVal - b energy‖ := Complex.abs_im_le_norm (rVal - b energy)
      _ ≤ eps1 := hr_close
  obtain ⟨hr_im_half, hinv_cube⟩ :=
    walk_inv_cube_sub_abs_le hbLow_pos hbIm_ge hbIm_le heps1_half hr_im_close
  set tauVal : ℝ := etaVal / damp
  have htau_pos : 0 < tauVal := div_pos heta_pos hdamp_pos
  have htau_lt : tauVal < 3 * kappa := by
    dsimp [tauVal]
    rw [div_lt_iff₀ hdamp_pos]
    have hmul : kappa * (gVal ^ 2 / 3) ≤ kappa * damp :=
      mul_le_mul_of_nonneg_left hdamp_ge hkappa_pos.le
    linarith only [heta_lt, hmul, show 3 * (kappa * (gVal ^ 2 / 3)) = kappa * gVal ^ 2 by ring,
      show 3 * (kappa * damp) = 3 * kappa * damp by ring]
  have htau_half : tauVal ≤ 1 / 2 := by linarith only [htau_lt, hkappa_sixth]
  have htau_eps : tauVal ≤ ε / 4 := by linarith only [htau_lt, hkappa_eps]
  have hg_sq_div_damp : gVal ^ 2 / damp = 3 * (1 - tauVal) := by
    dsimp [tauVal]
    rw [div_eq_iff hdamp_pos.ne', mul_sub, mul_one, sub_mul, mul_assoc,
      div_mul_cancel₀ _ hdamp_pos.ne']
    linarith only [hdamp_eq]
  set scaleVal : ℝ := gVal * √(2 * etaVal * (b energy).im / alphaVal)
  have hscale_nn : 0 ≤ scaleVal := by dsimp [scaleVal]; positivity
  set mVal : ℝ := scaleVal * ‖xiVec‖
  have hm_nn : 0 ≤ mVal := mul_nonneg hscale_nn (norm_nonneg xiVec)
  have hm_sq : mVal ^ 2 = gVal ^ 2 * (2 * etaVal * (b energy).im / alphaVal) * ‖xiVec‖ ^ 2 := by
    dsimp [mVal, scaleVal]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  have hm_le : mVal ≤ constM * gVal * √etaVal := by
    have hfrac_le : 2 * etaVal * (b energy).im / alphaVal ≤ (2 * bHigh / α₀) * etaVal := by
      have hdiv1 : 2 * etaVal * (b energy).im / alphaVal ≤ 2 * etaVal * bHigh / α₀ :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hbIm_le (by positivity)) hα₀ halpha_ge
      linarith only [hdiv1, show 2 * etaVal * bHigh / α₀ = (2 * bHigh / α₀) * etaVal by ring]
    have hsqrt_le : √(2 * etaVal * (b energy).im / alphaVal) ≤ √(2 * bHigh / α₀) * √etaVal := by
      calc √(2 * etaVal * (b energy).im / alphaVal)
          ≤ √((2 * bHigh / α₀) * etaVal) := Real.sqrt_le_sqrt hfrac_le
        _ = √(2 * bHigh / α₀) * √etaVal := Real.sqrt_mul (by positivity) etaVal
    calc mVal = gVal * √(2 * etaVal * (b energy).im / alphaVal) * ‖xiVec‖ := rfl
      _ ≤ gVal * (√(2 * bHigh / α₀) * √etaVal) * boundXi :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le hg_pos.le) hxi_bound
            (norm_nonneg xiVec) (by positivity)
      _ = constM * gVal * √etaVal := by rw [hconstM_eq]; ring
  have hk_sub_m : |gridLength kVec - mVal| ≤ constL * etaVal ^ 10 := by
    have hsub1 := walk_gridLength_sub_abs_le scaleVal hscale_nn xiVec kVec hkVec
    calc |gridLength kVec - mVal|
        ≤ √(d : ℝ) * (2 * Real.pi / gridN) := hsub1
      _ = constL * (gridN : ℝ)⁻¹ := by rw [hconstL_eq]; ring
      _ ≤ constL * etaVal ^ 10 := mul_le_mul_of_nonneg_left hgridN_inv_le hconstL_pos.le
  obtain ⟨hk_le_k2_damp, hk_sq_sub_m_sq, hk_sq_le⟩ :=
    walk_gridLength_bounds hconstL_pos hconstM_pos hconstA_eq hkappa_pos hkappa_le_one hkappa2_pos
      hkappa_m hkappa_L hkappa_constA hg_pos hg_lt heta_pos heta_lt hdamp_ge hm_nn hm_le
      (Real.sqrt_nonneg _) hk_sub_m
  set fVal : ℝ := (gridSymbol energy damp rVal kVec).re
  have hsym_props := eq_3_1_symbol energy damp rVal hdamp_pos hr_im_pos hfix kVec
  have hf_le : fVal ≤ 1 := by
    have habs_f : |fVal| ≤ 1 := le_trans (Complex.abs_re_le_norm _) hsym_props.2.2.2
    exact (abs_le.mp habs_f).2
  have hquad_raw := hsymQuad gridN energy damp rVal henergy hdamp_pos hdamp_lt_k2 hr_im_ge hr_norm_le
    hdamp_inv10_le kVec hk_le_k2_damp
  rw [← walk_one_sub_gridSymbol_re energy damp rVal hr_im_pos hfix kVec] at hquad_raw
  have hx_close : |(1 - fVal) / tauVal -
      (3 * σ energy / (2 * Real.pi * ρ energy ^ 2) * ‖xiVec‖ ^ 2 / alphaVal)| ≤ deltaTarget :=
    walk_xVal_sub_diffVal_le hbLow_pos hbHigh_pos hsigHigh_pos hboundXi_pos hα₀ hdelta_pos
      hconstP_eq hconstB_eq hconstC1_eq hconstC2_eq hconstA_pos hconstB_pos hconstC1_pos hconstC2_pos
      heps1_c1 heps2_eq hkappa_pos hkappa_constB hkappa_constC2 hg_pos heta_pos hdamp_pos hdamp_ge
      rfl htau_pos htau_lt hg_sq_div_damp halpha_ge hsig_nn hsig_le hrho_pos (hbim energy henergyU)
      hbIm_pos hbIm_le hr_im_pos hr_im_half hinv_cube (norm_nonneg xiVec) hxi_bound hm_sq
      hk_sq_sub_m_sq hk_sq_le hquad_raw
  have hdiff_nn : 0 ≤ 3 * σ energy / (2 * Real.pi * ρ energy ^ 2) * ‖xiVec‖ ^ 2 / alphaVal := by
    positivity
  have hmain_bound : |(1 - mTau (etaVal / damp) (gridSymbol energy damp rVal kVec).re) -
      1 / (1 + 3 * σ energy / (2 * Real.pi * ρ energy ^ 2) * ‖xiVec‖ ^ 2 / alphaVal)| ≤ ε := by
    have hstep := walk_one_sub_mTau_sub_inv_le tauVal fVal
      (3 * σ energy / (2 * Real.pi * ρ energy ^ 2) * ‖xiVec‖ ^ 2 / alphaVal)
      htau_pos htau_half hf_le hdiff_nn
    change |(1 - mTau tauVal fVal) -
      1 / (1 + 3 * σ energy / (2 * Real.pi * ρ energy ^ 2) * ‖xiVec‖ ^ 2 / alphaVal)| ≤ ε
    linarith only [hstep, hx_close, htau_eps, hdelta_eq]
  exact ⟨hmain_bound, hr_close_eps⟩

end AndersonDiffusion.Walk
