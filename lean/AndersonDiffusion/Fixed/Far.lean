-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Fixed.Tails
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The far tail of the true resolvent on the torus

For one potential, `fixed_far` bounds the mass of the squared resolvent at large distances by the
spectral weight of the sites that are neither active nor recovered, and by the second moment of the
active matrix. This is the far tail in the proof of Proposition 5.4, see (5.6).
-/

@[expose] public section

namespace AndersonDiffusion.Fixed

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {d L : ℕ}

/-- The sum of the squared entries over a set of pairs. -/
private noncomputable def far_selectedHsSq {index : Type*} [Fintype index]
    (selected : index → index → Prop) (operator : Matrix index index ℂ) : ℝ := by
  classical
  exact ∑ first, ∑ second,
    if selected first second then ‖operator first second‖ ^ 2 else 0

private def far_separated {dimension size : ℕ} [NeZero size]
    (radius : ℝ) (first second : Fin dimension → ZMod size) : Prop :=
  ∃ direction : Fin dimension,
    radius ≤ |((first direction - second direction).valMinAbs : ℝ)|

private lemma far_norm_add_sq_le (first second : ℂ) :
    ‖first + second‖ ^ 2 ≤ 2 * ‖first‖ ^ 2 + 2 * ‖second‖ ^ 2 := by
  have hproduct :
      0 ≤ (‖first‖ + ‖second‖ - ‖first + second‖) *
        (‖first‖ + ‖second‖ + ‖first + second‖) :=
    mul_nonneg (sub_nonneg.mpr (norm_add_le first second)) (by positivity)
  nlinarith [sq_nonneg (‖first‖ - ‖second‖)]

private lemma far_selectedHsSq_nonneg {index : Type*} [Fintype index]
    (selected : index → index → Prop) (operator : Matrix index index ℂ) :
    0 ≤ far_selectedHsSq selected operator := by
  classical
  unfold far_selectedHsSq
  apply Finset.sum_nonneg
  intro first _
  apply Finset.sum_nonneg
  intro second _
  by_cases hselected : selected first second
  · simp only [if_pos hselected]
    exact sq_nonneg _
  · simp only [if_neg hselected]
    exact le_rfl

private lemma far_selectedHsSq_le_hsSq {index : Type*} [Fintype index]
    (selected : index → index → Prop) (operator : Matrix index index ℂ) :
    far_selectedHsSq selected operator ≤ hsSq operator := by
  classical
  unfold far_selectedHsSq hsSq
  apply Finset.sum_le_sum
  intro first _
  apply Finset.sum_le_sum
  intro second _
  by_cases hselected : selected first second
  · simp only [if_pos hselected]
    exact le_rfl
  · simp only [if_neg hselected]
    exact sq_nonneg _

private lemma far_selectedHsSq_add_le {index : Type*} [Fintype index]
    (selected : index → index → Prop)
    (firstMatrix secondMatrix : Matrix index index ℂ) :
    far_selectedHsSq selected (firstMatrix + secondMatrix) ≤
      2 * far_selectedHsSq selected firstMatrix +
        2 * far_selectedHsSq selected secondMatrix := by
  classical
  unfold far_selectedHsSq
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro first _
  apply Finset.sum_le_sum
  intro second _
  by_cases hselected : selected first second
  · simp only [if_pos hselected]
    exact far_norm_add_sq_le (firstMatrix first second) (secondMatrix first second)
  · simp only [if_neg hselected, mul_zero, add_zero, le_refl]

private lemma far_selectedHsSq_smul {index : Type*} [Fintype index]
    (selected : index → index → Prop) (scalar : ℂ)
    (operator : Matrix index index ℂ) :
    far_selectedHsSq selected (scalar • operator) =
      ‖scalar‖ ^ 2 * far_selectedHsSq selected operator := by
  classical
  unfold far_selectedHsSq
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  change
    (if selected first second then ‖scalar • operator first second‖ ^ 2 else 0) =
      ‖scalar‖ ^ 2 *
        (if selected first second then ‖operator first second‖ ^ 2 else 0)
  by_cases hselected : selected first second
  · simp only [if_pos hselected, norm_smul, mul_pow]
  · simp only [if_neg hselected, mul_zero]

private lemma far_selectedHsSq_perturb {index : Type*} [Fintype index]
    (selected : index → index → Prop)
    (actual approximate : Matrix index index ℂ) :
    far_selectedHsSq selected actual ≤
      2 * hsSq (actual - approximate) +
        2 * far_selectedHsSq selected approximate := by
  have htriangle :=
    far_selectedHsSq_add_le selected (actual - approximate) approximate
  have hrestriction :=
    far_selectedHsSq_le_hsSq selected (actual - approximate)
  rw [sub_add_cancel] at htriangle
  linarith

private lemma far_selectedHsSq_two_perturb {index : Type*} [Fintype index]
    (selected : index → index → Prop)
    (actual compressed recovered : Matrix index index ℂ) :
    far_selectedHsSq selected actual ≤
      2 * hsSq (actual - compressed) +
        4 * hsSq (compressed - recovered) +
          4 * far_selectedHsSq selected recovered := by
  have hfirst := far_selectedHsSq_perturb selected actual compressed
  have hsecond := far_selectedHsSq_perturb selected compressed recovered
  linarith

/-- If `s G` is close to `C` and `C` is close to `𝒢` in the Hilbert--Schmidt norm, then the sum of
the squared entries of `G` over a set of pairs is bounded by the one of `𝒢` and the two errors. -/
private lemma far_selectedHsSq_transfer {index : Type*} [Fintype index]
    (selected : index → index → Prop)
    (actual compressed recovered : Matrix index index ℂ)
    (scale errorBound volume loss : ℝ) (hscale : 0 < scale)
    (hphysical :
      hsSq ((scale : ℂ) • actual - compressed) ≤ 2 * scale * loss)
    (hrecovery :
      hsSq (compressed - recovered) ≤ errorBound * scale ^ 2 * volume) :
    scale * far_selectedHsSq selected actual ≤
      4 * loss + 4 * errorBound * scale * volume +
        (4 / scale) * far_selectedHsSq selected recovered := by
  have hsplit :=
    far_selectedHsSq_two_perturb selected ((scale : ℂ) • actual) compressed recovered
  rw [far_selectedHsSq_smul] at hsplit
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsplit
  have hcomparison :
      scale ^ 2 * far_selectedHsSq selected actual ≤
        4 * scale * loss + 4 * errorBound * scale ^ 2 * volume +
          4 * far_selectedHsSq selected recovered := by
    nlinarith [hphysical, hrecovery]
  apply le_of_mul_le_mul_left _ hscale
  calc
    scale * (scale * far_selectedHsSq selected actual) =
        scale ^ 2 * far_selectedHsSq selected actual := by ring
    _ ≤ 4 * scale * loss + 4 * errorBound * scale ^ 2 * volume +
        4 * far_selectedHsSq selected recovered := hcomparison
    _ = scale * (4 * loss + 4 * errorBound * scale * volume +
        (4 / scale) * far_selectedHsSq selected recovered) := by
      field_simp [ne_of_gt hscale] <;> ring

private lemma far_hs_eq_hsSq {index : Type} [Fintype index]
    [DecidableEq index] (operator : Matrix index index ℂ) :
    IV.Compression.hs operator = hsSq operator := by
  unfold IV.Compression.hs hsSq
  rw [Finset.sum_comm]

private lemma far_hsSq_smul {index : Type*} [Fintype index]
    (scalar : ℂ) (operator : Matrix index index ℂ) :
    hsSq (scalar • operator) = ‖scalar‖ ^ 2 * hsSq operator := by
  simpa [far_selectedHsSq, hsSq] using
    (far_selectedHsSq_smul (fun _ _ : index => True) scalar operator)

private lemma far_cayley_real_smul {index : Type} [Fintype index]
    [DecidableEq index] (scale : ℝ) (operator : Matrix index index ℂ) :
    cayley Complex.I ((scale : ℂ) • operator) =
      (scale : ℂ) • IV.Compression.F scale operator := by
  simp only [cayley, IV.Compression.F, smul_smul, smul_mul_assoc,
    mul_comm Complex.I (scale : ℂ)]

private lemma far_torusMatrix_isHermitian
    {dimension size : ℕ} [NeZero size]
    (potential : (Fin dimension → ZMod size) → ℝ) :
    (torusMatrix potential).IsHermitian := by
  classical
  have hforward
      (first second : Fin dimension → ZMod size) (direction : Fin dimension) :
      (first = second + Pi.single direction 1) ↔
        second = first - Pi.single direction 1 := by
    constructor
    · intro hequal
      rw [hequal]
      simp
    · intro hequal
      rw [hequal]
      simp
  have hbackward
      (first second : Fin dimension → ZMod size) (direction : Fin dimension) :
      (first = second - Pi.single direction 1) ↔
        second = first + Pi.single direction 1 := by
    constructor
    · intro hequal
      rw [hequal]
      simp
    · intro hequal
      rw [hequal]
      simp
  apply Matrix.IsHermitian.ext
  intro first second
  simp only [torusMatrix, star_add, star_neg, star_sum]
  apply congrArg₂ (fun hopping diagonalEntry : ℂ => -hopping + diagonalEntry)
  · apply Finset.sum_congr rfl
    intro direction _
    simp [hforward first second direction, hbackward first second direction, add_comm]
  · by_cases hequal : first = second
    · subst second
      simp
    · simp [hequal, Ne.symm hequal]

/-- For `s > 0` and an invertible `H - E` there is a matrix that is close to `s G` up to the spectral weight
outside the kept sites, and close to `f_i(Lam B_A Lamᴴ)` up to the error of the approximation. The proof takes
`f_i` of the compression of `s (H - E)⁻¹`. -/
private theorem far_resolvent_recovery_comparison
    {dimension size : ℕ} [NeZero size]
    (potential : (Fin dimension → ZMod size) → ℝ)
    (hunit : IsUnit (torusMatrix potential))
    (activeSites keptSites : Finset (Fin dimension → ZMod size))
    (scale errorBound : ℝ) (hscale : 0 < scale)
    (recovery : Matrix (Fin dimension → ZMod size) activeSites ℂ)
    (happroximation :
      hsSq (siteMask keptSites * ((scale : ℂ) • (torusMatrix potential)⁻¹) *
          siteMask keptSites -
        recovery * activeInverse potential activeSites scale * recoveryᴴ) ≤
        errorBound * scale ^ 2 * (size : ℝ) ^ dimension) :
    ∃ compressed : Matrix (Fin dimension → ZMod size) (Fin dimension → ZMod size) ℂ,
      hsSq ((scale : ℂ) • torusGreen potential scale - compressed) ≤
          2 * scale * lossSum potential scale keptSites ∧
        hsSq (compressed -
          cayley Complex.I
            (recovery * activeInverse potential activeSites scale * recoveryᴴ)) ≤
          errorBound * scale ^ 2 * (size : ℝ) ^ dimension := by
  classical
  have htorus := far_torusMatrix_isHermitian potential
  have hmaskBridge : IV.Compression.mask keptSites = siteMask keptSites := by
    ext first second
    by_cases hequal : first = second
    · subst second
      by_cases hkept : first ∈ keptSites <;>
        simp [IV.Compression.mask, siteMask, hkept]
    · simp [IV.Compression.mask, siteMask, hequal, Ne.symm hequal]
  have hmask : (siteMask keptSites).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro first second
    by_cases hequal : first = second
    · subst second
      by_cases hkept : first ∈ keptSites <;> simp [siteMask, hkept]
    · simp [siteMask, hequal, Ne.symm hequal]
  have hscaled :
      ((scale : ℂ) • (torusMatrix potential)⁻¹).IsHermitian := by
    apply htorus.inv.smul
    change star (scale : ℂ) = (scale : ℂ)
    simp
  have hmasked :
      (siteMask keptSites * ((scale : ℂ) • (torusMatrix potential)⁻¹) *
        siteMask keptSites).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, hmask.eq, hscaled.eq,
      Matrix.mul_assoc]
  have hactive : (activeInverse potential activeSites scale).IsHermitian := by
    unfold activeInverse
    exact hscaled.submatrix Subtype.val
  have hrecovered :
      (recovery * activeInverse potential activeSites scale * recoveryᴴ).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hactive.eq, Matrix.mul_assoc]
  have hmaskScale :
      siteMask keptSites * ((scale : ℂ) • (torusMatrix potential)⁻¹) *
          siteMask keptSites =
        (scale : ℂ) •
          (siteMask keptSites * (torusMatrix potential)⁻¹ * siteMask keptSites) := by
    simp only [mul_smul_comm, smul_mul_assoc]
  have hphysicalRaw :=
    (IV.Compression.physical (torusMatrix potential) htorus hunit scale hscale keptSites
      (fun _ => 1) (by intro site; simp)).1
  have hphysical :
      scale * hsSq (torusGreen potential scale -
        IV.Compression.F scale
          (siteMask keptSites * (torusMatrix potential)⁻¹ * siteMask keptSites)) ≤
        2 * lossSum potential scale keptSites := by
    simpa only [hmaskBridge, far_hs_eq_hsSq, torusGreen, lossSum] using hphysicalRaw
  refine ⟨cayley Complex.I
    (siteMask keptSites * ((scale : ℂ) • (torusMatrix potential)⁻¹) *
      siteMask keptSites), ?_, ?_⟩
  · rw [hmaskScale, far_cayley_real_smul, ← smul_sub, far_hsSq_smul]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left hphysical hscale.le]
  · have hcontraction :
        hsSq (cayley Complex.I
            (siteMask keptSites * ((scale : ℂ) • (torusMatrix potential)⁻¹) *
              siteMask keptSites) -
          cayley Complex.I
            (recovery * activeInverse potential activeSites scale * recoveryᴴ)) ≤
          hsSq (siteMask keptSites * ((scale : ℂ) • (torusMatrix potential)⁻¹) *
              siteMask keptSites -
            recovery * activeInverse potential activeSites scale * recoveryᴴ) := by
      simpa using
        (eq_2_11 Complex.I (by simp)
          (siteMask keptSites * ((scale : ℂ) • (torusMatrix potential)⁻¹) *
            siteMask keptSites)
          (recovery * activeInverse potential activeSites scale * recoveryᴴ)
          hmasked hrecovered).1
    exact hcontraction.trans happroximation

/-- For `ρ > 0`, `ρ²` times the sum of the squared entries at distance at least `ρ` in some coordinate is at
most the sum of the second moments in the coordinates. -/
private lemma far_radius_sq_mul_selected_le_moment
    {dimension size : ℕ} [NeZero size]
    (operator : Matrix (Fin dimension → ZMod size) (Fin dimension → ZMod size) ℂ)
    (radius : ℝ) (hradius : 0 < radius) :
    radius ^ 2 * far_selectedHsSq (far_separated radius) operator ≤
      ∑ direction : Fin dimension,
        ∑ first : Fin dimension → ZMod size, ∑ second : Fin dimension → ZMod size,
          ((first direction - second direction).valMinAbs : ℝ) ^ 2 *
            ‖operator first second‖ ^ 2 := by
  classical
  unfold far_selectedHsSq
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑ first : Fin dimension → ZMod size,
        ∑ second : Fin dimension → ZMod size, ∑ direction : Fin dimension,
          ((first direction - second direction).valMinAbs : ℝ) ^ 2 *
            ‖operator first second‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro first _
      apply Finset.sum_le_sum
      intro second _
      by_cases hseparated : far_separated radius first second
      · rw [if_pos hseparated]
        obtain ⟨direction, hdistance⟩ := hseparated
        have hproduct :
            0 ≤ (|((first direction - second direction).valMinAbs : ℝ)| - radius) *
              (|((first direction - second direction).valMinAbs : ℝ)| + radius) :=
          mul_nonneg (sub_nonneg.mpr hdistance) (by positivity)
        have hsquare :
            radius ^ 2 ≤ ((first direction - second direction).valMinAbs : ℝ) ^ 2 := by
          nlinarith [sq_abs ((first direction - second direction).valMinAbs : ℝ)]
        calc
          radius ^ 2 * ‖operator first second‖ ^ 2 ≤
              ((first direction - second direction).valMinAbs : ℝ) ^ 2 *
                ‖operator first second‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
          _ ≤ ∑ direction : Fin dimension,
              ((first direction - second direction).valMinAbs : ℝ) ^ 2 *
                ‖operator first second‖ ^ 2 :=
            Finset.single_le_sum
              (fun (otherDirection : Fin dimension) _ =>
                mul_nonneg
                  (sq_nonneg
                    ((first otherDirection - second otherDirection).valMinAbs : ℝ))
                  (sq_nonneg ‖operator first second‖))
              (Finset.mem_univ direction)
      · rw [if_neg hseparated, mul_zero]
        exact Finset.sum_nonneg
          (fun direction _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = ∑ first : Fin dimension → ZMod size, ∑ direction : Fin dimension,
        ∑ second : Fin dimension → ZMod size,
          ((first direction - second direction).valMinAbs : ℝ) ^ 2 *
            ‖operator first second‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro first _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

/-- Entrywise form of the Hilbert--Schmidt norm of a diagonal commutator. -/
private lemma far_hsSq_diagonal_commutator
    {index : Type*} [Fintype index] [DecidableEq index]
    (phase : index → ℂ) (operator : Matrix index index ℂ) :
    hsSq (diagonal phase * operator - operator * diagonal phase) =
      ∑ first, ∑ second,
        ‖phase first - phase second‖ ^ 2 * ‖operator first second‖ ^ 2 := by
  have hentry (first second : index) :
      (diagonal phase * operator - operator * diagonal phase) first second =
        (phase first - phase second) * operator first second := by
    change (diagonal phase * operator) first second -
      (operator * diagonal phase) first second = _
    simp only [diagonal_mul, mul_diagonal]
    ring
  unfold hsSq
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  rw [hentry, norm_mul, mul_pow]

/-- The phase `exp(2πi x/L)` of a residue. -/
private noncomputable def far_phase {size : ℕ} (residue : ZMod size) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (residue.val : ℂ) / size)

private lemma far_phase_norm {size : ℕ} (residue : ZMod size) : ‖far_phase residue‖ = 1 := by
  rw [far_phase, show (2 * Real.pi * Complex.I * (residue.val : ℂ) / size : ℂ) =
    ((2 * Real.pi * residue.val / size : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The distance of two phases, with the centered representative of the difference. -/
private lemma far_phase_dist {size : ℕ} [NeZero size] (first second : ZMod size) :
    ‖far_phase first - far_phase second‖ = 2 * |Real.sin (Real.pi * ((first - second).valMinAbs : ℝ) / size)| := by
  have hSize : (size : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne size
  have hDvd : (size : ℤ) ∣ (first.val : ℤ) - second.val - (first - second).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp
  obtain ⟨wrap, hWrap⟩ := hDvd
  have hFirst : (first.val : ℂ) = second.val + ((first - second).valMinAbs : ℂ) + size * wrap := by
    have : (first.val : ℤ) = second.val + (first - second).valMinAbs + size * wrap := by linarith
    exact_mod_cast this
  have hFactor : far_phase first = far_phase second *
      Complex.exp (((2 * Real.pi * ((first - second).valMinAbs : ℝ) / size : ℝ) : ℂ) * Complex.I) := by
    rw [far_phase, far_phase, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨wrap, ?_⟩
    rw [hFirst]
    push_cast
    field_simp
  rw [hFactor, show far_phase second * Complex.exp (((2 * Real.pi * ((first - second).valMinAbs : ℝ) / size : ℝ) : ℂ) * Complex.I) -
      far_phase second = far_phase second *
        (Complex.exp (((2 * Real.pi * ((first - second).valMinAbs : ℝ) / size : ℝ) : ℂ) * Complex.I) - 1) by ring,
    norm_mul, far_phase_norm, one_mul]
  rw [mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  congr 3
  ring

private lemma far_phase_dist_le {size : ℕ} [NeZero size] (first second : ZMod size) :
    ‖far_phase first - far_phase second‖ ≤ 2 * Real.pi / size * |((first - second).valMinAbs : ℝ)| := by
  rw [far_phase_dist]
  have hSize : (0 : ℝ) < size := by exact_mod_cast NeZero.pos size
  have hSine := Real.abs_sin_le_abs (x := Real.pi * ((first - second).valMinAbs : ℝ) / size)
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hSize] at hSine
  calc _ ≤ 2 * (Real.pi * |((first - second).valMinAbs : ℝ)| / size) := mul_le_mul_of_nonneg_left hSine (by norm_num)
    _ = _ := by ring

private lemma far_phase_dist_ge {size : ℕ} [NeZero size] (first second : ZMod size) :
    4 / size * |((first - second).valMinAbs : ℝ)| ≤ ‖far_phase first - far_phase second‖ := by
  rw [far_phase_dist]
  have hSize : (0 : ℝ) < size := by exact_mod_cast NeZero.pos size
  set shift : ℝ := ((first - second).valMinAbs : ℝ) with hShift
  have hHalf : |shift| ≤ size / 2 := by
    have h1 := ZMod.natAbs_valMinAbs_le (first - second)
    have h2 : 2 * ((first - second).valMinAbs.natAbs) ≤ size := by omega
    have h3 : |shift| = ((first - second).valMinAbs.natAbs : ℝ) := by
      rw [hShift, Nat.cast_natAbs, Int.cast_abs]
    rw [h3, le_div_iff₀ (by norm_num)]
    have : ((2 * (first - second).valMinAbs.natAbs : ℕ) : ℝ) ≤ size := by exact_mod_cast h2
    push_cast at this
    linarith
  have hAngle : |Real.pi * shift / size| = Real.pi * |shift| / size := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hSize]
  have hSmall : Real.pi * |shift| / size ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hSize (by norm_num)]
    nlinarith [Real.pi_pos]
  have hJordan := Real.mul_le_sin (x := Real.pi * |shift| / size) (by positivity) hSmall
  have hSine : |Real.sin (Real.pi * shift / size)| = Real.sin (Real.pi * |shift| / size) := by
    rw [← hAngle, Real.abs_sin_eq_sin_abs_of_abs_le_pi]
    rw [hAngle]
    linarith [Real.pi_pos]
  rw [hSine]
  calc 4 / size * |shift| = 2 * (2 / Real.pi * (Real.pi * |shift| / size)) := by
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hJordan (by norm_num)

open Classical in
/-- The number of sites within a given distance. -/
private lemma far_within_card {dimension size : ℕ} [NeZero size] (radius : ℕ) (site : Fin dimension → ZMod size) :
    (Finset.univ.filter fun target : Fin dimension → ZMod size => within radius site target).card ≤ (2 * radius + 1) ^ dimension ∧
      (Finset.univ.filter fun source : Fin dimension → ZMod size => within radius source site).card ≤ (2 * radius + 1) ^ dimension := by
  classical
  let shifts := Fintype.piFinset fun _ : Fin dimension => Finset.Icc (-(radius : ℤ)) radius
  have hCard : shifts.card = (2 * radius + 1) ^ dimension := by
    rw [Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  have hMember (shift : Fin dimension → ℤ) (hShift : ∑ coordinate, |shift coordinate| ≤ (radius : ℤ)) : shift ∈ shifts := by
    refine Fintype.mem_piFinset.2 fun coordinate => Finset.mem_Icc.2 ?_
    have h1 : |shift coordinate| ≤ ∑ other, |shift other| :=
      Finset.single_le_sum (f := fun other => |shift other|) (fun other _ => abs_nonneg _) (Finset.mem_univ coordinate)
    exact abs_le.1 (h1.trans hShift)
  constructor
  · rw [← hCard]
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := shifts)
      (f := fun shift => site + fun coordinate => ((shift coordinate : ℤ) : ZMod size)))
    intro target hTarget
    obtain ⟨shift, hShift, rfl⟩ := (Finset.mem_filter.1 hTarget).2
    exact Finset.mem_image.2 ⟨shift, hMember shift (by exact_mod_cast hShift), rfl⟩
  · rw [← hCard]
    refine (Finset.card_le_card ?_).trans (Finset.card_image_le (s := shifts)
      (f := fun shift => site - fun coordinate => ((shift coordinate : ℤ) : ZMod size)))
    intro source hSource
    obtain ⟨shift, hShift, hEqual⟩ := (Finset.mem_filter.1 hSource).2
    refine Finset.mem_image.2 ⟨shift, hMember shift (by exact_mod_cast hShift), ?_⟩
    rw [hEqual, add_sub_cancel_right]

/-- Schur's test for a rectangular matrix. -/
private lemma far_schur_test {rows columns : Type} [Fintype rows] [Fintype columns] [DecidableEq rows] [DecidableEq columns]
    (operator : Matrix rows columns ℂ) (bound : ℝ) (hBound : 0 ≤ bound)
    (hRow : ∀ row, ∑ column, ‖operator row column‖ ≤ bound) (hColumn : ∀ column, ∑ row, ‖operator row column‖ ≤ bound) :
    ‖operator‖ ≤ bound := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hBound fun vector => ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg hBound (norm_nonneg _))
  have hEntry (row : rows) : ‖(operator *ᵥ vector.ofLp) row‖ ^ 2 ≤ bound * ∑ column, ‖operator row column‖ * ‖vector.ofLp column‖ ^ 2 := by
    have h1 : ‖(operator *ᵥ vector.ofLp) row‖ ≤ ∑ column, √‖operator row column‖ * (√‖operator row column‖ * ‖vector.ofLp column‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun column _ => ?_)
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun column => √‖operator row column‖)
      (fun column => √‖operator row column‖ * ‖vector.ofLp column‖)
    simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans
      (mul_le_mul_of_nonneg_right (hRow row) (Finset.sum_nonneg fun _ _ => by positivity)))
  calc ‖_‖ ^ 2 = ∑ row, ‖(operator *ᵥ vector.ofLp) row‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        rfl
    _ ≤ ∑ row, bound * ∑ column, ‖operator row column‖ * ‖vector.ofLp column‖ ^ 2 := Finset.sum_le_sum fun row _ => hEntry row
    _ = bound * ∑ column, (∑ row, ‖operator row column‖) * ‖vector.ofLp column‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ bound * ∑ column, bound * ‖vector.ofLp column‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun column _ => mul_le_mul_of_nonneg_right (hColumn column) (sq_nonneg _)) hBound
    _ = (bound * ‖vector‖) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow, EuclideanSpace.norm_sq_eq]
        ring

private lemma far_entry_le_norm {rows columns : Type} [Fintype rows] [Fintype columns] [DecidableEq rows] [DecidableEq columns]
    (operator : Matrix rows columns ℂ) (row : rows) (column : columns) : ‖operator row column‖ ≤ ‖operator‖ := by
  have h1 := operator.l2_opNorm_mulVec (EuclideanSpace.single column (1 : ℂ))
  have h2 : ‖EuclideanSpace.single column (1 : ℂ)‖ = 1 := by simp
  rw [h2, mul_one] at h1
  refine le_trans ?_ h1
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ row)
  congr 1
  simp

/-- A matrix of finite range with bounded entries has a norm that does not depend on the size of the torus. -/
private lemma far_band_norm {dimension size : ℕ} [NeZero size] (activeSites : Finset (Fin dimension → ZMod size))
    (operator : Matrix (Fin dimension → ZMod size) activeSites ℂ) (radius : ℕ) (entry : ℝ) (hEntry : 0 ≤ entry)
    (hBound : ∀ site active, ‖operator site active‖ ≤ entry)
    (hLocal : ∀ (site : Fin dimension → ZMod size) (active : activeSites), operator site active ≠ 0 → within radius site active) :
    ‖operator‖ ≤ (2 * radius + 1 : ℝ) ^ dimension * entry := by
  classical
  refine far_schur_test operator _ (by positivity) (fun site => ?_) fun active => ?_
  · calc ∑ active, ‖operator site active‖ = ∑ active ∈ Finset.univ.filter (fun active : activeSites => within radius site active),
          ‖operator site active‖ := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun active _ hOutside => ?_).symm
          rw [norm_eq_zero]
          by_contra hNonzero
          exact hOutside (Finset.mem_filter.2 ⟨Finset.mem_univ _, hLocal site active hNonzero⟩)
      _ ≤ ∑ _active ∈ Finset.univ.filter (fun active : activeSites => within radius site active), entry :=
          Finset.sum_le_sum fun active _ => hBound site active
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hEntry
          have hCard : (Finset.univ.filter fun active : activeSites => within radius site active).card ≤ (2 * radius + 1) ^ dimension := by
            refine le_trans ?_ (far_within_card radius site).1
            rw [← Finset.card_map (Function.Embedding.subtype _)]
            refine Finset.card_le_card fun target hTarget => ?_
            obtain ⟨active, hActive, rfl⟩ := Finset.mem_map.1 hTarget
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hActive).2⟩
          exact_mod_cast hCard
  · calc ∑ site, ‖operator site active‖ = ∑ site ∈ Finset.univ.filter (fun site => within radius site active.1),
          ‖operator site active‖ := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun site _ hOutside => ?_).symm
          rw [norm_eq_zero]
          by_contra hNonzero
          exact hOutside (Finset.mem_filter.2 ⟨Finset.mem_univ _, hLocal site active hNonzero⟩)
      _ ≤ ∑ _site ∈ Finset.univ.filter (fun site => within radius site active.1), entry :=
          Finset.sum_le_sum fun site _ => hBound site active
      _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (far_within_card radius active.1).2) hEntry

private lemma far_within_phase {dimension size : ℕ} [NeZero size] {radius : ℕ} {source target : Fin dimension → ZMod size}
    (hReach : within radius source target) (direction : Fin dimension) :
    ‖far_phase (source direction) - far_phase (target direction)‖ ≤ 2 * Real.pi / size * radius := by
  refine (far_phase_dist_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  obtain ⟨shift, hShift, rfl⟩ := hReach
  have hSingle : |shift direction| ≤ ∑ other, |shift other| :=
    Finset.single_le_sum (f := fun other => |shift other|) (fun other _ => abs_nonneg _) (Finset.mem_univ direction)
  have hMinimal := ZMod.natAbs_min_of_le_div_two size
    (source direction - (source + fun coordinate => ((shift coordinate : ℤ) : ZMod size)) direction).valMinAbs (-shift direction)
    (by rw [ZMod.coe_valMinAbs]; simp) (ZMod.natAbs_valMinAbs_le _)
  have hInt : |(source direction - (source + fun coordinate => ((shift coordinate : ℤ) : ZMod size)) direction).valMinAbs| ≤ (radius : ℤ) := by
    refine le_trans ?_ (hSingle.trans (by exact_mod_cast hShift))
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, ← Int.natAbs_neg (shift direction)]
    exact_mod_cast hMinimal
  exact_mod_cast hInt

private lemma far_commutator_hsSq {index : Type} [Fintype index] [DecidableEq index] (phase : index → ℂ) (operator : Matrix index index ℂ) :
    hsSq (diagonal phase * operator - operator * diagonal phase) = ∑ first, ∑ second, ‖phase first - phase second‖ ^ 2 * ‖operator first second‖ ^ 2 := by
  unfold hsSq
  refine Finset.sum_congr rfl fun first _ => Finset.sum_congr rfl fun second _ => ?_
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (operator first second), ← sub_mul, norm_mul, mul_pow]

/-- The second moment of `f_i(Lam B Lamᴴ)` in one direction is bounded by the one of the damped
matrix and by its Hilbert--Schmidt norm. -/
private theorem far_recovered_direction_moment
    (dimension : ℕ) (lower upper recoveryBound : ℝ)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hrecoveryBound : 1 ≤ recoveryBound) (localityRadius : ℕ) :
    ∃ momentBound : ℝ, 0 < momentBound ∧
      ∀ (size : ℕ) [NeZero size], 3 ≤ size →
      ∀ (activeSites : Finset (Fin dimension → ZMod size))
        (activeBase : Matrix activeSites activeSites ℂ)
        (damping : activeSites → ℂ)
        (recovery : Matrix (Fin dimension → ZMod size) activeSites ℂ),
      activeBase.IsHermitian →
      (∀ active, lower ≤ (damping active).im ∧ ‖damping active‖ ≤ upper) →
      (recoveryᴴ * recovery - 1).PosSemidef →
      ‖recovery‖ ≤ recoveryBound →
      (∀ (site : Fin dimension → ZMod size) (active : activeSites),
        recovery site active ≠ 0 → within localityRadius site active) →
      ∀ direction : Fin dimension,
      let dampedMatrix := activeBase * (1 - diagonal damping * activeBase)⁻¹
      let recoveredMatrix := cayley Complex.I (recovery * activeBase * recoveryᴴ)
      (∑ first : Fin dimension → ZMod size, ∑ second : Fin dimension → ZMod size,
        ((first direction - second direction).valMinAbs : ℝ) ^ 2 *
          ‖recoveredMatrix first second‖ ^ 2) ≤
        momentBound *
          ((∑ first : activeSites, ∑ second : activeSites,
            ((first.1 direction - second.1 direction).valMinAbs : ℝ) ^ 2 *
              ‖dampedMatrix first second‖ ^ 2) + hsSq dampedMatrix) := by
  classical
  obtain ⟨transport, hTransport, hCommutator⟩ := damping_commutator lower upper recoveryBound hlower hrecoveryBound
  set width : ℝ := (2 * localityRadius + 1 : ℝ) ^ dimension * (2 * Real.pi * localityRadius * recoveryBound) with hWidth
  have hRecoveryPositive : 0 < recoveryBound := lt_of_lt_of_le zero_lt_one hrecoveryBound
  have hWidthNonneg : 0 ≤ width := by positivity
  refine ⟨transport * (4 * Real.pi ^ 2 + width ^ 2) / 16, by positivity, ?_⟩
  intro size sizeNeZero hSize activeSites activeBase damping recovery hHermitian hDamping hPositive hNorm hLocal direction
  intro dampedMatrix recoveredMatrix
  have hSizePos : (0 : ℝ) < size := by exact_mod_cast NeZero.pos size
  have hEntry (site : Fin dimension → ZMod size) (active : activeSites) :
      ‖far_phase (site direction) - far_phase (active.1 direction)‖ * ‖recovery site active‖ ≤
        2 * Real.pi / size * localityRadius * recoveryBound := by
    by_cases hZero : recovery site active = 0
    · rw [hZero, norm_zero, mul_zero]
      positivity
    · exact mul_le_mul (far_within_phase (hLocal site active hZero) direction)
        ((far_entry_le_norm recovery site active).trans hNorm) (norm_nonneg _) (by positivity)
  have hWidthSize : (2 * localityRadius + 1 : ℝ) ^ dimension * (2 * Real.pi / size * localityRadius * recoveryBound) = width / size := by
    rw [hWidth]
    ring
  have hFirst : ‖diagonal (fun site : Fin dimension → ZMod size => far_phase (site direction)) * recovery -
      recovery * diagonal (fun active : activeSites => far_phase (active.1 direction))‖ ≤ width / size := by
    rw [← hWidthSize]
    refine far_band_norm activeSites _ localityRadius _ (by positivity) (fun site active => ?_) fun site active hNonzero => ?_
    · rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (recovery site active), ← sub_mul, norm_mul]
      exact hEntry site active
    · refine hLocal site active fun hZero => hNonzero ?_
      rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, hZero, mul_zero, zero_mul, sub_zero]
  have hSecond : ‖diagonal (fun active : activeSites => far_phase (active.1 direction)) * recoveryᴴ -
      recoveryᴴ * diagonal (fun site : Fin dimension → ZMod size => far_phase (site direction))‖ ≤ width / size := by
    rw [← Matrix.l2_opNorm_conjTranspose, ← hWidthSize]
    refine far_band_norm activeSites _ localityRadius _ (by positivity) (fun site active => ?_) fun site active hNonzero => ?_
    · rw [conjTranspose_apply, norm_star, Matrix.sub_apply, diagonal_mul, mul_diagonal, conjTranspose_apply, mul_comm (star _),
        ← sub_mul, norm_mul, norm_star, norm_sub_rev]
      exact hEntry site active
    · refine hLocal site active fun hZero => hNonzero ?_
      rw [conjTranspose_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, conjTranspose_apply, hZero, star_zero, mul_zero, zero_mul,
        sub_zero, star_zero]
  have hMain := hCommutator (Fin dimension → ZMod size) activeSites activeBase damping recovery
    (fun site => far_phase (site direction)) (fun active => far_phase (active.1 direction)) (width / size) hHermitian
    (fun active => (hDamping active).1) (fun active => (hDamping active).2) hPositive hNorm
    (fun site => (far_phase_norm _).le) (fun active => (far_phase_norm _).le) hFirst hSecond
  change hsSq (diagonal _ * recoveredMatrix - recoveredMatrix * diagonal _) ≤
    transport * (hsSq (diagonal _ * dampedMatrix - dampedMatrix * diagonal _) + (width / size) ^ 2 * hsSq dampedMatrix) at hMain
  rw [far_commutator_hsSq, far_commutator_hsSq] at hMain
  have hLower : 16 / (size : ℝ) ^ 2 * (∑ first : Fin dimension → ZMod size, ∑ second : Fin dimension → ZMod size,
      ((first direction - second direction).valMinAbs : ℝ) ^ 2 * ‖recoveredMatrix first second‖ ^ 2) ≤
      ∑ first : Fin dimension → ZMod size, ∑ second : Fin dimension → ZMod size,
        ‖far_phase (first direction) - far_phase (second direction)‖ ^ 2 * ‖recoveredMatrix first second‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun first _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun second _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) (far_phase_dist_ge (first direction) (second direction)) 2)
    rw [mul_pow, sq_abs, div_pow]
    norm_num
  have hUpper : (∑ first : activeSites, ∑ second : activeSites,
        ‖far_phase (first.1 direction) - far_phase (second.1 direction)‖ ^ 2 * ‖dampedMatrix first second‖ ^ 2) ≤
      4 * Real.pi ^ 2 / (size : ℝ) ^ 2 * ∑ first : activeSites, ∑ second : activeSites,
        ((first.1 direction - second.1 direction).valMinAbs : ℝ) ^ 2 * ‖dampedMatrix first second‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun first _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun second _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) (far_phase_dist_le (first.1 direction) (second.1 direction)) 2).trans (le_of_eq ?_)
    rw [mul_pow, sq_abs, div_pow, mul_pow]
    norm_num
  set recoveredMoment := ∑ first : Fin dimension → ZMod size, ∑ second : Fin dimension → ZMod size,
      ((first direction - second direction).valMinAbs : ℝ) ^ 2 * ‖recoveredMatrix first second‖ ^ 2
  set activeMoment := ∑ first : activeSites, ∑ second : activeSites,
        ((first.1 direction - second.1 direction).valMinAbs : ℝ) ^ 2 * ‖dampedMatrix first second‖ ^ 2 with hActiveMoment
  have hActiveNonneg : 0 ≤ activeMoment := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hMassNonneg : 0 ≤ hsSq dampedMatrix := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCombined : 16 / (size : ℝ) ^ 2 * recoveredMoment ≤
      transport * (4 * Real.pi ^ 2 / (size : ℝ) ^ 2 * activeMoment + (width / size) ^ 2 * hsSq dampedMatrix) :=
    hLower.trans (hMain.trans (mul_le_mul_of_nonneg_left (add_le_add_left hUpper _) hTransport.le))
  have hCleared : 16 * recoveredMoment ≤ transport * (4 * Real.pi ^ 2 * activeMoment + width ^ 2 * hsSq dampedMatrix) := by
    have hSquare : (0 : ℝ) < (size : ℝ) ^ 2 := by positivity
    have hScaled := mul_le_mul_of_nonneg_left hCombined hSquare.le
    calc 16 * recoveredMoment = (size : ℝ) ^ 2 * (16 / (size : ℝ) ^ 2 * recoveredMoment) := by field_simp
      _ ≤ _ := hScaled
      _ = _ := by field_simp
  have hSpread : transport * (4 * Real.pi ^ 2 * activeMoment + width ^ 2 * hsSq dampedMatrix) ≤
      transport * ((4 * Real.pi ^ 2 + width ^ 2) * (activeMoment + hsSq dampedMatrix)) := by
    refine mul_le_mul_of_nonneg_left ?_ hTransport.le
    nlinarith [mul_nonneg (sq_nonneg width) hActiveNonneg, mul_nonneg (sq_nonneg Real.pi) hMassNonneg]
  linarith

/-- The far tail of `f_i(Lam B_A Lamᴴ)` for every bounded matrix `Lam` of finite range with
`Lamᴴ Lam ≥ 1`. -/
private theorem far_recovered_estimate
    (dimension : ℕ) (lower upper recoveryBound : ℝ)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hrecoveryBound : 1 ≤ recoveryBound) (localityRadius : ℕ) :
    ∃ tailBound : ℝ, 0 < tailBound ∧
      ∀ (size : ℕ) [NeZero size], 3 ≤ size →
      ∀ (potential : (Fin dimension → ZMod size) → ℝ),
      IsUnit (torusMatrix potential) →
      ∀ (activeSites : Finset (Fin dimension → ZMod size))
        (damping : (Fin dimension → ZMod size) → ℂ)
        (recovery : Matrix (Fin dimension → ZMod size) activeSites ℂ),
      (∀ site ∈ activeSites, lower ≤ (damping site).im ∧ ‖damping site‖ ≤ upper) →
      (recoveryᴴ * recovery - 1).PosSemidef →
      ‖recovery‖ ≤ recoveryBound →
      (∀ (site : Fin dimension → ZMod size) (active : activeSites),
        recovery site active ≠ 0 → within localityRadius site active) →
      ∀ scale : ℝ, 0 < scale →
      hsSq (activeMatrix potential activeSites damping scale) ≤
        upper * scale * (size : ℝ) ^ dimension →
      ∀ radius : ℝ, 0 < radius →
      far_selectedHsSq (far_separated radius)
          (cayley Complex.I
            (recovery * activeInverse potential activeSites scale * recoveryᴴ)) ≤
        tailBound / radius ^ 2 *
          ((∑ direction : Fin dimension, ∑ first : activeSites, ∑ second : activeSites,
            ((first.1 direction - second.1 direction).valMinAbs : ℝ) ^ 2 *
              ‖activeMatrix potential activeSites damping scale first second‖ ^ 2) +
            scale * (size : ℝ) ^ dimension) := by
  classical
  obtain ⟨momentConstant, hmomentConstant, hmomentEstimate⟩ :=
    far_recovered_direction_moment dimension lower upper recoveryBound
      hlower hupper hrecoveryBound localityRadius
  have hupperPositive : 0 < upper := lt_of_lt_of_le hlower hupper
  refine ⟨momentConstant * (1 + (dimension : ℝ) * upper), by positivity, ?_⟩
  intro size size_ne hsize potential hunit activeSites damping recovery
    hdamping hpositive hnorm hlocal scale hscale hactiveSize radius hradius
  have hscaled :
      ((scale : ℂ) • (torusMatrix potential)⁻¹).IsHermitian := by
    apply (far_torusMatrix_isHermitian potential).inv.smul
    change star (scale : ℂ) = (scale : ℂ)
    simp
  have hactiveHermitian : (activeInverse potential activeSites scale).IsHermitian := by
    unfold activeInverse
    exact hscaled.submatrix Subtype.val
  let dampedMatrix := activeMatrix potential activeSites damping scale
  let recoveredMatrix :=
    cayley Complex.I (recovery * activeInverse potential activeSites scale * recoveryᴴ)
  let activeMoment : ℝ :=
    ∑ direction : Fin dimension, ∑ first : activeSites, ∑ second : activeSites,
      ((first.1 direction - second.1 direction).valMinAbs : ℝ) ^ 2 *
        ‖dampedMatrix first second‖ ^ 2
  have hdirectional (direction : Fin dimension) :
      (∑ first : Fin dimension → ZMod size, ∑ second : Fin dimension → ZMod size,
        ((first direction - second direction).valMinAbs : ℝ) ^ 2 *
          ‖recoveredMatrix first second‖ ^ 2) ≤
        momentConstant *
          ((∑ first : activeSites, ∑ second : activeSites,
            ((first.1 direction - second.1 direction).valMinAbs : ℝ) ^ 2 *
              ‖dampedMatrix first second‖ ^ 2) + hsSq dampedMatrix) := by
    exact hmomentEstimate size hsize activeSites
      (activeInverse potential activeSites scale)
      (fun active : activeSites => damping active) recovery hactiveHermitian
      (fun active => hdamping active active.property) hpositive hnorm hlocal direction
  have hsum :
      (∑ direction : Fin dimension,
        ∑ first : Fin dimension → ZMod size, ∑ second : Fin dimension → ZMod size,
          ((first direction - second direction).valMinAbs : ℝ) ^ 2 *
            ‖recoveredMatrix first second‖ ^ 2) ≤
        momentConstant * (activeMoment + (dimension : ℝ) * hsSq dampedMatrix) := by
    calc
      _ ≤ ∑ direction : Fin dimension,
          momentConstant *
            ((∑ first : activeSites, ∑ second : activeSites,
              ((first.1 direction - second.1 direction).valMinAbs : ℝ) ^ 2 *
                ‖dampedMatrix first second‖ ^ 2) + hsSq dampedMatrix) := by
        apply Finset.sum_le_sum
        intro direction _
        exact hdirectional direction
      _ = momentConstant *
          (∑ direction : Fin dimension,
            ((∑ first : activeSites, ∑ second : activeSites,
              ((first.1 direction - second.1 direction).valMinAbs : ℝ) ^ 2 *
                ‖dampedMatrix first second‖ ^ 2) + hsSq dampedMatrix)) := by
        rw [Finset.mul_sum]
      _ = momentConstant * (activeMoment + (dimension : ℝ) * hsSq dampedMatrix) := by
        simp only [activeMoment, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmomentNonneg : 0 ≤ activeMoment := by
    dsimp only [activeMoment]
    apply Finset.sum_nonneg
    intro direction _
    apply Finset.sum_nonneg
    intro first _
    apply Finset.sum_nonneg
    intro second _
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hactiveBound :
      (dimension : ℝ) * hsSq dampedMatrix ≤
        ((dimension : ℝ) * upper) * (scale * (size : ℝ) ^ dimension) := by
    calc
      _ ≤ (dimension : ℝ) * (upper * scale * (size : ℝ) ^ dimension) :=
        mul_le_mul_of_nonneg_left hactiveSize (by positivity)
      _ = _ := by ring
  have hextraMoment :
      0 ≤ momentConstant * ((dimension : ℝ) * upper) * activeMoment := by
    positivity
  have hextraVolume :
      0 ≤ momentConstant * (scale * (size : ℝ) ^ dimension) := by
    positivity
  have hright :
      momentConstant * (activeMoment + (dimension : ℝ) * hsSq dampedMatrix) ≤
        (momentConstant * (1 + (dimension : ℝ) * upper)) *
          (activeMoment + scale * (size : ℝ) ^ dimension) := by
    have hscaledBound :=
      mul_le_mul_of_nonneg_left hactiveBound hmomentConstant.le
    nlinarith only [hscaledBound, hextraMoment, hextraVolume]
  apply le_of_mul_le_mul_left _ (show 0 < radius ^ 2 by positivity)
  calc
    radius ^ 2 * far_selectedHsSq (far_separated radius) recoveredMatrix ≤
        (momentConstant * (1 + (dimension : ℝ) * upper)) *
          (activeMoment + scale * (size : ℝ) ^ dimension) :=
      (far_radius_sq_mul_selected_le_moment recoveredMatrix radius hradius).trans
        (hsum.trans hright)
    _ = radius ^ 2 *
        ((momentConstant * (1 + (dimension : ℝ) * upper)) / radius ^ 2 *
          (activeMoment + scale * (size : ℝ) ^ dimension)) := by
      field_simp [ne_of_gt hradius] <;> ring

/-- The far tail of the true resolvent at the height `s`: the mass at distance at least `ρ` in some
coordinate, for one potential. -/
theorem fixed_far (d : ℕ) (j₀ : Fin d) (M p P : ℝ) (hM : 1 ≤ M) (hp : 0 < p) (hP : p ≤ P) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ (v : (Fin d → ZMod L) → ℝ), (∀ x, |v x| ≤ M) →
      IsUnit (torusMatrix v) → ∀ (A K : Finset (Fin d → ZMod L)) (rank : (Fin d → ZMod L) → ℕ),
      Recoverable j₀ n A K rank → ∀ r : (Fin d → ZMod L) → ℂ, (∀ i ∈ A, p ≤ (r i).im ∧ ‖r i‖ ≤ P) →
      ∀ s : ℝ, 0 < s → s ≤ 1 → hsSq (activeMatrix v A r s) ≤ P * s * (L : ℝ) ^ d → ∀ ρ : ℝ, 0 < ρ →
      s * ∑ x, ∑ y, (if ∃ l, ρ ≤ |((x l - y l).valMinAbs : ℝ)| then ‖torusGreen v s x y‖ ^ 2 else 0) ≤
        4 * lossSum v s (A ∪ K) + C * s * (L : ℝ) ^ d +
          C / ρ ^ 2 * ((L : ℝ) ^ d + s⁻¹ * ∑ l : Fin d, ∑ i : A, ∑ j : A,
            ((i.1 l - j.1 l).valMinAbs : ℝ) ^ 2 * ‖activeMatrix v A r s i j‖ ^ 2) := by
  classical
  obtain ⟨recoveryConstant, hrecoveryConstant, hrecovery⟩ :=
    recovery_approx d j₀ M hM n
  obtain ⟨tailConstant, htailConstant, htailEstimate⟩ :=
    far_recovered_estimate d p P recoveryConstant hp hP hrecoveryConstant (2 * n + 2)
  refine ⟨4 * recoveryConstant + 4 * tailConstant, by positivity, ?_⟩
  intro size size_ne hsize potential hpotential hunit activeSites keptSites ranks hrecoverable
    damping hdamping scale hscale hscaleOne hactiveSize radius hradius
  obtain ⟨recoveryMatrix, hpositive, hnorm, hlocal, herror⟩ :=
    hrecovery size hsize potential hpotential hunit activeSites keptSites ranks hrecoverable
  let volume : ℝ := (size : ℝ) ^ d
  let activeMoment : ℝ :=
    ∑ direction : Fin d, ∑ first : activeSites, ∑ second : activeSites,
      ((first.1 direction - second.1 direction).valMinAbs : ℝ) ^ 2 *
        ‖activeMatrix potential activeSites damping scale first second‖ ^ 2
  let recoveredGreen : Matrix (Fin d → ZMod size) (Fin d → ZMod size) ℂ :=
    cayley Complex.I
      (recoveryMatrix * activeInverse potential activeSites scale * recoveryMatrixᴴ)
  suffices hresult :
      scale * far_selectedHsSq (far_separated radius) (torusGreen potential scale) ≤
        4 * lossSum potential scale (activeSites ∪ keptSites) +
          (4 * recoveryConstant + 4 * tailConstant) * scale * volume +
          (4 * recoveryConstant + 4 * tailConstant) / radius ^ 2 *
            (volume + scale⁻¹ * activeMoment) by
    have hmass :
        far_selectedHsSq (far_separated radius) (torusGreen potential scale) =
          ∑ first, ∑ second,
            (if ∃ direction : Fin d,
                radius ≤ |((first direction - second direction).valMinAbs : ℝ)|
             then ‖torusGreen potential scale first second‖ ^ 2 else 0) := by
      unfold far_selectedHsSq
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      by_cases hseparated :
          ∃ direction : Fin d,
            radius ≤ |((first direction - second direction).valMinAbs : ℝ)|
      · simp only [far_separated, if_pos hseparated]
        exact if_pos hseparated
      · simp only [far_separated, if_neg hseparated]
        exact if_neg hseparated
    rw [hmass] at hresult
    exact hresult
  obtain ⟨compressedGreen, hphysical, happroximation⟩ :=
    far_resolvent_recovery_comparison potential hunit activeSites (activeSites ∪ keptSites)
      scale recoveryConstant hscale recoveryMatrix (herror scale hscale)
  have htail :
      far_selectedHsSq (far_separated radius) recoveredGreen ≤
        tailConstant / radius ^ 2 * (activeMoment + scale * volume) := by
    exact htailEstimate size hsize potential hunit activeSites damping recoveryMatrix
      hdamping hpositive hnorm hlocal scale hscale hactiveSize radius hradius
  have htransfer :
      scale * far_selectedHsSq (far_separated radius) (torusGreen potential scale) ≤
        4 * lossSum potential scale (activeSites ∪ keptSites) +
          4 * recoveryConstant * scale * volume +
          (4 / scale) * far_selectedHsSq (far_separated radius) recoveredGreen := by
    exact far_selectedHsSq_transfer (far_separated radius)
      (torusGreen potential scale) compressedGreen recoveredGreen
      scale recoveryConstant volume (lossSum potential scale (activeSites ∪ keptSites))
      hscale hphysical happroximation
  have hvolume : 0 ≤ volume := by
    dsimp [volume]
    positivity
  have hmoment : 0 ≤ activeMoment := by
    dsimp [activeMoment]
    apply Finset.sum_nonneg
    intro direction _
    apply Finset.sum_nonneg
    intro first _
    apply Finset.sum_nonneg
    intro second _
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hfactor : 0 ≤ volume + scale⁻¹ * activeMoment :=
    add_nonneg hvolume (mul_nonneg (inv_nonneg.mpr hscale.le) hmoment)
  have hrecCoefficient :
      4 * recoveryConstant ≤ 4 * recoveryConstant + 4 * tailConstant := by
    linarith
  have hfarCoefficient :
      4 * tailConstant ≤ 4 * recoveryConstant + 4 * tailConstant := by
    linarith
  have hrecTerm :
      4 * recoveryConstant * scale * volume ≤
        (4 * recoveryConstant + 4 * tailConstant) * scale * volume :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrecCoefficient hscale.le) hvolume
  have hfarTerm :
      (4 * tailConstant) / radius ^ 2 * (volume + scale⁻¹ * activeMoment) ≤
        (4 * recoveryConstant + 4 * tailConstant) / radius ^ 2 *
          (volume + scale⁻¹ * activeMoment) := by
    apply mul_le_mul_of_nonneg_right ?_ hfactor
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right hfarCoefficient (inv_nonneg.mpr (sq_nonneg radius))
  calc
    scale * far_selectedHsSq (far_separated radius) (torusGreen potential scale) ≤
        4 * lossSum potential scale (activeSites ∪ keptSites) +
          4 * recoveryConstant * scale * volume +
          (4 / scale) * far_selectedHsSq (far_separated radius) recoveredGreen := htransfer
    _ ≤ 4 * lossSum potential scale (activeSites ∪ keptSites) +
          4 * recoveryConstant * scale * volume +
          (4 / scale) * (tailConstant / radius ^ 2 * (activeMoment + scale * volume)) := by
      have hscaledTail :
          (4 / scale) * far_selectedHsSq (far_separated radius) recoveredGreen ≤
            (4 / scale) *
              (tailConstant / radius ^ 2 * (activeMoment + scale * volume)) :=
        mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ 4 / scale by positivity)
      linarith only [hscaledTail]
    _ = 4 * lossSum potential scale (activeSites ∪ keptSites) +
          4 * recoveryConstant * scale * volume +
          (4 * tailConstant) / radius ^ 2 * (volume + scale⁻¹ * activeMoment) := by
      field_simp [ne_of_gt hscale, ne_of_gt hradius] <;> ring
    _ ≤ 4 * lossSum potential scale (activeSites ∪ keptSites) +
          (4 * recoveryConstant + 4 * tailConstant) * scale * volume +
          (4 * recoveryConstant + 4 * tailConstant) / radius ^ 2 *
            (volume + scale⁻¹ * activeMoment) := by
      linarith only [hrecTerm, hfarTerm]

end AndersonDiffusion.Fixed
