-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.FreeKernel
public import AndersonDiffusion.Walk.RowForms
public import AndersonDiffusion.Walk.TorusRow
public import AndersonDiffusion.Walk.Transfer

/-!
# The rows of the true resolvent on the torus for one good potential

`DampedPoint` collects what the construction gives for one potential on the good event. From it the
phase sums of the rows of the true resolvent are close, in the mean over the sites, to the value
`1 - m_τ(k)` of the explicit walk. This combines Proposition 3.4(1) with Proposition 2.3, as in the
proof of Proposition 3.4(2).
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open Matrix

variable {d L : ℕ}

/-- What the construction gives for one potential on the torus. Here `v` is the diagonal of `H - E`
and `A` is the set of the active sites. The dampings `r i` and the diagonal of the damped resolvent
are close to the first damping `r₀`, only the constants are in the kernel of the Ward Laplacian, and
its inverse form satisfies the comparison (3.4) with the reference form (3.3), `τ = η / t₀`. -/
structure DampedPoint [NeZero L] (p P ε η E t₀ : ℝ) (r₀ : ℂ) (v : (Fin d → ZMod L) → ℝ)
    (A : Finset (Fin d → ZMod L)) (r : (Fin d → ZMod L) → ℂ) : Prop where
  unit : IsUnit (Fixed.torusMatrix v)
  damping : ∀ i ∈ A, p ≤ (r i).im ∧ ‖r i‖ ≤ P ∧ ‖r i - r₀‖ ≤ ε
  diagonal : ∀ i : A, ‖dampedMatrix (Fixed.torusMatrix v) A r η i i / η - r₀‖ ≤ ε
  kernel : ∀ f : A → ℝ, (∑ i : A, ∑ j : A, (r i).im * (r j).im * ‖dampedMatrix (Fixed.torusMatrix v) A r η i j‖ ^ 2 *
    (f i - f j) ^ 2 = 0) → ∀ i j, f i = f j
  form : ∀ y : (Fin d → ZMod L) → ℝ, (∀ x, x ∉ A → y x = 0) → ∑ x, y x = 0 →
    let W : Matrix A A ℝ := wardForm (fun i : A => (r i).im) (fun i : A => (dampedMatrix (Fixed.torusMatrix v) A r η i i / η).im)
      (fun i j => ‖dampedMatrix (Fixed.torusMatrix v) A r η i j‖ ^ 2 / η)
    let X := η / t₀ * dualForm (r₀.im ^ 2 • (1 - freeKernel E t₀ r₀)) y + (1 - η / t₀) * (r₀.im ^ 2)⁻¹ * ∑ x, y x ^ 2
    (1 - ε) * X ≤ dualForm W (fun i : A => y i) ∧ dualForm W (fun i : A => y i) ≤ (1 + ε) * X

private theorem complex_norm_sq_eq (zz : ℂ) :
    ‖zz‖ ^ 2 = zz.re * zz.re + zz.im * zz.im := by
  have hre : (zz * star zz).re = zz.re * zz.re + zz.im * zz.im := by
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have him : (zz * star zz).im = 0 := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hnonneg : 0 ≤ zz.re * zz.re + zz.im * zz.im := by
    nlinarith [sq_nonneg zz.re, sq_nonneg zz.im]
  have heq : zz * star zz = ((zz.re * zz.re + zz.im * zz.im : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      exact hre
    · rw [Complex.ofReal_im]
      exact him
  calc
    ‖zz‖ ^ 2 = ‖zz‖ * ‖star zz‖ := by rw [norm_star, sq]
    _ = ‖zz * star zz‖ := (norm_mul zz (star zz)).symm
    _ = ‖((zz.re * zz.re + zz.im * zz.im : ℝ) : ℂ)‖ := by rw [heq]
    _ = |zz.re * zz.re + zz.im * zz.im| := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = zz.re * zz.re + zz.im * zz.im := abs_of_nonneg hnonneg

private theorem complex_mul_star_eq (zz : ℂ) :
    zz * star zz = ((‖zz‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, complex_norm_sq_eq]
    ring
  · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

private theorem complex_abs_re_le (zz : ℂ) : |zz.re| ≤ ‖zz‖ := by
  have hsq := complex_norm_sq_eq zz
  nlinarith [sq_abs zz.re, abs_nonneg zz.re, norm_nonneg zz, sq_nonneg zz.im]

private theorem complex_abs_im_le (zz : ℂ) : |zz.im| ≤ ‖zz‖ := by
  have hsq := complex_norm_sq_eq zz
  nlinarith [sq_abs zz.im, abs_nonneg zz.im, norm_nonneg zz, sq_nonneg zz.re]

private theorem complex_div_ofReal_im (zz : ℂ) (rr : ℝ) :
    (zz / (rr : ℂ)).im = zz.im / rr := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem planeWave_norm (kk xx : Fin d → ZMod L) :
    ‖planeWave kk xx‖ = 1 := by
  unfold planeWave
  set sval : ℝ := ∑ jj : Fin d, ((kk jj).val : ℝ) * ((xx jj).val : ℝ)
  have harg : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * (sval : ℂ) / (L : ℂ) =
      ((2 * Real.pi * sval / (L : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp]
  have hre : (((2 * Real.pi * sval / (L : ℝ) : ℝ) : ℂ) * Complex.I).re = 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, Real.exp_zero]

private theorem torusMatrix_isSymm (pot : (Fin d → ZMod L) → ℝ) :
    (Fixed.torusMatrix pot).IsSymm := by
  ext xx yy
  simp only [Matrix.transpose_apply, Fixed.torusMatrix]
  have hdiag : (if yy = xx then (pot yy : ℂ) else 0) = (if xx = yy then (pot xx : ℂ) else 0) := by
    by_cases hxy : xx = yy
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  have hhop :
      (∑ jj : Fin d, ((if xx = yy + Pi.single jj 1 then (1 : ℂ) else 0) +
          (if xx = yy - Pi.single jj 1 then (1 : ℂ) else 0))) =
      (∑ jj : Fin d, ((if yy = xx + Pi.single jj 1 then (1 : ℂ) else 0) +
          (if yy = xx - Pi.single jj 1 then (1 : ℂ) else 0))) := by
    refine Finset.sum_congr rfl fun jj _ => ?_
    have h1 : (xx = yy + Pi.single jj 1) ↔ (yy = xx - Pi.single jj 1) := by
      constructor
      · intro heq; rw [heq, add_sub_cancel_right]
      · intro heq; rw [heq, sub_add_cancel]
    have h2 : (xx = yy - Pi.single jj 1) ↔ (yy = xx + Pi.single jj 1) := by
      constructor
      · intro heq; rw [heq, sub_add_cancel]
      · intro heq; rw [heq, add_sub_cancel_right]
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl, add_comm]
  rw [hhop, hdiag]

private theorem torusMatrix_isHermitian (pot : (Fin d → ZMod L) → ℝ) :
    (Fixed.torusMatrix pot).IsHermitian := by
  ext xx yy
  have hsym := congr_fun (congr_fun (torusMatrix_isSymm pot) xx) yy
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at hsym ⊢
  rw [hsym, Complex.star_def]
  simp only [Fixed.torusMatrix, map_add, map_neg, map_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun jj _ => ?_
    congr 1 <;> split_ifs <;> simp
  · split_ifs <;> simp

private theorem inv_isHermitian {idx : Type} [Fintype idx] [DecidableEq idx]
    {matH : Matrix idx idx ℂ} (hherm : matH.IsHermitian) (hunit : IsUnit matH) :
    matH⁻¹.IsHermitian := by
  have hdet : IsUnit matH.det := (Matrix.isUnit_iff_isUnit_det matH).mp hunit
  have hmul : matH⁻¹ * matH = 1 := Matrix.nonsing_inv_mul matH hdet
  have hmul_adj : matH * (matH⁻¹)ᴴ = 1 := by
    have h1 := congrArg Matrix.conjTranspose hmul
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, show matHᴴ = matH from hherm] at h1
    exact h1
  change (matH⁻¹)ᴴ = matH⁻¹
  calc
    (matH⁻¹)ᴴ = 1 * (matH⁻¹)ᴴ := (Matrix.one_mul _).symm
    _ = (matH⁻¹ * matH) * (matH⁻¹)ᴴ := by rw [hmul]
    _ = matH⁻¹ * (matH * (matH⁻¹)ᴴ) := Matrix.mul_assoc _ _ _
    _ = matH⁻¹ * 1 := by rw [hmul_adj]
    _ = matH⁻¹ := Matrix.mul_one _

private theorem inv_isSymm {idx : Type} [Fintype idx] [DecidableEq idx]
    {matH : Matrix idx idx ℂ} (hsym : matH.IsSymm) (hunit : IsUnit matH) :
    matH⁻¹.IsSymm := by
  have hdet : IsUnit matH.det := (Matrix.isUnit_iff_isUnit_det matH).mp hunit
  have hmul : matH⁻¹ * matH = 1 := Matrix.nonsing_inv_mul matH hdet
  have hmul_tr : matH * (matH⁻¹)ᵀ = 1 := by
    have h1 := congrArg Matrix.transpose hmul
    rw [Matrix.transpose_mul, Matrix.transpose_one, show matHᵀ = matH from hsym] at h1
    exact h1
  change (matH⁻¹)ᵀ = matH⁻¹
  calc
    (matH⁻¹)ᵀ = 1 * (matH⁻¹)ᵀ := (Matrix.one_mul _).symm
    _ = (matH⁻¹ * matH) * (matH⁻¹)ᵀ := by rw [hmul]
    _ = matH⁻¹ * (matH * (matH⁻¹)ᵀ) := Matrix.mul_assoc _ _ _
    _ = matH⁻¹ * 1 := by rw [hmul_tr]
    _ = matH⁻¹ := Matrix.mul_one _

private theorem submatrix_smul_inv_isHermitian {idx : Type} [Fintype idx] [DecidableEq idx]
    (matH : Matrix idx idx ℂ) (hherm : matH.IsHermitian) (hunit : IsUnit matH)
    (act : Finset idx) (eta : ℝ) :
    (((eta : ℂ) • matH⁻¹).submatrix Subtype.val Subtype.val : Matrix act act ℂ).IsHermitian := by
  have hHinv_herm : matH⁻¹.IsHermitian := inv_isHermitian hherm hunit
  ext ii jj
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
  have h1 := congr_fun (congr_fun (show (matH⁻¹)ᴴ = matH⁻¹ from hHinv_herm) ii.1) jj.1
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h1
  rw [h1, mul_comm]

private theorem isUnit_det_one_sub_diag_mul {act : Type} [Fintype act] [DecidableEq act]
    (matBA : Matrix act act ℂ) (hBA : matBA.IsHermitian)
    (diagR : act → ℂ) (hdim : ∀ ii, 0 < (diagR ii).im) :
    IsUnit (1 - Matrix.diagonal diagR * matBA).det := by
  set matM : Matrix act act ℂ := 1 - Matrix.diagonal diagR * matBA
  have hker : ∀ vec : act → ℂ, matM *ᵥ vec = 0 → vec = 0 := by
    intro vec hvec
    set wvec : act → ℂ := matBA *ᵥ vec
    have hv_eq : ∀ ii, vec ii = diagR ii * wvec ii := by
      intro ii
      have hi := congr_fun hvec ii
      have hsub : (matM *ᵥ vec) ii = vec ii - diagR ii * wvec ii := by
        simp only [matM, wvec, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
          Matrix.mul_apply, Matrix.diagonal_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_eq_single ii]
          · simp
          · intro jj _ hji; simp [Ne.symm hji]
          · intro hii; exact absurd (Finset.mem_univ ii) hii
        · refine Finset.sum_congr rfl fun jj _ => ?_
          have hinner : (∑ kk : act, (if ii = kk then diagR ii else 0) * matBA kk jj) =
              diagR ii * matBA ii jj := by
            rw [Finset.sum_eq_single ii]
            · simp
            · intro kk _ hki; simp [Ne.symm hki]
            · intro hii; exact absurd (Finset.mem_univ ii) hii
          rw [hinner, mul_assoc]
      rw [hsub] at hi
      exact sub_eq_zero.mp hi
    have hquad_real : (∑ ii : act, star (vec ii) * wvec ii).im = 0 := by
      have hconj : (starRingEnd ℂ) (∑ ii : act, star (vec ii) * wvec ii) =
          ∑ ii : act, star (vec ii) * wvec ii := by
        rw [map_sum]
        have hstep1 : (∑ ii : act, (starRingEnd ℂ) (star (vec ii) * wvec ii)) =
            ∑ ii : act, ∑ jj : act, vec ii * star (matBA ii jj) * star (vec jj) := by
          refine Finset.sum_congr rfl fun ii _ => ?_
          have hv1 : (starRingEnd ℂ) (star (vec ii)) = vec ii := by
            simp only [← Complex.star_def, star_star]
          have hw1 : (starRingEnd ℂ) (wvec ii) =
              ∑ jj : act, star (matBA ii jj) * star (vec jj) := by
            change (starRingEnd ℂ) (∑ jj : act, matBA ii jj * vec jj) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun jj _ => ?_
            rw [map_mul]
            simp only [← Complex.star_def]
          rw [map_mul, hv1, hw1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun jj _ => by ring
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun jj _ => ?_
        simp only [wvec, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ii _ => ?_
        have hBAij : star (matBA ii jj) = matBA jj ii := by
          have h1 := congr_fun (congr_fun (show matBAᴴ = matBA from hBA) jj) ii
          simpa [Matrix.conjTranspose_apply] using h1
        rw [hBAij]
        ring
      have him := congrArg Complex.im hconj
      rw [Complex.conj_im] at him
      linarith only [him]
    have hquad_im : (∑ ii : act, star (vec ii) * wvec ii).im =
        -∑ ii : act, (diagR ii).im * ‖wvec ii‖ ^ 2 := by
      rw [Complex.im_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ii _ => ?_
      rw [hv_eq ii, star_mul]
      have hrearr : star (wvec ii) * star (diagR ii) * wvec ii =
          ((‖wvec ii‖ ^ 2 : ℝ) : ℂ) * star (diagR ii) := by
        calc
          star (wvec ii) * star (diagR ii) * wvec ii
            = (wvec ii * star (wvec ii)) * star (diagR ii) := by ring
          _ = ((‖wvec ii‖ ^ 2 : ℝ) : ℂ) * star (diagR ii) := by rw [complex_mul_star_eq]
      rw [hrearr]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have hsum_zero : ∑ ii : act, (diagR ii).im * ‖wvec ii‖ ^ 2 = 0 := by
      linarith only [hquad_real, hquad_im]
    have hterm_nonneg : ∀ ii ∈ (Finset.univ : Finset act), 0 ≤ (diagR ii).im * ‖wvec ii‖ ^ 2 :=
      fun ii _ => mul_nonneg (hdim ii).le (sq_nonneg _)
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    funext ii
    have h0 := hterm_zero ii (Finset.mem_univ ii)
    have hw0 : ‖wvec ii‖ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left (hdim ii).ne'
    have hw : wvec ii = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)
    rw [hv_eq ii, hw, mul_zero, Pi.zero_apply]
  let linM : (act → ℂ) →ₗ[ℂ] (act → ℂ) :=
    { toFun := fun vec => matM *ᵥ vec
      map_add' := fun v1 v2 => by
        funext ii
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun sc v1 => by
        funext ii
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun jj _ => by ring }
  have hinj : Function.Injective linM := by
    intro v1 v2 h12
    have hsub : matM *ᵥ (v1 - v2) = 0 := by
      have hlin : linM (v1 - v2) = 0 := by
        rw [map_sub, h12, sub_self]
      exact hlin
    exact sub_eq_zero.mp (hker (v1 - v2) hsub)
  have hsurj : Function.Surjective linM := LinearMap.injective_iff_surjective.mp hinj
  let col : act → (act → ℂ) := fun jj => Classical.choose (hsurj (Pi.single jj 1))
  let matN : Matrix act act ℂ := Matrix.of (fun ii jj => col jj ii)
  have hMN : matM * matN = 1 := by
    ext ii jj
    have hcol : matM *ᵥ col jj = Pi.single jj 1 := Classical.choose_spec (hsurj (Pi.single jj 1))
    have hci := congr_fun hcol ii
    simp only [Matrix.mul_apply, matN, Matrix.of_apply, Matrix.one_apply]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hci
  have hdet : matM.det * matN.det = 1 := by
    rw [← Matrix.det_mul, hMN, Matrix.det_one]
  exact ⟨⟨matM.det, matN.det, hdet, by rw [mul_comm]; exact hdet⟩, rfl⟩

private theorem dampedMatrix_isSymm {idx : Type} [Fintype idx] [DecidableEq idx]
    (matH : Matrix idx idx ℂ) (hherm : matH.IsHermitian) (hsym : matH.IsSymm) (hunit : IsUnit matH)
    (act : Finset idx) (damp : idx → ℂ) (hdim : ∀ ii ∈ act, 0 < (damp ii).im) (eta : ℝ) :
    (dampedMatrix matH act damp eta).IsSymm := by
  dsimp only [dampedMatrix]
  set matBA : Matrix act act ℂ := ((eta : ℂ) • matH⁻¹).submatrix Subtype.val Subtype.val
  set matR : Matrix act act ℂ := Matrix.diagonal (fun ii : act => damp ii)
  set matM : Matrix act act ℂ := 1 - matR * matBA
  have hHinv_sym : matH⁻¹.IsSymm := inv_isSymm hsym hunit
  have hBA_herm : matBA.IsHermitian := submatrix_smul_inv_isHermitian matH hherm hunit act eta
  have hBA_sym : matBA.IsSymm := by
    ext ii jj
    simp only [matBA, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 := congr_fun (congr_fun (show (matH⁻¹)ᵀ = matH⁻¹ from hHinv_sym) ii.1) jj.1
    simp only [Matrix.transpose_apply] at h1
    rw [h1]
  have hMdet : IsUnit matM.det :=
    isUnit_det_one_sub_diag_mul matBA hBA_herm (fun ii : act => damp ii) (fun ii => hdim ii.1 ii.2)
  have hM_mul : matM * matM⁻¹ = 1 := Matrix.mul_nonsing_inv matM hMdet
  have hRtr : matRᵀ = matR := by
    ext r1 r2
    by_cases h12 : r1 = r2
    · subst h12; simp [matR]
    · simp [matR, Matrix.transpose_apply, h12, Ne.symm h12]
  have hMtr : matMᵀ = 1 - matBA * matR := by
    simp only [matM, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      show matBAᵀ = matBA from hBA_sym, hRtr]
  have hMtr_inv : (matM⁻¹)ᵀ * matMᵀ = 1 := by
    have h1 := congrArg Matrix.transpose hM_mul
    rw [Matrix.transpose_mul, Matrix.transpose_one] at h1
    exact h1
  have hcomm : matBA * matM = matMᵀ * matBA := by
    rw [hMtr]
    simp only [matM, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  change (matBA * matM⁻¹)ᵀ = matBA * matM⁻¹
  have hStr : (matBA * matM⁻¹)ᵀ = (matM⁻¹)ᵀ * matBA := by
    rw [Matrix.transpose_mul, show matBAᵀ = matBA from hBA_sym]
  calc
    (matBA * matM⁻¹)ᵀ = (matBA * matM⁻¹)ᵀ * 1 := (Matrix.mul_one _).symm
    _ = (matBA * matM⁻¹)ᵀ * (matM * matM⁻¹) := by rw [hM_mul]
    _ = (((matM⁻¹)ᵀ * matBA) * matM) * matM⁻¹ := by rw [hStr, ← Matrix.mul_assoc]
    _ = ((matM⁻¹)ᵀ * (matBA * matM)) * matM⁻¹ := by rw [Matrix.mul_assoc (matM⁻¹)ᵀ matBA matM]
    _ = ((matM⁻¹)ᵀ * (matMᵀ * matBA)) * matM⁻¹ := by rw [hcomm]
    _ = (((matM⁻¹)ᵀ * matMᵀ) * matBA) * matM⁻¹ := by rw [← Matrix.mul_assoc (matM⁻¹)ᵀ matMᵀ matBA]
    _ = (1 * matBA) * matM⁻¹ := by rw [hMtr_inv]
    _ = matBA * matM⁻¹ := by rw [Matrix.one_mul]

private theorem dampedMatrix_ward {idx : Type} [Fintype idx] [DecidableEq idx]
    (matH : Matrix idx idx ℂ) (hherm : matH.IsHermitian) (hsym : matH.IsSymm) (hunit : IsUnit matH)
    (act : Finset idx) (damp : idx → ℂ) (hdim : ∀ ii ∈ act, 0 < (damp ii).im)
    (eta : ℝ) (ii : act) :
    ∑ jj : act, ‖dampedMatrix matH act damp eta ii jj‖ ^ 2 / eta * (damp jj).im =
      (dampedMatrix matH act damp eta ii ii / (eta : ℂ)).im := by
  dsimp only [dampedMatrix]
  set matBA : Matrix act act ℂ := ((eta : ℂ) • matH⁻¹).submatrix Subtype.val Subtype.val
  set matR : Matrix act act ℂ := Matrix.diagonal (fun jj : act => damp jj)
  set matM : Matrix act act ℂ := 1 - matR * matBA
  set matS : Matrix act act ℂ := matBA * matM⁻¹
  have hBA_herm : matBA.IsHermitian := submatrix_smul_inv_isHermitian matH hherm hunit act eta
  have hS_sym : matS.IsSymm := dampedMatrix_isSymm matH hherm hsym hunit act damp hdim eta
  have hMdet : IsUnit matM.det :=
    isUnit_det_one_sub_diag_mul matBA hBA_herm (fun jj : act => damp jj) (fun jj => hdim jj.1 jj.2)
  have hM_mul : matM * matM⁻¹ = 1 := Matrix.mul_nonsing_inv matM hMdet
  have hM_adj_mul : (matM⁻¹)ᴴ * matMᴴ = 1 := by
    have h1 := congrArg Matrix.conjTranspose hM_mul
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at h1
    exact h1
  have hS_adj : matSᴴ = (matM⁻¹)ᴴ * matBA := by
    rw [show matS = matBA * matM⁻¹ from rfl, Matrix.conjTranspose_mul,
      show matBAᴴ = matBA from hBA_herm]
  have hMadj : matMᴴ = 1 - matBA * matRᴴ := by
    simp only [matM, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_mul, show matBAᴴ = matBA from hBA_herm]
  have hSM : matS * matM = matBA := by
    rw [show matS = matBA * matM⁻¹ from rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul matM hMdet, Matrix.mul_one]
  have hMSadj : matMᴴ * matSᴴ = matBA := by
    have h1 := congrArg Matrix.conjTranspose hSM
    rw [Matrix.conjTranspose_mul, show matBAᴴ = matBA from hBA_herm] at h1
    exact h1
  have hmid : matMᴴ * (matS - matSᴴ) * matM = matBA * (matR - matRᴴ) * matBA := by
    calc
      matMᴴ * (matS - matSᴴ) * matM
        = matMᴴ * (matS * matM) - (matMᴴ * matSᴴ) * matM := by
            rw [mul_sub matMᴴ matS matSᴴ, sub_mul, Matrix.mul_assoc matMᴴ matS matM]
      _ = matMᴴ * matBA - matBA * matM := by rw [hSM, hMSadj]
      _ = (1 - matBA * matRᴴ) * matBA - matBA * (1 - matR * matBA) := by rw [hMadj]
      _ = matBA * (matR - matRᴴ) * matBA := by
            simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
            ext r1 r2
            simp only [Matrix.sub_apply]
            ring
  have hward_mat : matS - matSᴴ = matSᴴ * (matR - matRᴴ) * matS := by
    calc
      matS - matSᴴ = 1 * (matS - matSᴴ) * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((matM⁻¹)ᴴ * matMᴴ) * (matS - matSᴴ) * (matM * matM⁻¹) := by rw [hM_adj_mul, hM_mul]
      _ = (matM⁻¹)ᴴ * (matMᴴ * (matS - matSᴴ) * matM) * matM⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (matM⁻¹)ᴴ * (matBA * (matR - matRᴴ) * matBA) * matM⁻¹ := by rw [hmid]
      _ = ((matM⁻¹)ᴴ * matBA) * (matR - matRᴴ) * (matBA * matM⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = matSᴴ * (matR - matRᴴ) * matS := by rw [← hS_adj]
  have hRsub : matR - matRᴴ = Matrix.diagonal (fun jj : act => damp jj - star (damp jj)) := by
    ext r1 r2
    by_cases h12 : r1 = r2
    · subst h12; simp [matR, Matrix.conjTranspose_apply]
    · simp [matR, Matrix.conjTranspose_apply, h12, Ne.symm h12]
  have hdiag_eq := congr_fun (congr_fun hward_mat ii) ii
  rw [hRsub] at hdiag_eq
  have hrhs_entry : (matSᴴ * Matrix.diagonal (fun jj : act => damp jj - star (damp jj)) * matS) ii ii =
      ∑ jj : act, ((‖matS ii jj‖ ^ 2 : ℝ) : ℂ) * (damp jj - star (damp jj)) := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun jj _ => ?_
    have hinner : (∑ kk : act, star (matS kk ii) * if kk = jj then damp kk - star (damp kk) else 0) =
        star (matS jj ii) * (damp jj - star (damp jj)) := by
      rw [Finset.sum_eq_single jj]
      · simp
      · intro kk _ hkj; simp [hkj]
      · intro hjj; exact absurd (Finset.mem_univ jj) hjj
    rw [hinner]
    have hsym_ij : matS jj ii = matS ii jj := by
      have h1 := congr_fun (congr_fun (show matSᵀ = matS from hS_sym) ii) jj
      simpa [Matrix.transpose_apply] using h1
    rw [hsym_ij]
    calc
      star (matS ii jj) * (damp jj - star (damp jj)) * matS ii jj
        = (matS ii jj * star (matS ii jj)) * (damp jj - star (damp jj)) := by ring
      _ = ((‖matS ii jj‖ ^ 2 : ℝ) : ℂ) * (damp jj - star (damp jj)) := by rw [complex_mul_star_eq]
  rw [hrhs_entry] at hdiag_eq
  have him_eq := congrArg Complex.im hdiag_eq
  have hlhs_im : ((matS - matSᴴ) ii ii).im = 2 * (matS ii ii).im := by
    simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Complex.sub_im,
      Complex.star_def, Complex.conj_im]
    ring
  have hrhs_im : (∑ jj : act, ((‖matS ii jj‖ ^ 2 : ℝ) : ℂ) * (damp jj - star (damp jj))).im =
      2 * ∑ jj : act, ‖matS ii jj‖ ^ 2 * (damp jj).im := by
    rw [Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jj _ => ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have him_ward : ∑ jj : act, ‖matS ii jj‖ ^ 2 * (damp jj).im = (matS ii ii).im := by
    linarith only [him_eq, hlhs_im, hrhs_im]
  rw [complex_div_ofReal_im, ← him_ward, Finset.sum_div]
  refine Finset.sum_congr rfl fun jj _ => ?_
  ring

private theorem wardForm_quad_eq {act : Type} [Fintype act] [DecidableEq act]
    (pp qq : act → ℝ) (matF : Matrix act act ℝ) (hFsym : matF.IsSymm)
    (hward : matF *ᵥ pp = qq) (fn : act → ℝ) :
    ∑ ii : act, ∑ jj : act, pp ii * pp jj * matF ii jj * (fn ii - fn jj) ^ 2 =
      2 * (fn ⬝ᵥ (wardForm pp qq matF *ᵥ fn)) := by
  have h1 : (∑ ii : act, ∑ jj : act, pp ii * pp jj * matF ii jj * fn ii ^ 2) =
      ∑ ii : act, pp ii * qq ii * fn ii ^ 2 := by
    refine Finset.sum_congr rfl fun ii _ => ?_
    have hw := congr_fun hward ii
    simp only [Matrix.mulVec, dotProduct] at hw
    calc
      ∑ jj : act, pp ii * pp jj * matF ii jj * fn ii ^ 2
        = pp ii * fn ii ^ 2 * ∑ jj : act, matF ii jj * pp jj := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun jj _ => by ring
      _ = pp ii * qq ii * fn ii ^ 2 := by rw [hw]; ring
  have h2 : (∑ ii : act, ∑ jj : act, pp ii * pp jj * matF ii jj * fn jj ^ 2) =
      ∑ ii : act, pp ii * qq ii * fn ii ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun jj _ => ?_
    have hw := congr_fun hward jj
    simp only [Matrix.mulVec, dotProduct] at hw
    calc
      ∑ ii : act, pp ii * pp jj * matF ii jj * fn jj ^ 2
        = pp jj * fn jj ^ 2 * ∑ ii : act, matF jj ii * pp ii := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ii _ => ?_
            have hsym_ij : matF ii jj = matF jj ii := by
              have htr := congr_fun (congr_fun (show matFᵀ = matF from hFsym) jj) ii
              simpa [Matrix.transpose_apply] using htr
            rw [hsym_ij]
            ring
      _ = pp jj * qq jj * fn jj ^ 2 := by rw [hw]; ring
  have hexp :
      (∑ ii : act, ∑ jj : act, pp ii * pp jj * matF ii jj * (fn ii - fn jj) ^ 2) =
        (∑ ii : act, ∑ jj : act, pp ii * pp jj * matF ii jj * fn ii ^ 2) +
        (∑ ii : act, ∑ jj : act, pp ii * pp jj * matF ii jj * fn jj ^ 2) -
        2 * ∑ ii : act, ∑ jj : act, pp ii * pp jj * matF ii jj * fn ii * fn jj := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ii _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun jj _ => by ring
  rw [hexp, h1, h2]
  have hrhs : fn ⬝ᵥ (wardForm pp qq matF *ᵥ fn) =
      (∑ ii : act, pp ii * qq ii * fn ii ^ 2) -
        ∑ ii : act, ∑ jj : act, pp ii * pp jj * matF ii jj * fn ii * fn jj := by
    simp only [dotProduct, survivorrows_ward_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ii _ => ?_
    rw [mul_sub]
    congr 1
    · ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun jj _ => by ring
  rw [hrhs]
  ring

private theorem wardForm_ker_of_scaled {idx : Type} [Fintype idx] [DecidableEq idx]
    (act : Finset idx) (matS : Matrix act act ℂ) (damp : idx → ℂ) {eta : ℝ} (heta : 0 < eta)
    (pp qq : act → ℝ) (matF : Matrix act act ℝ)
    (hpp : ∀ ii : act, pp ii = (damp ii).im)
    (hmatF : ∀ ii jj : act, matF ii jj = ‖matS ii jj‖ ^ 2 / eta)
    (hF_sym : matF.IsSymm)
    (hward : matF *ᵥ pp = qq)
    (hker : ∀ fn : act → ℝ,
      (∑ ii : act, ∑ jj : act, (damp ii).im * (damp jj).im * ‖matS ii jj‖ ^ 2 * (fn ii - fn jj) ^ 2 = 0) →
      ∀ ii jj, fn ii = fn jj) :
    ∀ fn : act → ℝ, wardForm pp qq matF *ᵥ fn = 0 → ∀ ii jj, fn ii = fn jj := by
  intro fn hfn
  have hquad : ∑ ii : act, ∑ jj : act, pp ii * pp jj * matF ii jj * (fn ii - fn jj) ^ 2 = 0 := by
    rw [wardForm_quad_eq pp qq matF hF_sym hward fn, hfn]
    simp [dotProduct]
  have hscaled : ∑ ii : act, ∑ jj : act,
      (damp ii).im * (damp jj).im * ‖matS ii jj‖ ^ 2 * (fn ii - fn jj) ^ 2 = 0 := by
    have hsum_eq :
        (∑ ii : act, ∑ jj : act,
          (damp ii).im * (damp jj).im * ‖matS ii jj‖ ^ 2 * (fn ii - fn jj) ^ 2) =
        eta * ∑ ii : act, ∑ jj : act, pp ii * pp jj * matF ii jj * (fn ii - fn jj) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ii _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jj _ => ?_
      rw [hpp ii, hpp jj, hmatF ii jj]
      calc
        (damp ii).im * (damp jj).im * ‖matS ii jj‖ ^ 2 * (fn ii - fn jj) ^ 2
          = (damp ii).im * (damp jj).im * ((‖matS ii jj‖ ^ 2 / eta) * eta) * (fn ii - fn jj) ^ 2 := by
              rw [div_mul_cancel₀ _ heta.ne']
        _ = eta * ((damp ii).im * (damp jj).im * (‖matS ii jj‖ ^ 2 / eta) * (fn ii - fn jj) ^ 2) := by
              ring
    rw [hsum_eq, hquad, mul_zero]
  exact hker fn hscaled

private theorem abs_one_sub_mTau_le_one {tau sval : ℝ} (htau : tau ∈ Set.Ioc (0 : ℝ) 1)
    (hsval : sval ∈ Set.Icc (-1 : ℝ) 1) :
    |1 - mTau tau sval| ≤ 1 := by
  have htau_pos : 0 < tau := htau.1
  have htau_le : tau ≤ 1 := htau.2
  have hs_ge : -1 ≤ sval := hsval.1
  have hs_le : sval ≤ 1 := hsval.2
  have hden : 0 < tau + (1 - tau) * (1 - sval) := by nlinarith
  have hm0 : 0 ≤ mTau tau sval := by
    unfold mTau
    exact div_nonneg (by linarith) hden.le
  have hm2 : mTau tau sval ≤ 2 := by
    unfold mTau
    rw [div_le_iff₀ hden]
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem card_torus (dimD lenL : ℕ) [NeZero lenL] :
    (Fintype.card (Fin dimD → ZMod lenL) : ℝ) = (lenL : ℝ) ^ dimD := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rfl

private theorem pq_diff_bound {pLo pHi eps bb pv qv : ℝ}
    (hpLo : 0 < pLo) (hpHi : pLo ≤ pHi) (heps : 0 ≤ eps)
    (hbb_lo : pLo ≤ bb) (hbb_hi : bb ≤ pHi)
    (hq_lo : 0 ≤ qv) (hq_hi : qv ≤ 2 * pHi)
    (hp_diff : |pv - bb| ≤ eps) (hq_diff : |qv - bb| ≤ eps) :
    |pv * qv - bb ^ 2| ≤ ((3 * pHi / pLo ^ 2) * eps) * bb ^ 2 := by
  have hp_d := abs_le.mp hp_diff
  have hq_d := abs_le.mp hq_diff
  have hdiff : |pv * qv - bb ^ 2| ≤ 3 * pHi * eps := by
    have h1 : (pv - bb) * qv ≤ 2 * pHi * eps := by nlinarith
    have h2 : bb * (qv - bb) ≤ pHi * eps := by nlinarith
    have h3 : -(2 * pHi * eps) ≤ (pv - bb) * qv := by nlinarith
    have h4 : -(pHi * eps) ≤ bb * (qv - bb) := by nlinarith
    have hsplit : pv * qv - bb ^ 2 = (pv - bb) * qv + bb * (qv - bb) := by ring
    rw [hsplit]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpb : pLo ^ 2 ≤ bb ^ 2 := by nlinarith
  have hmul : 3 * pHi * eps = ((3 * pHi / pLo ^ 2) * eps) * pLo ^ 2 := by
    rw [mul_right_comm (3 * pHi / pLo ^ 2) eps (pLo ^ 2), div_mul_cancel₀ _ (pow_ne_zero 2 hpLo.ne')]
  have hrho_nonneg : 0 ≤ (3 * pHi / pLo ^ 2) * eps :=
    mul_nonneg (div_nonneg (by linarith) (sq_nonneg pLo)) heps
  calc
    |pv * qv - bb ^ 2| ≤ 3 * pHi * eps := hdiff
    _ = ((3 * pHi / pLo ^ 2) * eps) * pLo ^ 2 := hmul
    _ ≤ ((3 * pHi / pLo ^ 2) * eps) * bb ^ 2 := mul_le_mul_of_nonneg_left hpb hrho_nonneg

private theorem theta2_arith (pLo pHi : ℝ) {eps cdiv theta : ℝ} (heps0 : 0 ≤ eps)
    (heps_sq : eps ^ 2 ≤ eps) (htheta : 0 ≤ theta) (hcdiv : cdiv ≤ theta) :
    64 * (eps ^ 2 + cdiv) + 8 * ((3 * pHi / pLo ^ 2) * eps) ^ 2 ≤
      (128 + 8 * (3 * pHi / pLo ^ 2) ^ 2) * (eps + theta) := by
  have hrho : 0 ≤ (3 * pHi / pLo ^ 2) ^ 2 := sq_nonneg _
  have h1 : (3 * pHi / pLo ^ 2) ^ 2 * eps ^ 2 ≤ (3 * pHi / pLo ^ 2) ^ 2 * eps := mul_le_mul_of_nonneg_left heps_sq hrho
  have h2 : 0 ≤ (3 * pHi / pLo ^ 2) ^ 2 * theta := mul_nonneg hrho htheta
  rw [mul_pow]
  linarith

private theorem hsSq_damped_bound {idx : Type} [Fintype idx]
    (act : Finset idx) (matS : Matrix act act ℂ) (pp qq : act → ℝ)
    {pLo pHi eta numN : ℝ} (hpLo : 0 < pLo) (hpHi : pLo ≤ pHi) (heta : 0 < eta)
    (hpp : ∀ ii : act, pLo ≤ pp ii) (hqq : ∀ ii : act, qq ii ≤ 2 * pHi)
    (hward : ∀ ii : act, ∑ jj : act, ‖matS ii jj‖ ^ 2 / eta * pp jj = qq ii)
    (hcard : (Fintype.card idx : ℝ) = numN) :
    hsSq matS ≤ (2 * pHi / pLo) * eta * numN := by
  unfold hsSq
  have hrow_sum : ∀ ii : act, ∑ jj : act, ‖matS ii jj‖ ^ 2 ≤ (2 * pHi / pLo) * eta := by
    intro ii
    have h1 : pLo * ∑ jj : act, ‖matS ii jj‖ ^ 2 / eta ≤ qq ii := by
      rw [← hward ii, Finset.mul_sum]
      refine Finset.sum_le_sum fun jj _ => ?_
      have hnonneg : 0 ≤ ‖matS ii jj‖ ^ 2 / eta := div_nonneg (sq_nonneg _) heta.le
      rw [mul_comm pLo]
      exact mul_le_mul_of_nonneg_left (hpp jj) hnonneg
    have h2 : pLo * ((∑ jj : act, ‖matS ii jj‖ ^ 2) / eta) ≤ 2 * pHi := by
      rw [Finset.sum_div]
      exact le_trans h1 (hqq ii)
    have h3 : (∑ jj : act, ‖matS ii jj‖ ^ 2) / eta ≤ 2 * pHi / pLo := by
      rw [le_div_iff₀ hpLo, mul_comm]
      exact h2
    exact (div_le_iff₀ heta).mp h3
  calc
    ∑ ii : act, ∑ jj : act, ‖matS ii jj‖ ^ 2
      ≤ ∑ _ii : act, (2 * pHi / pLo) * eta := Finset.sum_le_sum fun ii _ => hrow_sum ii
    _ = (act.card : ℝ) * ((2 * pHi / pLo) * eta) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ numN * ((2 * pHi / pLo) * eta) := by
          have hcard_le : (act.card : ℝ) ≤ numN := by
            rw [← hcard]
            exact Nat.cast_le.mpr (Finset.card_le_univ act)
          have hfac : 0 ≤ (2 * pHi / pLo) * eta :=
            mul_nonneg (div_nonneg (by linarith) hpLo.le) heta.le
          exact mul_le_mul_of_nonneg_right hcard_le hfac
    _ = (2 * pHi / pLo) * eta * numN := by ring

private theorem theta1_arith {pLo pHi Ctrans eps eta theta numN loss hsVal : ℝ}
    (hpLo : 0 < pLo) (hpHi : pLo ≤ pHi) (hCtrans : 0 < Ctrans)
    (heps0 : 0 ≤ eps) (heps_sq : eps ^ 2 ≤ eps) (heta : 0 ≤ eta)
    (htheta : 0 ≤ theta) (hnumN : 0 ≤ numN)
    (hloss : loss ≤ theta * numN)
    (hhsS : hsVal ≤ (2 * pHi / pLo) * eta * numN) :
    Ctrans * (eta * loss + (2 * eps) ^ 2 * hsVal) ≤
      (Ctrans * max 1 (8 * pHi / pLo)) * (eps + theta) * eta * numN := by
  have hpHi0 : 0 ≤ pHi := le_trans hpLo.le hpHi
  have ha : eta * loss ≤ theta * eta * numN := by
    calc
      eta * loss ≤ eta * (theta * numN) := mul_le_mul_of_nonneg_left hloss heta
      _ = theta * eta * numN := by ring
  have hb : (2 * eps) ^ 2 * hsVal ≤ (8 * pHi / pLo) * eps * eta * numN := by
    have hfac : 0 ≤ (8 * pHi / pLo) * eta * numN :=
      mul_nonneg (mul_nonneg (div_nonneg (by linarith) hpLo.le) heta) hnumN
    calc
      (2 * eps) ^ 2 * hsVal
        ≤ (2 * eps) ^ 2 * ((2 * pHi / pLo) * eta * numN) :=
          mul_le_mul_of_nonneg_left hhsS (sq_nonneg _)
      _ = ((8 * pHi / pLo) * eta * numN) * eps ^ 2 := by ring
      _ ≤ ((8 * pHi / pLo) * eta * numN) * eps := mul_le_mul_of_nonneg_left heps_sq hfac
      _ = (8 * pHi / pLo) * eps * eta * numN := by ring
  have h1 : eta * loss + (2 * eps) ^ 2 * hsVal ≤ (theta + (8 * pHi / pLo) * eps) * eta * numN := by
    calc
      eta * loss + (2 * eps) ^ 2 * hsVal
        ≤ theta * eta * numN + (8 * pHi / pLo) * eps * eta * numN := add_le_add ha hb
      _ = (theta + (8 * pHi / pLo) * eps) * eta * numN := by ring
  have h2 : theta + (8 * pHi / pLo) * eps ≤ max 1 (8 * pHi / pLo) * (eps + theta) := by
    have hm1 : theta ≤ max 1 (8 * pHi / pLo) * theta := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (8 * pHi / pLo)) htheta
    have hm2 : (8 * pHi / pLo) * eps ≤ max 1 (8 * pHi / pLo) * eps :=
      mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (8 * pHi / pLo)) heps0
    calc
      theta + (8 * pHi / pLo) * eps
        ≤ max 1 (8 * pHi / pLo) * theta + max 1 (8 * pHi / pLo) * eps := add_le_add hm1 hm2
      _ = max 1 (8 * pHi / pLo) * (eps + theta) := by ring
  have h3 : (theta + (8 * pHi / pLo) * eps) * eta * numN ≤
      max 1 (8 * pHi / pLo) * (eps + theta) * eta * numN :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 heta) hnumN
  calc
    Ctrans * (eta * loss + (2 * eps) ^ 2 * hsVal)
      ≤ Ctrans * (max 1 (8 * pHi / pLo) * (eps + theta) * eta * numN) :=
          mul_le_mul_of_nonneg_left (le_trans h1 h3) hCtrans.le
    _ = (Ctrans * max 1 (8 * pHi / pLo)) * (eps + theta) * eta * numN := by ring

private theorem torus_lhs_eq {idx : Type} [Fintype idx]
    (matG : Matrix idx idx ℂ) (chi : idx → ℂ) (eta cval numN : ℝ)
    (heta : 0 < eta) (hcard : (Fintype.card idx : ℝ) = numN) :
    numN⁻¹ * ∑ xx : idx, ‖(eta : ℂ) * ∑ yy : idx,
        ((‖matG xx yy‖ ^ 2 : ℝ) : ℂ) * (chi yy / chi xx) - (cval : ℂ)‖ =
      (Fintype.card idx : ℝ)⁻¹ * ∑ xx : idx,
        ‖∑ yy : idx, ((‖((eta : ℂ) • matG) xx yy‖ ^ 2 / eta : ℝ) : ℂ) *
          (chi yy / chi xx) - (cval : ℂ)‖ := by
  have hY_entry : ∀ xx yy : idx, ‖((eta : ℂ) • matG) xx yy‖ ^ 2 / eta = eta * ‖matG xx yy‖ ^ 2 := by
    intro xx yy
    set val : ℝ := ‖matG xx yy‖
    have hnorm : ‖((eta : ℂ) • matG) xx yy‖ = eta * val := by
      simp only [val, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos heta]
    rw [hnorm]
    calc
      (eta * val) ^ 2 / eta = (eta * val ^ 2) * (eta / eta) := by ring
      _ = eta * val ^ 2 := by rw [div_self heta.ne', mul_one]
  rw [hcard]
  congr 1
  refine Finset.sum_congr rfl fun xx _ => ?_
  have hsum :
      (∑ yy : idx, ((‖((eta : ℂ) • matG) xx yy‖ ^ 2 / eta : ℝ) : ℂ) * (chi yy / chi xx)) =
        (eta : ℂ) * ∑ yy : idx, ((‖matG xx yy‖ ^ 2 : ℝ) : ℂ) * (chi yy / chi xx) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun yy _ => ?_
    rw [hY_entry xx yy, Complex.ofReal_mul, mul_assoc]
  rw [hsum]

private theorem rhs_final_bound {Ctor K1 K2 eps theta : ℝ}
    (hCtor : 0 < Ctor) (hK1 : 0 < K1) (hK2 : 0 < K2)
    (heps : 0 ≤ eps) (htheta : 0 ≤ theta) :
    Ctor * (√(K1 * (eps + theta)) + K1 * (eps + theta) + √(K2 * (eps + theta)) + eps + theta) ≤
      (Ctor * (√K1 + K1 + √K2 + 2)) * (√(eps + theta) + eps + theta) := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCtor.le
  rw [Real.sqrt_mul hK1.le, Real.sqrt_mul hK2.le]
  have hroot : 0 ≤ √(eps + theta) := Real.sqrt_nonneg _
  have hroot1 : 0 ≤ √K1 := Real.sqrt_nonneg _
  have hroot2 : 0 ≤ √K2 := Real.sqrt_nonneg _
  have hsum : 0 ≤ eps + theta := add_nonneg heps htheta
  nlinarith [mul_nonneg hroot1 hsum, mul_nonneg hroot2 hsum, mul_nonneg hK1.le hroot]

private theorem resolvent_diagonal_nonneg {idx : Type} [Fintype idx] [DecidableEq idx]
    (matH : Matrix idx idx ℂ) (hherm : matH.IsHermitian) (hbase : IsUnit matH) {height : ℝ} (hheight : 0 < height) (ii : idx) :
    0 ≤ ((matH - ((height : ℂ) * Complex.I) • (1 : Matrix idx idx ℂ))⁻¹ ii ii).im := by
  set matD := matH - ((height : ℂ) * Complex.I) • (1 : Matrix idx idx ℂ) with hD
  have hinj : IsUnit matD := by
    have hfactor : matD = (1 - ((height : ℂ) * Complex.I) • matH⁻¹) * matH := by
      rw [hD, sub_mul, one_mul, smul_mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hbase)]
    rw [hfactor]
    refine IsUnit.mul ?_ hbase
    have hconst : ((height : ℂ) * Complex.I) • matH⁻¹ = diagonal (fun _ : idx => (height : ℂ) * Complex.I) * matH⁻¹ := by
      ext row column
      simp [diagonal_mul]
    rw [hconst, isUnit_iff_isUnit_det]
    exact isUnit_det_one_sub_diag_mul matH⁻¹ hherm.inv _ fun _ => by simpa using hheight
  have hdet := (isUnit_iff_isUnit_det _).1 hinj
  have hstar : matDᴴ = matD + ((2 * height : ℝ) : ℂ) • Complex.I • (1 : Matrix idx idx ℂ) := by
    rw [hD, conjTranspose_sub, hherm.eq, conjTranspose_smul, conjTranspose_one, smul_smul, sub_add, ← sub_smul]
    congr 2
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hidentity : (matD⁻¹)ᴴ * (matDᴴ - matD) * matD⁻¹ = matD⁻¹ - (matD⁻¹)ᴴ := by
    have hstarinv : (matD⁻¹)ᴴ * matDᴴ = 1 := by
      rw [← conjTranspose_mul, mul_nonsing_inv _ hdet, conjTranspose_one]
    rw [mul_sub, sub_mul, hstarinv, one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hdet, mul_one]
  have hentry := congr_fun (congr_fun hidentity ii) ii
  have hleft : ((matD⁻¹)ᴴ * (matDᴴ - matD) * matD⁻¹) ii ii =
      ((2 * height * ∑ jj, ‖matD⁻¹ jj ii‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    rw [hstar, add_sub_cancel_left, smul_smul, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul]
    have hterm : ∀ jj, (matD⁻¹)ᴴ ii jj * matD⁻¹ jj ii = ((‖matD⁻¹ jj ii‖ ^ 2 : ℝ) : ℂ) := by
      intro jj
      rw [conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    push_cast
    ring
  rw [hleft, Matrix.sub_apply, conjTranspose_apply] at hentry
  have him := congrArg Complex.im hentry
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero,
    Complex.sub_im, Complex.star_def, Complex.conj_im] at him
  have hsum : 0 ≤ ∑ jj, ‖matD⁻¹ jj ii‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_nonneg hheight.le hsum]

/-- The mean over the sites of the error of the phase sums, for one potential. The loss `θ` per site
bounds the number of the sites that are not active, with their spectral weight at the height
`η Im ζ`. -/
theorem point_row (d : ℕ) (p P : ℝ) (hp : 0 < p) (hP : p ≤ P) : ∃ C : ℝ, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (L : ℕ) [NeZero L] (ε η E t₀ : ℝ) (r₀ ζ : ℂ) (v : (Fin d → ZMod L) → ℝ) (A : Finset (Fin d → ZMod L))
      (r : (Fin d → ZMod L) → ℂ), 0 ≤ ε → ε ≤ ε₀ → 0 < η → η ≤ t₀ → p ≤ r₀.im → ‖r₀‖ ≤ P → p ≤ ζ.im → ‖ζ‖ ≤ P → ‖r₀ - ζ‖ ≤ ε →
      r₀ = (∑ q : Fin d → ZMod L, gridPropagator E t₀ r₀ q) / (L : ℂ) ^ d → DampedPoint p P ε η E t₀ r₀ v A r →
      ∀ (k : Fin d → ZMod L) (θ : ℝ), 0 ≤ θ →
      ((Aᶜ).card : ℝ) + ∑ i ∈ Aᶜ, ((Fixed.torusMatrix v - (((η * ζ.im : ℝ) : ℂ) * Complex.I) • (1 : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ))⁻¹ i i).im ≤
        θ * (L : ℝ) ^ d →
      ((L : ℝ) ^ d)⁻¹ * ∑ x : Fin d → ZMod L, ‖(η : ℂ) * ∑ y : Fin d → ZMod L,
          ((‖(Fixed.torusMatrix v - ((η : ℂ) * ζ) • (1 : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ))⁻¹ x y‖ ^ 2 : ℝ) : ℂ) *
            (planeWave k y / planeWave k x) - ((1 - mTau (η / t₀) (gridSymbol E t₀ r₀ k).re : ℝ) : ℂ)‖ ≤
        C * (√(ε + θ) + ε + θ) := by
  obtain ⟨Ctrans, hCtrans_pos, htrans⟩ := transfer_matrix p P hp hP
  obtain ⟨Ctor, hCtor_pos, htor⟩ :=
    torus_row (p / 2) (2 * P) (by linarith only [hp]) (by linarith only [hp, hP])
  set K1 : ℝ := Ctrans * max 1 (8 * P / p)
  set K2 : ℝ := 128 + 8 * (3 * P / p ^ 2) ^ 2
  set Cfinal : ℝ := Ctor * (√K1 + K1 + √K2 + 2)
  set eps0 : ℝ := min (p / 2) (1 / 2)
  have hK1_pos : 0 < K1 := mul_pos hCtrans_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hK2_pos : 0 < K2 := by
    have hsq : 0 ≤ (3 * P / p ^ 2) ^ 2 := sq_nonneg _
    show 0 < 128 + 8 * (3 * P / p ^ 2) ^ 2
    linarith only [hsq]
  have hCfinal_pos : 0 < Cfinal := by
    have hsum : 0 < √K1 + K1 + √K2 + 2 := by
      have hs1 : 0 ≤ √K1 := Real.sqrt_nonneg _
      have hs2 : 0 ≤ √K2 := Real.sqrt_nonneg _
      linarith only [hK1_pos, hs1, hs2]
    exact mul_pos hCtor_pos hsum
  have heps0_pos : 0 < eps0 := lt_min (by linarith only [hp]) (by norm_num)
  refine ⟨Cfinal, hCfinal_pos, eps0, heps0_pos, ?_⟩
  intro lenL instL eps eta enE t0 r0 zeta pot act damp heps0 heps_le heta ht0 hr0_im hr0_norm
    hzeta_im hzeta_norm hr0_zeta hfix hdp kk theta htheta hloss_total
  have hcomplement_nonneg : 0 ≤ ∑ ii ∈ actᶜ, ((Fixed.torusMatrix pot - (((eta * zeta.im : ℝ) : ℂ) * Complex.I) •
      (1 : Matrix (Fin d → ZMod lenL) (Fin d → ZMod lenL) ℂ))⁻¹ ii ii).im :=
    Finset.sum_nonneg fun ii _ => resolvent_diagonal_nonneg _ (torusMatrix_isHermitian pot) hdp.unit
      (mul_pos heta (lt_of_lt_of_le hp hzeta_im)) ii
  have hmany : (actᶜ.card : ℝ) ≤ theta * (lenL : ℝ) ^ d := by linarith only [hcomplement_nonneg, hloss_total]
  have hloss : ∑ ii ∈ actᶜ, ((Fixed.torusMatrix pot - (((eta * zeta.im : ℝ) : ℂ) * Complex.I) •
      (1 : Matrix (Fin d → ZMod lenL) (Fin d → ZMod lenL) ℂ))⁻¹ ii ii).im ≤ theta * (lenL : ℝ) ^ d := by
    have hcount : (0 : ℝ) ≤ (actᶜ.card : ℝ) := Nat.cast_nonneg _
    linarith only [hcount, hloss_total]
  haveI : Nonempty (Fin d → ZMod lenL) := ⟨fun _ => 0⟩
  have heps_p2 : eps ≤ p / 2 := le_trans heps_le (min_le_left _ _)
  have heps_half : eps ≤ 1 / 2 := le_trans heps_le (min_le_right _ _)
  have heps_sq : eps ^ 2 ≤ eps := by
    calc
      eps ^ 2 = eps * eps := sq eps
      _ ≤ eps * 1 := mul_le_mul_of_nonneg_left (by linarith only [heps_half]) heps0
      _ = eps := mul_one eps
  have ht0_pos : 0 < t0 := lt_of_lt_of_le heta ht0
  have hr0_pos : 0 < r0.im := lt_of_lt_of_le hp hr0_im
  have hr0_im_le : r0.im ≤ P :=
    le_trans (le_trans (le_abs_self r0.im) (complex_abs_im_le r0)) hr0_norm
  have hcard : (Fintype.card (Fin d → ZMod lenL) : ℝ) = (lenL : ℝ) ^ d := card_torus d lenL
  have hLpos : (0 : ℝ) < (lenL : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos lenL)) d
  set matH : Matrix (Fin d → ZMod lenL) (Fin d → ZMod lenL) ℂ := Fixed.torusMatrix pot
  set matS : Matrix act act ℂ := dampedMatrix matH act damp eta
  set matG : Matrix (Fin d → ZMod lenL) (Fin d → ZMod lenL) ℂ :=
    (matH - ((eta : ℂ) * zeta) • (1 : Matrix (Fin d → ZMod lenL) (Fin d → ZMod lenL) ℂ))⁻¹
  set matY : Matrix (Fin d → ZMod lenL) (Fin d → ZMod lenL) ℂ := (eta : ℂ) • matG
  set pp : act → ℝ := fun ii => (damp ii).im
  set qq : act → ℝ := fun ii => (matS ii ii / (eta : ℂ)).im
  set matF : Matrix act act ℝ := fun ii jj => ‖matS ii jj‖ ^ 2 / eta
  set bb : ℝ := r0.im
  set tau : ℝ := eta / t0
  set sval : ℝ := (gridSymbol enE t0 r0 kk).re
  set cval : ℝ := 1 - mTau tau sval
  set rho : ℝ := (3 * P / p ^ 2) * eps
  have hH_sym : matH.IsSymm := torusMatrix_isSymm pot
  have hH_herm : matH.IsHermitian := torusMatrix_isHermitian pot
  have hH_unit : IsUnit matH := hdp.unit
  have hdim : ∀ ii ∈ act, 0 < (damp ii).im := fun ii hi => lt_of_lt_of_le hp (hdp.damping ii hi).1
  have hS_sym : matS.IsSymm := dampedMatrix_isSymm matH hH_herm hH_sym hH_unit act damp hdim eta
  have hF_sym : matF.IsSymm := by
    ext ii jj
    have h1 : matS jj ii = matS ii jj := by
      have htr := congr_fun (congr_fun (show matSᵀ = matS from hS_sym) ii) jj
      simpa [Matrix.transpose_apply] using htr
    change matF jj ii = matF ii jj
    simp only [matF, h1]
  have hF_pos : ∀ ii jj, 0 ≤ matF ii jj := fun ii jj => div_nonneg (sq_nonneg _) heta.le
  have hward_pt : ∀ ii : act, ∑ jj : act, ‖matS ii jj‖ ^ 2 / eta * pp jj = qq ii :=
    fun ii => dampedMatrix_ward matH hH_herm hH_sym hH_unit act damp hdim eta ii
  have hward : matF *ᵥ pp = qq := by
    funext ii
    simpa [Matrix.mulVec, dotProduct, matF] using hward_pt ii
  have hpp_diff : ∀ ii : act, |pp ii - bb| ≤ eps := by
    intro ii
    have hd := (hdp.damping ii.1 ii.2).2.2
    have him : pp ii - bb = (damp ii.1 - r0).im := by simp only [pp, bb, Complex.sub_im]
    rw [him]
    exact le_trans (complex_abs_im_le _) hd
  have hqq_diff : ∀ ii : act, |qq ii - bb| ≤ eps := by
    intro ii
    have hd := hdp.diagonal ii
    have him : qq ii - bb = (matS ii ii / (eta : ℂ) - r0).im := by
      simp only [qq, bb, Complex.sub_im]
    rw [him]
    exact le_trans (complex_abs_im_le _) hd
  have hpp_bounds : ∀ ii : act, p / 2 ≤ pp ii ∧ pp ii ≤ 2 * P := by
    intro ii
    have h1 : p ≤ pp ii := (hdp.damping ii.1 ii.2).1
    have h2 : pp ii ≤ P :=
      le_trans (le_trans (le_abs_self (damp ii.1).im) (complex_abs_im_le _))
        (hdp.damping ii.1 ii.2).2.1
    exact ⟨by linarith only [hp, h1], by linarith only [hp, hP, h2]⟩
  have hqq_bounds : ∀ ii : act, p / 2 ≤ qq ii ∧ qq ii ≤ 2 * P := by
    intro ii
    have hq := abs_le.mp (hqq_diff ii)
    exact ⟨by linarith only [hr0_im, heps_p2, hq.1],
      by linarith only [hp, hr0_im_le, heps_p2, hP, hq.2]⟩
  have hbb_lo : p / 2 ≤ bb := by linarith only [hp, hr0_im]
  have hbb_hi : bb ≤ 2 * P := by linarith only [hp, hP, hr0_im_le]
  have hpq : ∀ ii : act, |pp ii * qq ii - bb ^ 2| ≤ rho * bb ^ 2 := fun ii =>
    pq_diff_bound hp hP heps0 hr0_im hr0_im_le (by linarith only [hp, (hqq_bounds ii).1])
      (hqq_bounds ii).2 (hpp_diff ii) (hqq_diff ii)
  have hkerA : ∀ fn : act → ℝ, wardForm pp qq matF *ᵥ fn = 0 → ∀ ii jj, fn ii = fn jj :=
    wardForm_ker_of_scaled act matS damp heta pp qq matF (fun _ => rfl) (fun _ _ => rfl)
      hF_sym hward hdp.kernel
  obtain ⟨hF0_sym, hF0_pos, hF0_row, hF0_ker, _, hF0_wave⟩ :=
    free_kernel enE t0 r0 ht0_pos hr0_pos hfix
  have hsym_norm : ‖gridSymbol enE t0 r0 kk‖ ≤ 1 :=
    (eq_3_1_symbol enE t0 r0 ht0_pos hr0_pos hfix kk).2.2.2
  have hsval_mem : sval ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (le_trans (complex_abs_re_le _) hsym_norm)
  have htau_mem : tau ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos heta ht0_pos, (div_le_one ht0_pos).mpr ht0⟩
  have heps_mem : eps ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨heps0, heps_half⟩
  have hcompl_div : (actᶜ.card : ℝ) / (Fintype.card (Fin d → ZMod lenL) : ℝ) ≤ theta := by
    rw [hcard, div_le_iff₀ hLpos]
    exact hmany
  have htheta2 :
      (Fintype.card (Fin d → ZMod lenL) : ℝ)⁻¹ * ∑ ii : act,
        ‖∑ jj : act, ((‖matS ii jj‖ ^ 2 / eta * pp jj / qq ii : ℝ) : ℂ) *
            (planeWave kk jj / planeWave kk ii) - (cval : ℂ)‖ ^ 2 ≤ K2 * (eps + theta) := by
    rcases act.eq_empty_or_nonempty with hAct_empty | hAct_nonempty
    · have hzero : IsEmpty act := by rw [hAct_empty]; infer_instance
      rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      exact mul_nonneg hK2_pos.le (add_nonneg heps0 htheta)
    · have hrow_forms :=
        row_from_forms (freeKernel enE t0 r0) hF0_sym hF0_pos hF0_row hF0_ker act hAct_nonempty bb tau
          eps rho sval hr0_pos htau_mem heps_mem hsval_mem (planeWave kk) (planeWave_norm kk)
          (hF0_wave kk) pp qq matF (fun ii => by linarith only [hp, (hpp_bounds ii).1])
          (fun ii => by linarith only [hp, (hqq_bounds ii).1]) hF_sym hF_pos hward hpq hkerA hdp.form
      exact le_trans hrow_forms (theta2_arith p P heps0 heps_sq htheta hcompl_div)
  have hhsS : hsSq matS ≤ (2 * P / p) * eta * (lenL : ℝ) ^ d :=
    hsSq_damped_bound act matS pp qq hp hP heta (fun ii => (hdp.damping ii.1 ii.2).1)
      (fun ii => (hqq_bounds ii).2) hward_pt hcard
  have hdiff_r_zeta : ∀ ii ∈ act, ‖damp ii - zeta‖ ≤ 2 * eps := by
    intro ii hi
    have h1 := (hdp.damping ii hi).2.2
    calc
      ‖damp ii - zeta‖ = ‖(damp ii - r0) + (r0 - zeta)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖damp ii - r0‖ + ‖r0 - zeta‖ := norm_add_le _ _
      _ ≤ eps + eps := add_le_add h1 hr0_zeta
      _ = 2 * eps := (two_mul eps).symm
  have htr := htrans (Fin d → ZMod lenL) matH hH_herm hH_unit act damp zeta (2 * eps) eta heta
    (fun ii hi => ⟨(hdp.damping ii hi).1, (hdp.damping ii hi).2.1⟩) hzeta_im hzeta_norm hdiff_r_zeta
  have htheta1 :
      hsSq (matY - extendZero act matS) ≤
        K1 * (eps + theta) * eta * (Fintype.card (Fin d → ZMod lenL) : ℝ) := by
    rw [hcard]
    exact le_trans htr
      (theta1_arith hp hP hCtrans_pos heps0 heps_sq heta.le htheta hLpos.le hloss hhsS)
  have htor_res :=
    htor (Fin d → ZMod lenL) act matS matY pp qq (planeWave kk) bb cval eta eps theta
      (K1 * (eps + theta)) (K2 * (eps + theta)) heta heps0
      (mul_nonneg hK1_pos.le (add_nonneg heps0 htheta)) (mul_nonneg hK2_pos.le (add_nonneg heps0 htheta))
      hpp_bounds hqq_bounds hbb_lo hbb_hi (abs_one_sub_mTau_le_one htau_mem hsval_mem)
      hpp_diff hqq_diff (planeWave_norm kk) hward_pt
      (by rw [hcard]; exact hmany) htheta1 htheta2
  have hlhs_le :
      ((lenL : ℝ) ^ d)⁻¹ * ∑ xx : Fin d → ZMod lenL, ‖(eta : ℂ) * ∑ yy : Fin d → ZMod lenL,
          ((‖matG xx yy‖ ^ 2 : ℝ) : ℂ) * (planeWave kk yy / planeWave kk xx) - (cval : ℂ)‖ ≤
        Ctor * (√(K1 * (eps + theta)) + K1 * (eps + theta) + √(K2 * (eps + theta)) + eps + theta) := by
    rw [torus_lhs_eq matG (planeWave kk) eta cval ((lenL : ℝ) ^ d) heta hcard]
    exact htor_res
  exact le_trans hlhs_le (rhs_final_bound hCtor_pos hK1_pos hK2_pos heps0 htheta)

end AndersonDiffusion.Walk
