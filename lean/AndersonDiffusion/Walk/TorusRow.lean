-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements
public import AndersonDiffusion.Walk.Damped

/-!
# From the rows of the walk to the rows of the true resolvent on the torus

A deterministic comparison for one potential. If the damped matrix is close to `η` times the true
resolvent, as in (2.12), and the rows of the walk are close to a number `c` in the mean square, as
in (3.10), then the phase sums of the rows of the true resolvent are close to `c` in the mean.
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open Matrix

private lemma sum_on_active {siteType valType : Type*} [Fintype siteType] [AddCommMonoid valType]
    (active : Finset siteType) (fn : siteType → valType)
    (hZero : ∀ site, site ∉ active → fn site = 0) :
    ∑ site : siteType, fn site = ∑ idx : active, fn (idx : siteType) := by
  rw [Finset.sum_coe_sort active fn]
  symm
  exact Finset.sum_subset (Finset.subset_univ active) fun site _ hNot => hZero site hNot

private lemma sum_split_active {siteType : Type*} [Fintype siteType] [DecidableEq siteType]
    (active : Finset siteType) (fn : siteType → ℝ) :
    ∑ site : siteType, fn site =
      (∑ idx : active, fn (idx : siteType)) + ∑ site ∈ activeᶜ, fn site := by
  rw [Finset.sum_coe_sort active fn, Finset.compl_eq_univ_sdiff, add_comm]
  exact (Finset.sum_sdiff (Finset.subset_univ active)).symm

private lemma sum_mul_sq_le {idxType : Type*} (finset : Finset idxType) (fnA fnB : idxType → ℝ) :
    (∑ idx ∈ finset, fnA idx * fnB idx) ^ 2 ≤
      (∑ idx ∈ finset, fnA idx ^ 2) * (∑ idx ∈ finset, fnB idx ^ 2) := by
  have hNonneg :
      0 ≤ ∑ idx1 ∈ finset, ∑ idx2 ∈ finset, (fnA idx1 * fnB idx2 - fnA idx2 * fnB idx1) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hInner : ∀ idx1 ∈ finset,
      ∑ idx2 ∈ finset, (fnA idx1 * fnB idx2 - fnA idx2 * fnB idx1) ^ 2 =
        fnA idx1 ^ 2 * (∑ idx2 ∈ finset, fnB idx2 ^ 2) -
          (2 * fnA idx1 * fnB idx1) * (∑ idx2 ∈ finset, fnA idx2 * fnB idx2) +
          fnB idx1 ^ 2 * (∑ idx2 ∈ finset, fnA idx2 ^ 2) := by
    intro idx1 _
    have hPoint : ∀ idx2 ∈ finset,
        (fnA idx1 * fnB idx2 - fnA idx2 * fnB idx1) ^ 2 =
          fnA idx1 ^ 2 * fnB idx2 ^ 2 -
            (2 * fnA idx1 * fnB idx1) * (fnA idx2 * fnB idx2) +
            fnB idx1 ^ 2 * fnA idx2 ^ 2 := by
      intro idx2 _
      ring
    rw [Finset.sum_congr rfl hPoint, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hExpand :
      ∑ idx1 ∈ finset, ∑ idx2 ∈ finset, (fnA idx1 * fnB idx2 - fnA idx2 * fnB idx1) ^ 2 =
        2 * ((∑ idx ∈ finset, fnA idx ^ 2) * (∑ idx ∈ finset, fnB idx ^ 2) -
          (∑ idx ∈ finset, fnA idx * fnB idx) ^ 2) := by
    rw [Finset.sum_congr rfl hInner, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    have hTwo :
        ∑ idx1 ∈ finset, 2 * fnA idx1 * fnB idx1 =
          2 * ∑ idx1 ∈ finset, fnA idx1 * fnB idx1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx1 _ => by ring
    rw [hTwo]
    ring
  linarith

private lemma sum_mul_le_sqrt_mul_sqrt {idxType : Type*} (finset : Finset idxType)
    (fnA fnB : idxType → ℝ) (hA : ∀ idx ∈ finset, 0 ≤ fnA idx)
    (hB : ∀ idx ∈ finset, 0 ≤ fnB idx) :
    ∑ idx ∈ finset, fnA idx * fnB idx ≤
      √(∑ idx ∈ finset, fnA idx ^ 2) * √(∑ idx ∈ finset, fnB idx ^ 2) := by
  have hNonneg : 0 ≤ ∑ idx ∈ finset, fnA idx * fnB idx :=
    Finset.sum_nonneg fun idx hMem => mul_nonneg (hA idx hMem) (hB idx hMem)
  have hSumANonneg : 0 ≤ ∑ idx ∈ finset, fnA idx ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    ∑ idx ∈ finset, fnA idx * fnB idx
        = √((∑ idx ∈ finset, fnA idx * fnB idx) ^ 2) := (Real.sqrt_sq hNonneg).symm
    _ ≤ √((∑ idx ∈ finset, fnA idx ^ 2) * (∑ idx ∈ finset, fnB idx ^ 2)) :=
        Real.sqrt_le_sqrt (sum_mul_sq_le finset fnA fnB)
    _ = √(∑ idx ∈ finset, fnA idx ^ 2) * √(∑ idx ∈ finset, fnB idx ^ 2) :=
        Real.sqrt_mul hSumANonneg _

private lemma hsSq_nonneg {rowType colType : Type*} [Fintype rowType] [Fintype colType]
    (mat : Matrix rowType colType ℂ) : 0 ≤ hsSq mat :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sqrt_hsSq_add_le {rowType colType : Type*} [Fintype rowType] [Fintype colType]
    (matA matB : Matrix rowType colType ℂ) :
    √(hsSq (matA + matB)) ≤ √(hsSq matA) + √(hsSq matB) := by
  have hCross :
      ∑ row : rowType, ∑ col : colType, ‖matA row col‖ * ‖matB row col‖ ≤
        √(hsSq matA) * √(hsSq matB) := by
    calc
      ∑ row : rowType, ∑ col : colType, ‖matA row col‖ * ‖matB row col‖
          ≤ ∑ row : rowType,
              √(∑ col : colType, ‖matA row col‖ ^ 2) *
                √(∑ col : colType, ‖matB row col‖ ^ 2) :=
            Finset.sum_le_sum fun row _ =>
              sum_mul_le_sqrt_mul_sqrt Finset.univ
                (fun col => ‖matA row col‖) (fun col => ‖matB row col‖)
                (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
      _ ≤ √(∑ row : rowType, √(∑ col : colType, ‖matA row col‖ ^ 2) ^ 2) *
            √(∑ row : rowType, √(∑ col : colType, ‖matB row col‖ ^ 2) ^ 2) :=
            sum_mul_le_sqrt_mul_sqrt Finset.univ
              (fun row => √(∑ col : colType, ‖matA row col‖ ^ 2))
              (fun row => √(∑ col : colType, ‖matB row col‖ ^ 2))
              (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _)
      _ = √(hsSq matA) * √(hsSq matB) := by
            have hEqA :
                ∑ row : rowType, √(∑ col : colType, ‖matA row col‖ ^ 2) ^ 2 = hsSq matA := by
              unfold hsSq
              refine Finset.sum_congr rfl fun row _ =>
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have hEqB :
                ∑ row : rowType, √(∑ col : colType, ‖matB row col‖ ^ 2) ^ 2 = hsSq matB := by
              unfold hsSq
              refine Finset.sum_congr rfl fun row _ =>
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            rw [hEqA, hEqB]
  have hSqBound : hsSq (matA + matB) ≤ (√(hsSq matA) + √(hsSq matB)) ^ 2 := by
    have hPoint :
        hsSq (matA + matB) ≤
          hsSq matA + 2 * (∑ row : rowType, ∑ col : colType, ‖matA row col‖ * ‖matB row col‖) +
            hsSq matB := by
      unfold hsSq
      have hTerm : ∀ (row : rowType) (col : colType),
          ‖(matA + matB) row col‖ ^ 2 ≤
            ‖matA row col‖ ^ 2 + 2 * (‖matA row col‖ * ‖matB row col‖) + ‖matB row col‖ ^ 2 := by
        intro row col
        have hNorm : ‖(matA + matB) row col‖ ≤ ‖matA row col‖ + ‖matB row col‖ := by
          simpa [Matrix.add_apply] using norm_add_le (matA row col) (matB row col)
        nlinarith [norm_nonneg ((matA + matB) row col), norm_nonneg (matA row col),
          norm_nonneg (matB row col)]
      calc
        ∑ row : rowType, ∑ col : colType, ‖(matA + matB) row col‖ ^ 2
            ≤ ∑ row : rowType, ∑ col : colType,
                (‖matA row col‖ ^ 2 + 2 * (‖matA row col‖ * ‖matB row col‖) +
                  ‖matB row col‖ ^ 2) :=
              Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun col _ => hTerm row col
        _ = (∑ row : rowType, ∑ col : colType, ‖matA row col‖ ^ 2) +
              2 * (∑ row : rowType, ∑ col : colType, ‖matA row col‖ * ‖matB row col‖) +
              (∑ row : rowType, ∑ col : colType, ‖matB row col‖ ^ 2) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hRhsSq :
        (√(hsSq matA) + √(hsSq matB)) ^ 2 =
          hsSq matA + 2 * (√(hsSq matA) * √(hsSq matB)) + hsSq matB := by
      calc
        (√(hsSq matA) + √(hsSq matB)) ^ 2
            = √(hsSq matA) ^ 2 + 2 * (√(hsSq matA) * √(hsSq matB)) + √(hsSq matB) ^ 2 := by ring
        _ = hsSq matA + 2 * (√(hsSq matA) * √(hsSq matB)) + hsSq matB := by
            rw [Real.sq_sqrt (hsSq_nonneg matA), Real.sq_sqrt (hsSq_nonneg matB)]
    linarith
  calc
    √(hsSq (matA + matB)) ≤ √((√(hsSq matA) + √(hsSq matB)) ^ 2) := Real.sqrt_le_sqrt hSqBound
    _ = √(hsSq matA) + √(hsSq matB) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma extendZero_apply_mem {sites : Type} [DecidableEq sites]
    (active : Finset sites) (matS : Matrix active active ℂ) (idx jdx : active) :
    extendZero active matS (idx : sites) (jdx : sites) = matS idx jdx := by
  unfold extendZero
  rw [dif_pos ⟨idx.2, jdx.2⟩]

private lemma extendZero_apply_not_mem_left {sites : Type} [DecidableEq sites]
    (active : Finset sites) (matS : Matrix active active ℂ) {site nbr : sites}
    (hNot : site ∉ active) :
    extendZero active matS site nbr = 0 := by
  unfold extendZero
  exact dif_neg fun hPair => hNot hPair.1

private lemma extendZero_apply_not_mem_right {sites : Type} [DecidableEq sites]
    (active : Finset sites) (matS : Matrix active active ℂ) {site nbr : sites}
    (hNot : nbr ∉ active) :
    extendZero active matS site nbr = 0 := by
  unfold extendZero
  exact dif_neg fun hPair => hNot hPair.2

private lemma hsSq_extendZero {sites : Type} [Fintype sites] [DecidableEq sites]
    (active : Finset sites) (matS : Matrix active active ℂ) :
    hsSq (extendZero active matS) = hsSq matS := by
  unfold hsSq
  rw [sum_on_active active (fun site => ∑ nbr : sites, ‖extendZero active matS site nbr‖ ^ 2)]
  · refine Finset.sum_congr rfl fun idx _ => ?_
    rw [sum_on_active active (fun nbr => ‖extendZero active matS (idx : sites) nbr‖ ^ 2)]
    · refine Finset.sum_congr rfl fun jdx _ => ?_
      rw [extendZero_apply_mem]
    · intro nbr hNot
      rw [extendZero_apply_not_mem_right active matS hNot]
      simp
  · intro site hNot
    refine Finset.sum_eq_zero fun nbr _ => ?_
    rw [extendZero_apply_not_mem_left active matS hNot]
    simp

private lemma norm_ofReal_eq_abs (val : ℝ) : ‖(val : ℂ)‖ = |val| := by
  simp [Real.norm_eq_abs]

/-- `Y` is `η` times the true resolvent and `S` the damped matrix, `F = |S|²/η` the active kernel. If `Y` is close to `S` in the
Hilbert--Schmidt norm, most sites are active, the dampings and the diagonal of the damped resolvent are close to `b`, and the
rows of the walk are close to `c` in the mean square, then the phase sums of the rows of `|Y|²/η` are close to `c` in the mean. -/
theorem torus_row (p P : ℝ) (hp : 0 < p) (hP : p ≤ P) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n] (A : Finset n) (S : Matrix A A ℂ) (Y : Matrix n n ℂ)
      (pp q : A → ℝ) (χ : n → ℂ) (b c η ω δ θ₁ θ₂ : ℝ), 0 < η → 0 ≤ ω → 0 ≤ θ₁ → 0 ≤ θ₂ →
      (∀ i, p ≤ pp i ∧ pp i ≤ P) → (∀ i, p ≤ q i ∧ q i ≤ P) → p ≤ b → b ≤ P → |c| ≤ 1 →
      (∀ i, |pp i - b| ≤ ω) → (∀ i, |q i - b| ≤ ω) → (∀ x, ‖χ x‖ = 1) →
      (∀ i, ∑ j, ‖S i j‖ ^ 2 / η * pp j = q i) → (Aᶜ.card : ℝ) ≤ δ * Fintype.card n →
      hsSq (Y - extendZero A S) ≤ θ₁ * η * Fintype.card n →
      (Fintype.card n : ℝ)⁻¹ * ∑ i : A, ‖∑ j : A, ((‖S i j‖ ^ 2 / η * pp j / q i : ℝ) : ℂ) * (χ j / χ i) - (c : ℂ)‖ ^ 2 ≤ θ₂ →
      (Fintype.card n : ℝ)⁻¹ * ∑ x, ‖∑ y, ((‖Y x y‖ ^ 2 / η : ℝ) : ℂ) * (χ y / χ x) - (c : ℂ)‖ ≤
        C * (√θ₁ + θ₁ + √θ₂ + ω + δ) := by
  have hPPos : 0 < P := lt_of_lt_of_le hp hP
  refine ⟨1 + 2 * (P / p) + 2 * (P / p) / p, by positivity, ?_⟩
  intro sites instFin instDec instNon active matS matY vecP vecQ phase center targetVal
    scale errOmega errDelta errTheta1 errTheta2 hEta hOmega hTheta1 _hTheta2 hVecP hVecQ
    _hCenterLo _hCenterHi hTarget hDiffP hDiffQ hPhase hWard hComplCard hHsDiff hWalkL2
  let cardN : ℝ := (Fintype.card sites : ℝ)
  have hCardPos : 0 < cardN := Nat.cast_pos.mpr Fintype.card_pos
  have hDeltaNonneg : 0 ≤ errDelta := by
    have hZeroLe : (0 : ℝ) ≤ errDelta * cardN := le_trans (Nat.cast_nonneg _) hComplCard
    nlinarith
  let matX : Matrix sites sites ℂ := extendZero active matS
  have hX_mem (idx jdx : active) : matX (idx : sites) (jdx : sites) = matS idx jdx :=
    extendZero_apply_mem active matS idx jdx
  have hX_not_left {site nbr : sites} (hNot : site ∉ active) : matX site nbr = 0 :=
    extendZero_apply_not_mem_left active matS hNot
  have hX_not_right {site nbr : sites} (hNot : nbr ∉ active) : matX site nbr = 0 :=
    extendZero_apply_not_mem_right active matS hNot
  let rowY (site : sites) : ℂ :=
    ∑ nbr : sites, ((‖matY site nbr‖ ^ 2 / scale : ℝ) : ℂ) * (phase nbr / phase site)
  let rowX (site : sites) : ℂ :=
    ∑ nbr : sites, ((‖matX site nbr‖ ^ 2 / scale : ℝ) : ℂ) * (phase nbr / phase site)
  let phi (idx : active) : ℂ :=
    ∑ jdx : active, ((‖matS idx jdx‖ ^ 2 / scale * vecP jdx / vecQ idx : ℝ) : ℂ) *
      (phase jdx / phase idx)
  let errVec (idx : active) : ℝ := ‖phi idx - (targetVal : ℂ)‖
  let constC : ℝ := 1 + 2 * (P / p) + 2 * (P / p) / p
  have hRowDivBound (idx : active) : ∑ jdx : active, ‖matS idx jdx‖ ^ 2 / scale ≤ P / p := by
    rw [le_div_iff₀ hp, Finset.sum_mul]
    calc
      ∑ jdx : active, ‖matS idx jdx‖ ^ 2 / scale * p
          ≤ ∑ jdx : active, ‖matS idx jdx‖ ^ 2 / scale * vecP jdx :=
            Finset.sum_le_sum fun jdx _ =>
              mul_le_mul_of_nonneg_left (hVecP jdx).1 (by positivity)
      _ = vecQ idx := hWard idx
      _ ≤ P := (hVecQ idx).2
  have hRowSqBound (idx : active) : ∑ jdx : active, ‖matS idx jdx‖ ^ 2 ≤ scale * (P / p) := by
    have hDiv : (∑ jdx : active, ‖matS idx jdx‖ ^ 2) / scale ≤ P / p := by
      rw [Finset.sum_div]
      exact hRowDivBound idx
    rw [mul_comm]
    exact (div_le_iff₀ hEta).mp hDiv
  have hHsX : hsSq matX ≤ scale * cardN * (P / p) := by
    have hCardLe : (active.card : ℝ) ≤ cardN := Nat.cast_le.mpr (Finset.card_le_univ active)
    calc
      hsSq matX = hsSq matS := hsSq_extendZero active matS
      _ = ∑ idx : active, ∑ jdx : active, ‖matS idx jdx‖ ^ 2 := rfl
      _ ≤ ∑ _idx : active, scale * (P / p) := Finset.sum_le_sum fun idx _ => hRowSqBound idx
      _ = (active.card : ℝ) * (scale * (P / p)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ cardN * (scale * (P / p)) := mul_le_mul_of_nonneg_right hCardLe (by positivity)
      _ = scale * cardN * (P / p) := by ring
  have hRatioGeOne : (1 : ℝ) ≤ P / p := by
    rw [le_div_iff₀ hp]
    linarith
  have hSqrtRatio : √(P / p) ≤ P / p := by
    have hSq : P / p ≤ (P / p) ^ 2 := by nlinarith
    calc
      √(P / p) ≤ √((P / p) ^ 2) := Real.sqrt_le_sqrt hSq
      _ = P / p := Real.sqrt_sq (by positivity)
  have hSqrtX : √(hsSq matX) ≤ (P / p) * √(scale * cardN) := by
    calc
      √(hsSq matX) ≤ √(scale * cardN * (P / p)) := Real.sqrt_le_sqrt hHsX
      _ = √((P / p) * (scale * cardN)) := by congr 1; ring
      _ = √(P / p) * √(scale * cardN) := Real.sqrt_mul (by positivity) _
      _ ≤ (P / p) * √(scale * cardN) :=
          mul_le_mul_of_nonneg_right hSqrtRatio (Real.sqrt_nonneg _)
  have hSqrtDiff : √(hsSq (matY - matX)) ≤ √errTheta1 * √(scale * cardN) := by
    calc
      √(hsSq (matY - matX)) ≤ √(errTheta1 * scale * cardN) := Real.sqrt_le_sqrt hHsDiff
      _ = √(errTheta1 * (scale * cardN)) := by congr 1; ring
      _ = √errTheta1 * √(scale * cardN) := Real.sqrt_mul hTheta1 _
  have hSqrtY : √(hsSq matY) ≤ √(hsSq matX) + √(hsSq (matY - matX)) := by
    have hAdd : matX + (matY - matX) = matY := by abel
    have hTri := sqrt_hsSq_add_le matX (matY - matX)
    rwa [hAdd] at hTri
  have hSqrtSum :
      √(hsSq matY) + √(hsSq matX) ≤ (2 * (P / p) + √errTheta1) * √(scale * cardN) := by
    linarith
  have hDiffYXPoint (site : sites) :
      ‖rowY site - rowX site‖ ≤
        ∑ nbr : sites, |‖matY site nbr‖ ^ 2 - ‖matX site nbr‖ ^ 2| / scale := by
    have hSub :
        rowY site - rowX site =
          ∑ nbr : sites, (((‖matY site nbr‖ ^ 2 - ‖matX site nbr‖ ^ 2) / scale : ℝ) : ℂ) *
            (phase nbr / phase site) := by
      dsimp only [rowY, rowX]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun nbr _ => ?_
      push_cast
      ring
    rw [hSub]
    calc
      ‖∑ nbr : sites, (((‖matY site nbr‖ ^ 2 - ‖matX site nbr‖ ^ 2) / scale : ℝ) : ℂ) *
          (phase nbr / phase site)‖
          ≤ ∑ nbr : sites,
              ‖(((‖matY site nbr‖ ^ 2 - ‖matX site nbr‖ ^ 2) / scale : ℝ) : ℂ) *
                (phase nbr / phase site)‖ := norm_sum_le _ _
      _ = ∑ nbr : sites, |‖matY site nbr‖ ^ 2 - ‖matX site nbr‖ ^ 2| / scale := by
          refine Finset.sum_congr rfl fun nbr _ => ?_
          have hPhaseOne : ‖phase nbr / phase site‖ = 1 := by
            rw [norm_div, hPhase nbr, hPhase site, div_one]
          rw [norm_mul, hPhaseOne, mul_one]
          have hNormReal :
              ‖(((‖matY site nbr‖ ^ 2 - ‖matX site nbr‖ ^ 2) / scale : ℝ) : ℂ)‖ =
                |(‖matY site nbr‖ ^ 2 - ‖matX site nbr‖ ^ 2) / scale| :=
            norm_ofReal_eq_abs _
          rw [hNormReal, abs_div, abs_of_pos hEta]
  have hDiffYXSum :
      cardN⁻¹ * ∑ site : sites, ‖rowY site - rowX site‖ ≤
        2 * (P / p) * √errTheta1 + errTheta1 := by
    have hSumLe :
        ∑ site : sites, ‖rowY site - rowX site‖ ≤
          cardN * (2 * (P / p) * √errTheta1 + errTheta1) := by
      have hDouble :
          ∑ site : sites, ∑ nbr : sites, |‖matY site nbr‖ ^ 2 - ‖matX site nbr‖ ^ 2| ≤
            scale * cardN * (2 * (P / p) * √errTheta1 + errTheta1) := by
        calc
          ∑ site : sites, ∑ nbr : sites, |‖matY site nbr‖ ^ 2 - ‖matX site nbr‖ ^ 2|
              ≤ √(hsSq (matY - matX)) * (√(hsSq matY) + √(hsSq matX)) :=
                eq_2_13_step matY matX
          _ ≤ (√errTheta1 * √(scale * cardN)) *
                ((2 * (P / p) + √errTheta1) * √(scale * cardN)) :=
                mul_le_mul hSqrtDiff hSqrtSum (by positivity) (by positivity)
          _ = √(scale * cardN) ^ 2 * (2 * (P / p) * √errTheta1 + √errTheta1 ^ 2) := by ring
          _ = scale * cardN * (2 * (P / p) * √errTheta1 + errTheta1) := by
                rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hTheta1]
      calc
        ∑ site : sites, ‖rowY site - rowX site‖
            ≤ ∑ site : sites, ∑ nbr : sites,
                |‖matY site nbr‖ ^ 2 - ‖matX site nbr‖ ^ 2| / scale :=
              Finset.sum_le_sum fun site _ => hDiffYXPoint site
        _ = (∑ site : sites, ∑ nbr : sites,
                |‖matY site nbr‖ ^ 2 - ‖matX site nbr‖ ^ 2|) / scale := by
              simp_rw [← Finset.sum_div]
        _ ≤ (scale * cardN * (2 * (P / p) * √errTheta1 + errTheta1)) / scale :=
              div_le_div_of_nonneg_right hDouble hEta.le
        _ = cardN * (2 * (P / p) * √errTheta1 + errTheta1) := by
              rw [div_eq_iff hEta.ne']
              ring
    calc
      cardN⁻¹ * ∑ site : sites, ‖rowY site - rowX site‖
          ≤ cardN⁻¹ * (cardN * (2 * (P / p) * √errTheta1 + errTheta1)) :=
            mul_le_mul_of_nonneg_left hSumLe (inv_nonneg.mpr hCardPos.le)
      _ = (cardN⁻¹ * cardN) * (2 * (P / p) * √errTheta1 + errTheta1) := by ring
      _ = 2 * (P / p) * √errTheta1 + errTheta1 := by
            rw [inv_mul_cancel₀ hCardPos.ne', one_mul]
  have hComplTerm : ∀ site ∈ activeᶜ, ‖rowX site - (targetVal : ℂ)‖ ≤ 1 := by
    intro site hMemCompl
    have hNotMem : site ∉ active := Finset.mem_compl.mp hMemCompl
    have hRowZero : rowX site = 0 := by
      refine Finset.sum_eq_zero fun nbr _ => ?_
      rw [hX_not_left hNotMem]
      simp
    rw [hRowZero, zero_sub, norm_neg]
    have hNormTarget : ‖(targetVal : ℂ)‖ = |targetVal| := by simp [Real.norm_eq_abs]
    rw [hNormTarget]
    exact hTarget
  have hComplSum : cardN⁻¹ * ∑ site ∈ activeᶜ, ‖rowX site - (targetVal : ℂ)‖ ≤ errDelta := by
    have hSumLe : ∑ site ∈ activeᶜ, ‖rowX site - (targetVal : ℂ)‖ ≤ errDelta * cardN := by
      calc
        ∑ site ∈ activeᶜ, ‖rowX site - (targetVal : ℂ)‖
            ≤ ∑ _site ∈ activeᶜ, (1 : ℝ) := Finset.sum_le_sum hComplTerm
        _ = (activeᶜ.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ errDelta * cardN := hComplCard
    calc
      cardN⁻¹ * ∑ site ∈ activeᶜ, ‖rowX site - (targetVal : ℂ)‖
          ≤ cardN⁻¹ * (errDelta * cardN) :=
            mul_le_mul_of_nonneg_left hSumLe (inv_nonneg.mpr hCardPos.le)
      _ = errDelta * (cardN⁻¹ * cardN) := by ring
      _ = errDelta := by rw [inv_mul_cancel₀ hCardPos.ne', mul_one]
  have hRowXActive (idx : active) :
      rowX (idx : sites) =
        ∑ jdx : active, ((‖matS idx jdx‖ ^ 2 / scale : ℝ) : ℂ) * (phase jdx / phase idx) := by
    dsimp only [rowX]
    rw [sum_on_active active
      (fun nbr => ((‖matX (idx : sites) nbr‖ ^ 2 / scale : ℝ) : ℂ) *
        (phase nbr / phase (idx : sites)))]
    · refine Finset.sum_congr rfl fun jdx _ => ?_
      rw [hX_mem]
    · intro nbr hNot
      rw [hX_not_right hNot]
      simp
  have hActiveDiffBound (idx : active) :
      ‖rowX (idx : sites) - phi idx‖ ≤ (2 * (P / p) / p) * errOmega := by
    rw [hRowXActive idx]
    have hSubEq :
        (∑ jdx : active, ((‖matS idx jdx‖ ^ 2 / scale : ℝ) : ℂ) * (phase jdx / phase idx)) -
          phi idx =
        ∑ jdx : active, ((‖matS idx jdx‖ ^ 2 / scale * (1 - vecP jdx / vecQ idx) : ℝ) : ℂ) *
          (phase jdx / phase idx) := by
      dsimp only [phi]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun jdx _ => ?_
      push_cast
      ring
    rw [hSubEq]
    have hQPos : 0 < vecQ idx := lt_of_lt_of_le hp (hVecQ idx).1
    calc
      ‖∑ jdx : active, ((‖matS idx jdx‖ ^ 2 / scale * (1 - vecP jdx / vecQ idx) : ℝ) : ℂ) *
          (phase jdx / phase idx)‖
          ≤ ∑ jdx : active,
              ‖((‖matS idx jdx‖ ^ 2 / scale * (1 - vecP jdx / vecQ idx) : ℝ) : ℂ) *
                (phase jdx / phase idx)‖ := norm_sum_le _ _
      _ ≤ ∑ jdx : active, (‖matS idx jdx‖ ^ 2 / scale) * (2 * errOmega / p) := by
          refine Finset.sum_le_sum fun jdx _ => ?_
          have hPhaseOne : ‖phase (jdx : sites) / phase (idx : sites)‖ = 1 := by
            rw [norm_div, hPhase, hPhase, div_one]
          rw [norm_mul, hPhaseOne, mul_one]
          have hNormReal :
              ‖((‖matS idx jdx‖ ^ 2 / scale * (1 - vecP jdx / vecQ idx) : ℝ) : ℂ)‖ =
                |‖matS idx jdx‖ ^ 2 / scale * (1 - vecP jdx / vecQ idx)| :=
            norm_ofReal_eq_abs _
          rw [hNormReal, abs_mul, abs_of_nonneg (by positivity)]
          have hDiffPQ : |vecQ idx - vecP jdx| ≤ 2 * errOmega := by
            have hQBound := abs_le.mp (hDiffQ idx)
            have hPBound := abs_le.mp (hDiffP jdx)
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hRelErr : |1 - vecP jdx / vecQ idx| ≤ 2 * errOmega / p := by
            have hEq : 1 - vecP jdx / vecQ idx = (vecQ idx - vecP jdx) / vecQ idx := by
              rw [eq_div_iff hQPos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hQPos.ne']
            rw [hEq, abs_div, abs_of_pos hQPos, div_le_div_iff₀ hQPos hp]
            nlinarith [(hVecQ idx).1]
          exact mul_le_mul_of_nonneg_left hRelErr (by positivity)
      _ = (∑ jdx : active, ‖matS idx jdx‖ ^ 2 / scale) * (2 * errOmega / p) := by
          rw [← Finset.sum_mul]
      _ ≤ (P / p) * (2 * errOmega / p) :=
          mul_le_mul_of_nonneg_right (hRowDivBound idx) (by positivity)
      _ = (2 * (P / p) / p) * errOmega := by ring
  have hActiveDiffSum :
      cardN⁻¹ * ∑ idx : active, ‖rowX (idx : sites) - phi idx‖ ≤ (2 * (P / p) / p) * errOmega := by
    have hSumLe : ∑ idx : active, ‖rowX (idx : sites) - phi idx‖ ≤
        cardN * ((2 * (P / p) / p) * errOmega) := by
      have hCardLe : (active.card : ℝ) ≤ cardN := Nat.cast_le.mpr (Finset.card_le_univ active)
      calc
        ∑ idx : active, ‖rowX (idx : sites) - phi idx‖
            ≤ ∑ _idx : active, (2 * (P / p) / p) * errOmega :=
              Finset.sum_le_sum fun idx _ => hActiveDiffBound idx
        _ = (active.card : ℝ) * ((2 * (P / p) / p) * errOmega) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ cardN * ((2 * (P / p) / p) * errOmega) :=
              mul_le_mul_of_nonneg_right hCardLe (by positivity)
    calc
      cardN⁻¹ * ∑ idx : active, ‖rowX (idx : sites) - phi idx‖
          ≤ cardN⁻¹ * (cardN * ((2 * (P / p) / p) * errOmega)) :=
            mul_le_mul_of_nonneg_left hSumLe (inv_nonneg.mpr hCardPos.le)
      _ = (cardN⁻¹ * cardN) * ((2 * (P / p) / p) * errOmega) := by ring
      _ = (2 * (P / p) / p) * errOmega := by rw [inv_mul_cancel₀ hCardPos.ne', one_mul]
  have hCS : (∑ idx : active, errVec idx) ^ 2 ≤
      (∑ idx : active, errVec idx ^ 2) * (active.card : ℝ) := by
    have hBase := sum_mul_sq_le (Finset.univ : Finset active) errVec (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul] at hBase
    exact hBase
  have hWalkL1Sq : (cardN⁻¹ * ∑ idx : active, errVec idx) ^ 2 ≤ errTheta2 := by
    have hSumNonneg : 0 ≤ ∑ idx : active, errVec idx ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hCardLe : (active.card : ℝ) ≤ cardN := Nat.cast_le.mpr (Finset.card_le_univ active)
    have hCSN : (∑ idx : active, errVec idx) ^ 2 ≤
        (∑ idx : active, errVec idx ^ 2) * cardN :=
      le_trans hCS (mul_le_mul_of_nonneg_left hCardLe hSumNonneg)
    calc
      (cardN⁻¹ * ∑ idx : active, errVec idx) ^ 2
          = (cardN⁻¹) ^ 2 * (∑ idx : active, errVec idx) ^ 2 := by ring
      _ ≤ (cardN⁻¹) ^ 2 * ((∑ idx : active, errVec idx ^ 2) * cardN) :=
          mul_le_mul_of_nonneg_left hCSN (sq_nonneg _)
      _ = cardN⁻¹ * (∑ idx : active, errVec idx ^ 2) * (cardN⁻¹ * cardN) := by ring
      _ = cardN⁻¹ * ∑ idx : active, errVec idx ^ 2 := by
          rw [inv_mul_cancel₀ hCardPos.ne', mul_one]
      _ ≤ errTheta2 := hWalkL2
  have hWalkL1 : cardN⁻¹ * ∑ idx : active, errVec idx ≤ √errTheta2 := by
    have hNonneg : 0 ≤ cardN⁻¹ * ∑ idx : active, errVec idx :=
      mul_nonneg (inv_nonneg.mpr hCardPos.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    calc
      cardN⁻¹ * ∑ idx : active, errVec idx
          = √((cardN⁻¹ * ∑ idx : active, errVec idx) ^ 2) := (Real.sqrt_sq hNonneg).symm
      _ ≤ √errTheta2 := Real.sqrt_le_sqrt hWalkL1Sq
  have hTriTotal :
      ∑ site : sites, ‖rowY site - (targetVal : ℂ)‖ ≤
        (∑ site : sites, ‖rowY site - rowX site‖) +
          (∑ site : sites, ‖rowX site - (targetVal : ℂ)‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun site _ => ?_
    calc
      ‖rowY site - (targetVal : ℂ)‖
          = ‖(rowY site - rowX site) + (rowX site - (targetVal : ℂ))‖ := by
              rw [sub_add_sub_cancel]
      _ ≤ ‖rowY site - rowX site‖ + ‖rowX site - (targetVal : ℂ)‖ := norm_add_le _ _
  have hSplitX :
      ∑ site : sites, ‖rowX site - (targetVal : ℂ)‖ =
        (∑ idx : active, ‖rowX (idx : sites) - (targetVal : ℂ)‖) +
          ∑ site ∈ activeᶜ, ‖rowX site - (targetVal : ℂ)‖ :=
    sum_split_active active fun site => ‖rowX site - (targetVal : ℂ)‖
  have hTriActive :
      ∑ idx : active, ‖rowX (idx : sites) - (targetVal : ℂ)‖ ≤
        (∑ idx : active, ‖rowX (idx : sites) - phi idx‖) +
          ∑ idx : active, errVec idx := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun idx _ => ?_
    calc
      ‖rowX (idx : sites) - (targetVal : ℂ)‖
          = ‖(rowX (idx : sites) - phi idx) + (phi idx - (targetVal : ℂ))‖ := by
              rw [sub_add_sub_cancel]
      _ ≤ ‖rowX (idx : sites) - phi idx‖ + errVec idx := norm_add_le _ _
  have hTotalBound :
      cardN⁻¹ * ∑ site : sites, ‖rowY site - (targetVal : ℂ)‖ ≤
        2 * (P / p) * √errTheta1 + errTheta1 + √errTheta2 +
          (2 * (P / p) / p) * errOmega + errDelta := by
    have hCombine :
        cardN⁻¹ * ∑ site : sites, ‖rowY site - (targetVal : ℂ)‖ ≤
          cardN⁻¹ * ∑ site : sites, ‖rowY site - rowX site‖ +
            (cardN⁻¹ * ∑ idx : active, ‖rowX (idx : sites) - phi idx‖ +
              cardN⁻¹ * ∑ idx : active, errVec idx) +
            cardN⁻¹ * ∑ site ∈ activeᶜ, ‖rowX site - (targetVal : ℂ)‖ := by
      have hSumBound :
          ∑ site : sites, ‖rowY site - (targetVal : ℂ)‖ ≤
            (∑ site : sites, ‖rowY site - rowX site‖) +
              ((∑ idx : active, ‖rowX (idx : sites) - phi idx‖) +
                ∑ idx : active, errVec idx) +
              ∑ site ∈ activeᶜ, ‖rowX site - (targetVal : ℂ)‖ := by
        linarith [hTriTotal, hSplitX, hTriActive]
      have hScaled := mul_le_mul_of_nonneg_left hSumBound (inv_nonneg.mpr hCardPos.le)
      simp only [mul_add] at hScaled
      exact hScaled
    linarith [hCombine, hDiffYXSum, hActiveDiffSum, hWalkL1, hComplSum]
  have hC1 : (1 : ℝ) ≤ constC := by
    linarith [show (0 : ℝ) ≤ 2 * (P / p) + 2 * (P / p) / p by positivity]
  have hC2 : 2 * (P / p) ≤ constC := by
    linarith [show (0 : ℝ) ≤ 1 + 2 * (P / p) / p by positivity]
  have hC3 : 2 * (P / p) / p ≤ constC := by
    linarith [show (0 : ℝ) ≤ 1 + 2 * (P / p) by positivity]
  have hT1 : 2 * (P / p) * √errTheta1 ≤ constC * √errTheta1 :=
    mul_le_mul_of_nonneg_right hC2 (Real.sqrt_nonneg _)
  have hT2 : 1 * errTheta1 ≤ constC * errTheta1 :=
    mul_le_mul_of_nonneg_right hC1 hTheta1
  have hT3 : 1 * √errTheta2 ≤ constC * √errTheta2 :=
    mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg _)
  have hT4 : (2 * (P / p) / p) * errOmega ≤ constC * errOmega :=
    mul_le_mul_of_nonneg_right hC3 hOmega
  have hT5 : 1 * errDelta ≤ constC * errDelta :=
    mul_le_mul_of_nonneg_right hC1 hDeltaNonneg
  have hExpandC :
      constC * (√errTheta1 + errTheta1 + √errTheta2 + errOmega + errDelta) =
        constC * √errTheta1 + constC * errTheta1 + constC * √errTheta2 +
          constC * errOmega + constC * errDelta := by
    ring
  change cardN⁻¹ * ∑ site : sites, ‖rowY site - (targetVal : ℂ)‖ ≤
    constC * (√errTheta1 + errTheta1 + √errTheta2 + errOmega + errDelta)
  linarith [hTotalBound, hT1, hT2, hT3, hT4, hT5, hExpandC]

end AndersonDiffusion.Walk
