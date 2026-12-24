-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Lemma 4.3 by the intermediate value theorem

Every number `E' + iη` with `E'` in a compact subset of the band and small `η` is `E + θ r(E)` for
an energy `E` of the band and `θ = η / Im r(E)`. Only the continuity of `r` is used, so there is no
statement on uniqueness. The proof of Theorem 1.1 uses this form of the lemma.
-/

@[expose] public section

namespace AndersonDiffusion.Shells

open Set

/-- The alignment of the complex energy, for a continuous boundary value `r` with positive imaginary part. -/
theorem align_energy (r : ℝ → ℂ) (K I O : Set ℝ) (hK : IsCompact K) (hI : IsOpen I) (hKI : K ⊆ I)
    (hc : IsCompact (closure I)) (hIO : closure I ⊆ O) (hr : ContinuousOn r O) (hpos : ∀ E ∈ O, 0 < (r E).im) :
    ∃ η₀ > 0, ∃ C > 0, ∀ η, 0 < η → η ≤ η₀ → ∀ E' ∈ K, ∃ E ∈ I,
      (E : ℂ) + ((η / (r E).im : ℝ) : ℂ) * r E = E' + η * Complex.I ∧ |E - E'| ≤ C * η := by
  let ratio : ℝ → ℝ := fun energy => (r energy).re / (r energy).im
  have hReCont : ContinuousOn (fun energy => (r energy).re) (closure I) :=
    Complex.continuous_re.comp_continuousOn (hr.mono hIO)
  have hImCont : ContinuousOn (fun energy => (r energy).im) (closure I) :=
    Complex.continuous_im.comp_continuousOn (hr.mono hIO)
  have hImNe : ∀ energy ∈ closure I, (r energy).im ≠ 0 :=
    fun energy hMem => ne_of_gt (hpos energy (hIO hMem))
  have hRatioCont : ContinuousOn ratio (closure I) :=
    hReCont.div hImCont hImNe
  have hImgCompact : IsCompact (ratio '' closure I) :=
    hc.image_of_continuousOn hRatioCont
  have hImgCover : ratio '' closure I ⊆ ⋃ pt : ratio '' closure I, Metric.ball pt.1 1 :=
    fun val hVal => Set.mem_iUnion.mpr ⟨⟨val, hVal⟩, Metric.mem_ball_self zero_lt_one⟩
  have hImgFin := hImgCompact.elim_finite_subcover
    (fun pt : ratio '' closure I => Metric.ball pt.1 1)
    (fun _ => Metric.isOpen_ball) hImgCover
  cases hImgFin with
  | intro finCenters hImgSub =>
    have hFinMax : ∀ finSet : Finset (ratio '' closure I),
        ∃ maxAbs : ℝ, 0 ≤ maxAbs ∧ ∀ elem ∈ finSet, |elem.1| ≤ maxAbs := by
      refine Finset.induction ?_ ?_
      · exact ⟨0, le_refl 0, fun _ hMem => by simp at hMem⟩
      · intro head tail _ ih
        cases ih with
        | intro maxAbs hMaxAbs =>
          refine ⟨max |head.1| maxAbs, le_trans hMaxAbs.1 (le_max_right _ _), fun elem hMem => ?_⟩
          cases Finset.mem_insert.mp hMem with
          | inl hEq => rw [hEq]; exact le_max_left _ _
          | inr hTail => exact le_trans (hMaxAbs.2 elem hTail) (le_max_right _ _)
    cases hFinMax finCenters with
    | intro maxAbs hMaxAbs =>
      let bound0 : ℝ := maxAbs + 1
      have hBound0Nonneg : 0 ≤ bound0 := add_nonneg hMaxAbs.1 zero_le_one
      have hBound0 : ∀ energy ∈ closure I, |ratio energy| ≤ bound0 := by
        intro energy hEnergyCl
        have hMemUnion : ratio energy ∈ ⋃ pt ∈ finCenters, Metric.ball pt.1 1 :=
          hImgSub ⟨energy, hEnergyCl, rfl⟩
        simp only [Set.mem_iUnion] at hMemUnion
        cases hMemUnion with
        | intro pt hPt =>
          cases hPt with
          | intro hPtMem hInBall =>
            have hDistLt : dist (ratio energy) pt.1 < 1 := Metric.mem_ball.mp hInBall
            calc |ratio energy|
                = dist (ratio energy) 0 := by rw [Real.dist_eq (ratio energy) 0, sub_zero]
              _ ≤ dist (ratio energy) pt.1 + dist pt.1 0 := dist_triangle (ratio energy) pt.1 0
              _ = dist (ratio energy) pt.1 + |pt.1| := by rw [Real.dist_eq pt.1 0, sub_zero]
              _ ≤ 1 + maxAbs := add_le_add (le_of_lt hDistLt) (hMaxAbs.2 pt hPtMem)
              _ = bound0 := add_comm 1 maxAbs
      let boundC : ℝ := bound0 + 1
      have hBoundCPos : 0 < boundC := add_pos_of_nonneg_of_pos hBound0Nonneg zero_lt_one
      have hBound0LeC : bound0 ≤ boundC := le_add_of_nonneg_right zero_le_one
      have hBall : ∀ pt : K, ∃ rad : ℝ, 0 < rad ∧ Metric.ball pt.1 rad ⊆ I :=
        fun pt => Metric.isOpen_iff.mp hI pt.1 (hKI pt.2)
      let rad : K → ℝ := fun pt => Classical.choose (hBall pt)
      have hRadPos : ∀ pt : K, 0 < rad pt :=
        fun pt => (Classical.choose_spec (hBall pt)).1
      have hRadSub : ∀ pt : K, Metric.ball pt.1 (rad pt) ⊆ I :=
        fun pt => (Classical.choose_spec (hBall pt)).2
      have hKCover : K ⊆ ⋃ pt : K, Metric.ball pt.1 (rad pt / 2) :=
        fun center hCenter =>
          Set.mem_iUnion.mpr ⟨⟨center, hCenter⟩, Metric.mem_ball_self (half_pos (hRadPos ⟨center, hCenter⟩))⟩
      have hKFin := hK.elim_finite_subcover
        (fun pt : K => Metric.ball pt.1 (rad pt / 2))
        (fun _ => Metric.isOpen_ball) hKCover
      cases hKFin with
      | intro finCover hKSub =>
        have hFinMin : ∀ finSet : Finset K,
            ∃ lower : ℝ, 0 < lower ∧ ∀ elem ∈ finSet, lower ≤ rad elem / 2 := by
          refine Finset.induction ?_ ?_
          · exact ⟨1, zero_lt_one, fun _ hMem => by simp at hMem⟩
          · intro head tail _ ih
            cases ih with
            | intro lower hLower =>
              refine ⟨min (rad head / 2) lower, lt_min (half_pos (hRadPos head)) hLower.1, fun elem hMem => ?_⟩
              cases Finset.mem_insert.mp hMem with
              | inl hEq => rw [hEq]; exact min_le_left _ _
              | inr hTail => exact le_trans (min_le_right _ _) (hLower.2 elem hTail)
        cases hFinMin finCover with
        | intro delta hDelta =>
          have hDeltaSub : ∀ center ∈ K, Icc (center - delta) (center + delta) ⊆ I := by
            intro center hCenter val hVal
            have hMemUnion : center ∈ ⋃ pt ∈ finCover, Metric.ball pt.1 (rad pt / 2) :=
              hKSub hCenter
            simp only [Set.mem_iUnion] at hMemUnion
            cases hMemUnion with
            | intro pt hPt =>
              cases hPt with
              | intro hPtMem hCenterBall =>
                have hCenterDist : dist center pt.1 < rad pt / 2 :=
                  Metric.mem_ball.mp hCenterBall
                have hValDist : dist val center ≤ delta := by
                  rw [Real.dist_eq, abs_le]
                  constructor
                  · exact le_sub_iff_add_le.mpr (by rw [neg_add_eq_sub]; exact hVal.1)
                  · exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact hVal.2)
                have hValDistLt : dist val pt.1 < rad pt := by
                  calc dist val pt.1
                      ≤ dist val center + dist center pt.1 := dist_triangle val center pt.1
                    _ < delta + rad pt / 2 := add_lt_add_of_le_of_lt hValDist hCenterDist
                    _ ≤ rad pt / 2 + rad pt / 2 := add_le_add (hDelta.2 pt hPtMem) (le_refl _)
                    _ = rad pt := add_halves (rad pt)
                exact hRadSub pt (Metric.mem_ball.mpr hValDistLt)
          let eta0 : ℝ := delta / boundC
          have hEta0Pos : 0 < eta0 := div_pos hDelta.1 hBoundCPos
          refine ⟨eta0, hEta0Pos, boundC, hBoundCPos, ?_⟩
          intro eta hEtaPos hEtaLe energy' hEnergy'Mem
          let leftPt : ℝ := energy' - boundC * eta
          let rightPt : ℝ := energy' + boundC * eta
          let phi : ℝ → ℝ := fun energy => energy + eta * ratio energy
          have hStepNonneg : 0 ≤ boundC * eta := mul_nonneg (le_of_lt hBoundCPos) (le_of_lt hEtaPos)
          have hMulDiv : boundC * eta0 = delta := by
            change boundC * (delta / boundC) = delta
            rw [mul_comm, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ (ne_of_gt hBoundCPos), mul_one]
          have hStepLeDelta : boundC * eta ≤ delta := by
            calc boundC * eta
                ≤ boundC * eta0 := mul_le_mul_of_nonneg_left hEtaLe (le_of_lt hBoundCPos)
              _ = delta := hMulDiv
          have hLeftLeRight : leftPt ≤ rightPt :=
            le_trans (sub_le_self energy' hStepNonneg) (le_add_of_nonneg_right hStepNonneg)
          have hIccSubI : Icc leftPt rightPt ⊆ I :=
            fun energy hMem =>
              hDeltaSub energy' hEnergy'Mem
                ⟨le_trans (sub_le_sub_left hStepLeDelta energy') hMem.1,
                  le_trans hMem.2 (add_le_add (le_refl energy') hStepLeDelta)⟩
          have hIccSubClosure : Icc leftPt rightPt ⊆ closure I :=
            fun energy hMem => subset_closure (hIccSubI hMem)
          have hPhiCont : ContinuousOn phi (Icc leftPt rightPt) :=
            continuousOn_id.add (continuousOn_const.mul (hRatioCont.mono hIccSubClosure))
          have hLeftInCl : leftPt ∈ closure I := hIccSubClosure ⟨le_refl leftPt, hLeftLeRight⟩
          have hRightInCl : rightPt ∈ closure I := hIccSubClosure ⟨hLeftLeRight, le_refl rightPt⟩
          have hRatioLeft : ratio leftPt ≤ boundC :=
            le_trans (abs_le.mp (hBound0 leftPt hLeftInCl)).2 hBound0LeC
          have hPhiLeft : phi leftPt ≤ energy' := by
            calc phi leftPt
                = energy' - boundC * eta + eta * ratio leftPt := rfl
              _ ≤ energy' - boundC * eta + eta * boundC :=
                  add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hRatioLeft (le_of_lt hEtaPos))
              _ = energy' - boundC * eta + boundC * eta := by rw [mul_comm eta boundC]
              _ = energy' := sub_add_cancel energy' (boundC * eta)
          have hRatioRight : -boundC ≤ ratio rightPt :=
            le_trans (neg_le_neg hBound0LeC) (abs_le.mp (hBound0 rightPt hRightInCl)).1
          have hRightBase : energy' = energy' + boundC * eta + eta * (-boundC) := by
            rw [mul_neg, mul_comm eta boundC, add_assoc, ← sub_eq_add_neg, sub_self, add_zero]
          have hPhiRight : energy' ≤ phi rightPt := by
            calc energy'
                = energy' + boundC * eta + eta * (-boundC) := hRightBase
              _ ≤ energy' + boundC * eta + eta * ratio rightPt :=
                  add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hRatioRight (le_of_lt hEtaPos))
              _ = phi rightPt := rfl
          have hIVT : energy' ∈ phi '' Icc leftPt rightPt :=
            intermediate_value_Icc hLeftLeRight hPhiCont ⟨hPhiLeft, hPhiRight⟩
          cases hIVT with
          | intro energy hEnergy =>
            cases hEnergy with
            | intro hEnergyIcc hPhiEq =>
              have hEnergyI : energy ∈ I := hIccSubI hEnergyIcc
              have hImPos : 0 < (r energy).im := hpos energy (hIO (subset_closure hEnergyI))
              have hImNeAt : (r energy).im ≠ 0 := ne_of_gt hImPos
              have hComplexEq :
                  (energy : ℂ) + ((eta / (r energy).im : ℝ) : ℂ) * r energy =
                    (energy' : ℂ) + (eta : ℂ) * Complex.I := by
                apply Complex.ext
                · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
                    zero_mul, sub_zero, Complex.I_re, mul_zero, Complex.I_im, add_zero]
                  calc energy + eta / (r energy).im * (r energy).re
                      = energy + eta * ((r energy).re / (r energy).im) := by
                          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
                            mul_comm ((r energy).im)⁻¹ (r energy).re]
                    _ = energy' := hPhiEq
                · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
                    zero_mul, add_zero, zero_add, Complex.I_im, mul_one, Complex.I_re]
                  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hImNeAt, mul_one]
              have hAbsBound : |energy - energy'| ≤ boundC * eta := by
                rw [abs_le]
                constructor
                · exact le_sub_iff_add_le.mpr (by rw [neg_add_eq_sub]; exact hEnergyIcc.1)
                · exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact hEnergyIcc.2)
              exact ⟨energy, hEnergyI, hComplexEq, hAbsBound⟩

end AndersonDiffusion.Shells
