-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.DampedWalk
public import AndersonDiffusion.Walk.RowPhase
public import AndersonDiffusion.Bridge.TorusLattice
public import AndersonAC.S9Fin.Torus

/-!
# The rows of the resolvent on the torus in the mean

The law of the potential on the torus is invariant under translations. So the mean error of the
phase sum of one row is the mean over all rows, as in the proof of Proposition 3.4(2).
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open MeasureTheory Matrix
open OAI.Anderson (Torus TorusConfiguration sideLength periodicHamiltonian torusLaw)
open AndersonAC.SolS9Inf (rootRepresentative)

variable {d m L : ℕ}

/-- The resolvent `(H - E - w)⁻¹` on the torus, for `Im w ≠ 0`. Here `H - E` is `torusMatrix v`. -/
noncomputable def trueGreen [NeZero L] (v : (Fin d → ZMod L) → ℝ) (w : ℂ) :
    Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ :=
  (Fixed.torusMatrix v - w • (1 : Matrix (Fin d → ZMod L) (Fin d → ZMod L) ℂ))⁻¹

/-- `η` times the phase sum of the squared row at the site `x`. -/
noncomputable def phaseRow [NeZero L] (η : ℝ) (w : ℂ) (k : Fin d → ZMod L) (v : (Fin d → ZMod L) → ℝ)
    (x : Fin d → ZMod L) : ℂ :=
  (η : ℂ) * ∑ y, ((‖trueGreen v w x y‖ ^ 2 : ℝ) : ℂ) * (planeWave k y / planeWave k x)

theorem torusMatrix_transpose (v : (Fin d → ZMod L) → ℝ) : (Fixed.torusMatrix v)ᵀ = Fixed.torusMatrix v := by
  ext x y
  rw [Matrix.transpose_apply]
  unfold Fixed.torusMatrix
  have hplus (j : Fin d) : (x = y + Pi.single j 1) ↔ (y = x - Pi.single j 1) := by
    constructor <;> intro h <;> simp [h]
  have hminus (j : Fin d) : (x = y - Pi.single j 1) ↔ (y = x + Pi.single j 1) := by
    constructor <;> intro h <;> simp [h]
  simp only [hplus, hminus]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun j _ => add_comm _ _
  · by_cases h : x = y
    · subst h
      rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem trueGreen_symm [NeZero L] (v : (Fin d → ZMod L) → ℝ) (w : ℂ) (x y : Fin d → ZMod L) :
    trueGreen v w x y = trueGreen v w y x := by
  have h : (trueGreen v w)ᵀ = trueGreen v w := by
    unfold trueGreen
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, torusMatrix_transpose, Matrix.transpose_smul,
      Matrix.transpose_one]
  exact congrFun (congrFun h y) x

theorem torusMatrix_shifted (g E : ℝ) (V : TorusConfiguration d m) :
    Fixed.torusMatrix (shiftedPotential g E V) = periodicHamiltonian g V - (E : ℂ) • 1 := by
  ext x y
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  unfold Fixed.torusMatrix periodicHamiltonian shiftedPotential OAI.Anderson.torusBasisVector
  by_cases h : x = y
  · simp only [h, ite_true, smul_eq_mul, mul_one]
    push_cast
    ring
  · simp only [h, ite_false, smul_eq_mul, mul_zero, sub_zero]

theorem trueGreen_eq (g E : ℝ) (w : ℂ) (V : TorusConfiguration d m) :
    trueGreen (shiftedPotential g E V) w =
      AndersonAC.S9.matrixResolvent (periodicHamiltonian g V) (E + w.re) w.im := by
  unfold trueGreen AndersonAC.S9.matrixResolvent
  have hw : (E : ℂ) + w = ((E + w.re : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
    push_cast
    rw [add_assoc, Complex.re_add_im]
  rw [torusMatrix_shifted, sub_sub, ← add_smul, hw]

theorem trueGreen_measurable (g E : ℝ) (w : ℂ) (x y : Torus d m) :
    Measurable fun V : TorusConfiguration d m => trueGreen (shiftedPotential g E V) w x y := by
  simp_rw [trueGreen_eq]
  unfold AndersonAC.S9.matrixResolvent
  exact (AndersonAC.SolS9.measurable_matrix_inverse.comp
    ((OAI.Anderson.continuous_periodicHamiltonian d m g).sub continuous_const).measurable).eval_matrix

/-- The Ward identity on the torus. -/
theorem trueGreen_ward (g E : ℝ) {w : ℂ} (hw : 0 < w.im) (V : TorusConfiguration d m) (x : Torus d m) :
    (trueGreen (shiftedPotential g E V) w x x).im = w.im * ∑ y, ‖trueGreen (shiftedPotential g E V) w x y‖ ^ 2 := by
  have h := AndersonAC.SolS9.scalarQ_eq_ward (periodicHamiltonian g V)
    (AndersonAC.SolS9.periodicHamiltonian_isHermitian_proof d m g V) (E + w.re) w.im hw x
  simp_rw [trueGreen_symm _ w x]
  simp_rw [trueGreen_eq]
  exact h

theorem trueGreen_im_nonneg (g E : ℝ) {w : ℂ} (hw : 0 < w.im) (V : TorusConfiguration d m) (x : Torus d m) :
    0 ≤ (trueGreen (shiftedPotential g E V) w x x).im := by
  rw [trueGreen_ward g E hw]
  positivity

theorem trueGreen_im_le (g E : ℝ) {w : ℂ} (hw : 0 < w.im) (V : TorusConfiguration d m) (x : Torus d m) :
    (trueGreen (shiftedPotential g E V) w x x).im ≤ w.im⁻¹ := by
  rw [trueGreen_eq]
  exact (Complex.im_le_norm _).trans ((AndersonAC.SolS9.matrix_entry_norm_le _ x x).trans
    (AndersonAC.SolS9.matrixResolvent_norm_pos _
      (AndersonAC.SolS9.periodicHamiltonian_isHermitian_proof d m g V) _ _ hw))

theorem phaseRow_measurable (g E η : ℝ) (w : ℂ) (k x : Torus d m) :
    Measurable fun V : TorusConfiguration d m => phaseRow η w k (shiftedPotential g E V) x := by
  unfold phaseRow
  refine (Finset.measurable_sum _ fun y _ => Measurable.mul_const ?_ _).const_mul _
  exact Complex.measurable_ofReal.comp ((trueGreen_measurable g E w x y).norm.pow_const 2)

/-- For `η ≥ 0` and `Im w > 0` every phase sum is at most `η / (Im w)²` in absolute value. -/
theorem phaseRow_norm_le (g E : ℝ) {η : ℝ} (hη : 0 ≤ η) {w : ℂ} (hw : 0 < w.im) (k : Torus d m)
    (V : TorusConfiguration d m) (x : Torus d m) :
    ‖phaseRow η w k (shiftedPotential g E V) x‖ ≤ η * w.im⁻¹ ^ 2 := by
  unfold phaseRow
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη]
  refine mul_le_mul_of_nonneg_left ?_ hη
  have h1 : ‖∑ y, ((‖trueGreen (shiftedPotential g E V) w x y‖ ^ 2 : ℝ) : ℂ) * (planeWave k y / planeWave k x)‖ ≤
      ∑ y, ‖trueGreen (shiftedPotential g E V) w x y‖ ^ 2 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [norm_mul, norm_div, planeWave_norm, planeWave_norm, div_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  refine h1.trans ?_
  have h2 := trueGreen_im_le g E hw V x
  rw [trueGreen_ward g E hw, ← le_div_iff₀' hw] at h2
  rwa [sq, ← div_eq_mul_inv]

theorem trueGreen_translation (g E : ℝ) (w : ℂ) (a x y : Torus d m) (V : TorusConfiguration d m) :
    trueGreen (shiftedPotential g E (AndersonAC.SolS9.torusTranslationEquiv a V)) w x y =
      trueGreen (shiftedPotential g E V) w (a + x) (a + y) := by
  rw [trueGreen_eq, trueGreen_eq, AndersonAC.SolS9.matrixResolvent_translation]
  rfl

theorem phaseRow_translation (g E η : ℝ) (w : ℂ) (k a : Torus d m) (V : TorusConfiguration d m) :
    phaseRow η w k (shiftedPotential g E (AndersonAC.SolS9.torusTranslationEquiv a V)) 0 =
      phaseRow η w k (shiftedPotential g E V) a := by
  unfold phaseRow
  simp_rw [trueGreen_translation]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addLeft a) fun y =>
    ((‖trueGreen (shiftedPotential g E V) w a y‖ ^ 2 : ℝ) : ℂ) * (planeWave k y / planeWave k a)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Equiv.coe_addLeft, add_zero, planeWave_add, planeWave_zero, div_one, mul_div_cancel_left₀ _ (planeWave_ne k a)]

theorem phaseRow_error_integrable (g E : ℝ) {η : ℝ} (hη : 0 ≤ η) {w : ℂ} (hw : 0 < w.im) (k x : Torus d m) (c : ℂ) :
    Integrable (fun V => ‖phaseRow η w k (shiftedPotential g E V) x - c‖) (torusLaw d m) := by
  refine Integrable.of_bound ((phaseRow_measurable g E η w k x).sub_const c).norm.aestronglyMeasurable
    (η * w.im⁻¹ ^ 2 + ‖c‖) (Filter.Eventually.of_forall fun V => ?_)
  rw [norm_norm]
  exact (norm_sub_le _ _).trans (add_le_add_left (phaseRow_norm_le g E hη hw k V x) _)

/-- The mean error of the phase sum at the origin is the mean over all sites. -/
theorem phaseRow_mean (g E : ℝ) {η : ℝ} (hη : 0 ≤ η) {w : ℂ} (hw : 0 < w.im) (k : Torus d m) (c : ℂ) :
    ∫ V, ‖phaseRow η w k (shiftedPotential g E V) 0 - c‖ ∂torusLaw d m =
      ∫ V, ((sideLength m : ℝ) ^ d)⁻¹ * ∑ x, ‖phaseRow η w k (shiftedPotential g E V) x - c‖ ∂torusLaw d m := by
  have hroot (x : Torus d m) : ∫ V, ‖phaseRow η w k (shiftedPotential g E V) x - c‖ ∂torusLaw d m =
      ∫ V, ‖phaseRow η w k (shiftedPotential g E V) 0 - c‖ ∂torusLaw d m := by
    have h := (AndersonAC.SolS9.torusTranslation_measurePreserving x).integral_comp'
      (fun V => ‖phaseRow η w k (shiftedPotential g E V) 0 - c‖)
    rw [← h]
    simp_rw [phaseRow_translation]
  have hN : (sideLength m : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne _))
  rw [integral_const_mul, integral_finsetSum _ fun x _ => phaseRow_error_integrable g E hη hw k x c]
  simp_rw [hroot]
  rw [Finset.sum_const, Finset.card_univ, OAI.Anderson.torus_card, nsmul_eq_mul]
  push_cast
  rw [inv_mul_cancel_left₀ hN]

/-- For the weight `exp(i k·x)` the weighted column sum on the torus is `Im ζ` times the phase sum
at the origin. -/
theorem torusSum_phase (g E η : ℝ) (ζ : ℂ) (k : Torus d m) (V : TorusConfiguration d m) :
    Bridge.torusSum g (E + η * ζ) (fun x => Complex.exp (Complex.I * (dotSite (gridVec k) x : ℂ))) V =
      (ζ.im : ℂ) * phaseRow η (η * ζ) k (shiftedPotential g E V) 0 := by
  have hentry (q : Torus d m) : Bridge.torusColumn g (E + η * ζ) V q =
      trueGreen (shiftedPotential g E V) (η * ζ) 0 q := by
    rw [trueGreen_symm]
    unfold Bridge.torusColumn trueGreen
    rw [torusMatrix_shifted, sub_sub, ← add_smul]
  have him : ((E : ℂ) + η * ζ).im = η * ζ.im := by simp
  unfold Bridge.torusSum phaseRow
  simp_rw [hentry]
  rw [him]
  push_cast
  rw [mul_comm (η : ℂ) (ζ.im : ℂ), mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [planeWave_zero, div_one, mul_comm]
  congr 1
  exact planeWave_rep k q

end AndersonDiffusion.Walk
