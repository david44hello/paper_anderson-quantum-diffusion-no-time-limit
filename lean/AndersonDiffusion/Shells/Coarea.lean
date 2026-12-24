-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Coarea.RectifiableCoareaFormula
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The coarea formula for a real function on `ℝⁿ`

The general coarea formula of the library differential-geometry (Apache License 2.0) is applied to
the whole space, with one-dimensional values. The tangent space is then the whole space and the
Jacobian is the length of the gradient. The paper uses the formula in Appendix B.
-/

@[expose] public section

namespace AndersonDiffusion.Shells

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

private noncomputable def realToEucOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun val := WithLp.toLp 2 (fun _ : Fin 1 => val)
  invFun vec := vec 0
  left_inv _ := rfl
  right_inv vec := by
    ext idx
    have hidx : idx = 0 := Subsingleton.elim idx 0
    subst hidx
    rfl
  map_add' _ _ := by
    ext idx
    simp
  map_smul' _ _ := by
    ext idx
    simp
  norm_map' val := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_unique]
    simpa using Real.sqrt_sq (norm_nonneg val)

private lemma inner_realToEucOne (vec : EuclideanSpace ℝ (Fin 1)) (val : ℝ) :
    inner ℝ vec (realToEucOne val) = vec 0 * val := by
  have hApply : inner ℝ vec (realToEucOne val) = inner ℝ (vec 0) val := by
    conv_lhs => rw [← realToEucOne.apply_symm_apply vec]
    rw [realToEucOne.inner_map_map]
    rfl
  rw [hApply]
  have hOne : inner ℝ (1 : ℝ) (1 : ℝ) = 1 := by
    change (Matrix.gram ℝ (fun _ : Fin 1 => (1 : ℝ))) 0 0 = 1
    simp [Matrix.gram]
  calc
    inner ℝ (vec 0) val = inner ℝ ((vec 0) • (1 : ℝ)) (val • (1 : ℝ)) := by simp
    _ = vec 0 * (val * inner ℝ (1 : ℝ) (1 : ℝ)) := by
      rw [inner_smul_left, inner_smul_right]
      simp
    _ = vec 0 * val := by rw [hOne, mul_one]

private lemma normDet_submodule_subtype {dim : ℕ}
    (subMod : Submodule ℝ (EuclideanSpace ℝ (Fin dim))) :
    subMod.subtype.normDet = 1 := by
  rw [LinearMap.normDet_subtype]

private lemma normDet_adjoint_realToEucOne_comp {dimK : ℕ}
    (linF : EuclideanSpace ℝ (Fin (1 + dimK)) →L[ℝ] ℝ) :
    (LinearMap.adjoint (realToEucOne.toContinuousLinearMap.comp linF).toLinearMap).normDet =
      ‖linF‖ := by
  let gradVec : EuclideanSpace ℝ (Fin (1 + dimK)) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (1 + dimK)))).symm linF
  have hGradNorm : ‖gradVec‖ = ‖linF‖ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (1 + dimK)))).symm.norm_map linF
  have hGradInner : ∀ vec : EuclideanSpace ℝ (Fin (1 + dimK)),
      inner ℝ gradVec vec = linF vec := fun _ =>
    InnerProductSpace.toDual_symm_apply
  let adjMap : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin (1 + dimK)) :=
    LinearMap.adjoint (realToEucOne.toContinuousLinearMap.comp linF).toLinearMap
  have hAdjApply : ∀ targetVec : EuclideanSpace ℝ (Fin 1),
      adjMap targetVec = (targetVec 0) • gradVec := by
    intro targetVec
    apply ext_inner_right ℝ
    intro vec
    rw [LinearMap.adjoint_inner_left]
    change inner ℝ targetVec (realToEucOne (linF vec)) =
      inner ℝ ((targetVec 0) • gradVec) vec
    rw [inner_realToEucOne]
    simp [inner_smul_left, hGradInner]
  by_cases hGradZero : gradVec = 0
  · have hAdjZero : adjMap = 0 := by
      ext targetVec
      simp [hAdjApply, hGradZero]
    have hConstDeriv :
        fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) =>
          (0 : EuclideanSpace ℝ (Fin (1 + dimK)))) 0 = 0 :=
      (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin (1 + dimK)))
        (0 : EuclideanSpace ℝ (Fin 1))).fderiv
    have hNotInj : ¬ Function.Injective
        (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 1) =>
          (0 : EuclideanSpace ℝ (Fin (1 + dimK)))) 0) := by
      rw [hConstDeriv]
      intro hInj
      have hEqZero : realToEucOne 1 = realToEucOne 0 := hInj (by simp)
      exact one_ne_zero (realToEucOne.injective hEqZero)
    have hAreaZero :=
      (DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.areaJacobian_eq_zero_iff_not_injective
        (fun _ : EuclideanSpace ℝ (Fin 1) =>
          (0 : EuclideanSpace ℝ (Fin (1 + dimK)))) 0).mpr hNotInj
    unfold DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.areaJacobian at hAreaZero
    rw [hConstDeriv] at hAreaZero
    change adjMap.normDet = ‖linF‖
    rw [hAdjZero, ← hGradNorm, hGradZero, norm_zero]
    exact hAreaZero
  · have hGradNormPos : 0 < ‖gradVec‖ := norm_pos_iff.mpr hGradZero
    let adjCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin (1 + dimK)) :=
      LinearMap.toContinuousLinearMap adjMap
    have hAdjInj : Function.Injective adjCLM := by
      intro vec₁ vec₂ hEq
      have hSmul : (vec₁ 0) • gradVec = (vec₂ 0) • gradVec := by
        simpa [adjCLM, hAdjApply] using hEq
      have hCoord : vec₁ 0 = vec₂ 0 := smul_left_injective ℝ hGradZero hSmul
      ext idx
      have hidx : idx = 0 := Subsingleton.elim idx 0
      subst hidx
      exact hCoord
    let eucUnit : Set (EuclideanSpace ℝ (Fin 1)) := realToEucOne '' Set.Ioo (0 : ℝ) 1
    have hEucUnitMeas : MeasurableSet eucUnit :=
      realToEucOne.toHomeomorph.measurableEmbedding.measurableSet_image.mpr measurableSet_Ioo
    have hVolEucUnit : volume eucUnit = 1 := by
      have hPre : eucUnit = realToEucOne.symm ⁻¹' Set.Ioo (0 : ℝ) 1 := by
        ext vec
        simp only [eucUnit, Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨val, hval, rfl⟩
          simpa using hval
        · intro hval
          exact ⟨realToEucOne.symm vec, hval, realToEucOne.apply_symm_apply vec⟩
      rw [hPre, realToEucOne.symm.measurePreserving.measure_preimage
        measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
      simp
    have hCoareaImg :=
      DifferentialGeometry.Analysis.GeometricMeasure.Coarea.lintegral_image_eq_lintegral_mul_normDet
        1 (1 + dimK) Set.univ adjCLM isOpen_univ adjCLM.contDiff.contDiffOn hAdjInj.injOn
        eucUnit (Set.subset_univ _) hEucUnitMeas (fun _ => 1)
    have hMeas1 : μHE[1] (adjCLM '' eucUnit) = ENNReal.ofReal adjMap.normDet := by
      rw [← setLIntegral_one, hCoareaImg]
      have hIntegrand :
          (fun vec : EuclideanSpace ℝ (Fin 1) =>
            (1 : ℝ≥0∞) * ENNReal.ofReal ((fderiv ℝ adjCLM vec).toLinearMap.normDet)) =
          fun _ => ENNReal.ofReal adjMap.normDet := by
        funext vec
        rw [one_mul, adjCLM.hasFDerivAt.fderiv]
        rfl
      rw [hIntegrand, setLIntegral_const, hVolEucUnit, mul_one]
    let curveCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (1 + dimK)) :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) gradVec
    have hCurveApply : ∀ param : ℝ, curveCLM param = param • gradVec := fun param => by
      simp [curveCLM]
    have hCurveDeriv : ∀ param : ℝ, HasDerivAt curveCLM gradVec param := by
      intro param
      simpa [hCurveApply] using (curveCLM.hasFDerivAt (x := param)).hasDerivAt
    have hCurveInj : Function.Injective curveCLM := by
      intro param₁ param₂ hEq
      rw [hCurveApply, hCurveApply] at hEq
      exact smul_left_injective ℝ hGradZero hEq
    have hImgEq : adjCLM '' eucUnit = curveCLM '' Set.Ioo (0 : ℝ) 1 := by
      ext pt
      simp only [eucUnit, Set.mem_image]
      constructor
      · rintro ⟨vec, ⟨param, hparam, rfl⟩, rfl⟩
        refine ⟨param, hparam, ?_⟩
        rw [hCurveApply]
        change param • gradVec = adjMap (realToEucOne param)
        rw [hAdjApply]
        rfl
      · rintro ⟨param, hparam, rfl⟩
        refine ⟨realToEucOne param, ⟨param, hparam, rfl⟩, ?_⟩
        rw [hCurveApply]
        change adjMap (realToEucOne param) = param • gradVec
        rw [hAdjApply]
        rfl
    have hCurveArea :=
      DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.injective_regular_curve_area_formula
        (s := Set.Ioo (0 : ℝ) 1) (f := curveCLM) measurableSet_Ioo
        (fun param _ => (hCurveDeriv param).differentiableAt)
        (fun param _ => by
          rw [(hCurveDeriv param).deriv]
          exact hGradZero)
        hCurveInj.injOn
    have hMeas2 : μHE[1] (curveCLM '' Set.Ioo (0 : ℝ) 1) = ENNReal.ofReal ‖gradVec‖ := by
      rw [hCurveArea]
      have hIntegrand :
          (fun param : ℝ => ENNReal.ofReal ‖deriv curveCLM param‖) =
          fun _ => ENNReal.ofReal ‖gradVec‖ := by
        funext param
        rw [(hCurveDeriv param).deriv]
      rw [hIntegrand, setLIntegral_const, Real.volume_Ioo]
      simp
    have hOfRealEq : ENNReal.ofReal adjMap.normDet = ENNReal.ofReal ‖gradVec‖ := by
      rw [← hMeas1, hImgEq, hMeas2]
    have hAdjPos : 0 < adjMap.normDet := by
      by_contra hNotPos
      have hLeZero : adjMap.normDet ≤ 0 := le_of_not_gt hNotPos
      rw [ENNReal.ofReal_of_nonpos hLeZero] at hOfRealEq
      exact (ENNReal.ofReal_pos.mpr hGradNormPos).ne hOfRealEq
    change adjMap.normDet = ‖linF‖
    rw [← hGradNorm]
    exact (ENNReal.ofReal_eq_ofReal_iff hAdjPos.le (norm_nonneg gradVec)).mp hOfRealEq

/-- The coarea formula for a continuously differentiable real function on `ℝ^(1+k)`, `k ≥ 1`. -/
theorem coarea_real {k : ℕ} (hk : 0 < k) (f : EuclideanSpace ℝ (Fin (1 + k)) → ℝ) (hf : ContDiff ℝ 1 f)
    (g : EuclideanSpace ℝ (Fin (1 + k)) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x * ENNReal.ofReal ‖fderiv ℝ f x‖ = ∫⁻ y : ℝ, ∫⁻ x in f ⁻¹' {y}, g x ∂μHE[k] := by
  let liftedMap : EuclideanSpace ℝ (Fin (1 + k)) → EuclideanSpace ℝ (Fin 1) :=
    fun pt => realToEucOne (f pt)
  have hLiftedContDiff : ContDiff ℝ 1 liftedMap :=
    realToEucOne.toContinuousLinearMap.contDiff.comp hf
  have hCoarea :=
    (DifferentialGeometry.Analysis.GeometricMeasure.Coarea.c1_parametric_coarea_formula
      1 k (1 + k) Set.univ id liftedMap
      isOpen_univ contDiffOn_id Function.injective_id.injOn hLiftedContDiff
      Set.univ Subset.rfl MeasurableSet.univ g hg).2
  have hLhsEq :
      ∫⁻ pt in (Set.univ : Set (EuclideanSpace ℝ (Fin (1 + k)))),
        g (id pt) * ENNReal.ofReal
          (((fderiv ℝ id pt).toLinearMap ∘ₗ
              (LinearMap.ker (fderiv ℝ liftedMap pt).toLinearMap).subtype).normDet *
            (LinearMap.adjoint (fderiv ℝ liftedMap pt).toLinearMap).normDet) =
      ∫⁻ pt, g pt * ENNReal.ofReal ‖fderiv ℝ f pt‖ := by
    rw [Measure.restrict_univ]
    congr 1
    funext pt
    have hDiffPt : DifferentiableAt ℝ f pt := hf.differentiable (by simp) pt
    have hFderivLifted :
        fderiv ℝ liftedMap pt = realToEucOne.toContinuousLinearMap.comp (fderiv ℝ f pt) :=
      (realToEucOne.toContinuousLinearMap.hasFDerivAt.comp pt hDiffPt.hasFDerivAt).fderiv
    have hIdFderiv :
        (fderiv ℝ (id : EuclideanSpace ℝ (Fin (1 + k)) → _) pt).toLinearMap = LinearMap.id := by
      change (fderiv ℝ (fun vec : EuclideanSpace ℝ (Fin (1 + k)) => vec) pt).toLinearMap =
        LinearMap.id
      rw [fderiv_id']
      ext vec
      simp
    have hSubNormDet :
        ((fderiv ℝ (id : EuclideanSpace ℝ (Fin (1 + k)) → _) pt).toLinearMap ∘ₗ
          (LinearMap.ker (fderiv ℝ liftedMap pt).toLinearMap).subtype).normDet = 1 := by
      rw [hIdFderiv, LinearMap.id_comp]
      exact normDet_submodule_subtype _
    have hAdjNormDet :
        (LinearMap.adjoint (fderiv ℝ liftedMap pt).toLinearMap).normDet = ‖fderiv ℝ f pt‖ := by
      rw [hFderivLifted]
      exact normDet_adjoint_realToEucOne_comp (fderiv ℝ f pt)
    rw [hSubNormDet, one_mul, hAdjNormDet]
    rfl
  have hRhsEq :
      ∫⁻ vec : EuclideanSpace ℝ (Fin 1),
        ∫⁻ pt in id '' (Set.univ ∩ liftedMap ⁻¹' {vec}), g pt ∂μHE[k] ∂volume =
      ∫⁻ val : ℝ, ∫⁻ pt in f ⁻¹' {val}, g pt ∂μHE[k] := by
    rw [← realToEucOne.measurePreserving.lintegral_comp_emb
      realToEucOne.toHomeomorph.measurableEmbedding]
    congr 1
    funext val
    have hFiber : id '' (Set.univ ∩ liftedMap ⁻¹' {realToEucOne val}) = f ⁻¹' {val} := by
      ext pt
      simp [liftedMap, realToEucOne.injective.eq_iff]
    rw [hFiber]
  exact hLhsEq.symm.trans (hCoarea.trans hRhsEq)

end AndersonDiffusion.Shells
