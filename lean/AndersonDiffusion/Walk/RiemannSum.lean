-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements

/-!
# Averages over the momentum grid

The average of a periodic Lipschitz function over the momentum grid `(2π/L)(ℤ/L)ᵈ` differs from its
integral over the momentum cell by at most a constant times the Lipschitz constant and the mesh
`2π/L`. This is used for the second bound of Lemma 3.1. For Proposition 3.3 it takes the place of
the Poisson summation in Appendix B.
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open MeasureTheory Filter Topology

variable {d : ℕ}

noncomputable def gridPoint {len : ℕ} (nn : Fin d → ZMod len) : Fin d → ℝ :=
  fun jj => 2 * Real.pi * ((nn jj).val : ℝ) / len

theorem dispersion_eq_neg_two_sum_cos (qq : Fin d → ℝ) :
    dispersion qq = -2 * ∑ jj : Fin d, Real.cos (qq jj) := rfl

theorem gridDispersion_eq_dispersion_gridPoint {len : ℕ} (nn : Fin d → ZMod len) :
    gridDispersion nn = dispersion (gridPoint nn) := by
  rw [gridDispersion, dispersion_eq_neg_two_sum_cos]
  rfl

theorem abs_cos_sub_cos_le_local (xx yy : ℝ) : |Real.cos xx - Real.cos yy| ≤ |xx - yy| := by
  have hmon1 : Monotone fun tt : ℝ => tt - Real.cos tt := by
    apply monotone_of_deriv_nonneg
    · exact fun tt => ((hasDerivAt_id tt).sub (Real.hasDerivAt_cos tt)).differentiableAt
    · intro tt
      have hda : HasDerivAt (fun uu : ℝ => uu - Real.cos uu) (1 - -Real.sin tt) tt :=
        (hasDerivAt_id tt).sub (Real.hasDerivAt_cos tt)
      rw [hda.deriv]
      linarith [Real.neg_one_le_sin tt]
  have hmon2 : Monotone fun tt : ℝ => tt + Real.cos tt := by
    apply monotone_of_deriv_nonneg
    · exact fun tt => ((hasDerivAt_id tt).add (Real.hasDerivAt_cos tt)).differentiableAt
    · intro tt
      have hda : HasDerivAt (fun uu : ℝ => uu + Real.cos uu) (1 + -Real.sin tt) tt :=
        (hasDerivAt_id tt).add (Real.hasDerivAt_cos tt)
      rw [hda.deriv]
      linarith [Real.sin_le_one tt]
  rcases le_total xx yy with hxy | hyx
  · have h1 := hmon1 hxy
    have h2 := hmon2 hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h1 := hmon1 hyx
    have h2 := hmon2 hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def cell0 : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))

private noncomputable def smallCell (len : ℕ) : Measure ℝ :=
  ENNReal.ofReal ((len : ℝ) / (2 * Real.pi)) •
    volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi / len))

private noncomputable def cell0Pi (dim : ℕ) : Measure (Fin dim → ℝ) :=
  Measure.pi fun _ : Fin dim => cell0

private noncomputable def smallBox (dim len : ℕ) : Measure (Fin dim → ℝ) :=
  Measure.pi fun _ : Fin dim => smallCell len

private lemma cell0_isProb : IsProbabilityMeasure cell0 := by
  constructor
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [cell0, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), sub_zero,
    inv_mul_cancel₀ hpi.ne', ENNReal.ofReal_one]

private lemma smallCell_isProb (len : ℕ) [NeZero len] : IsProbabilityMeasure (smallCell len) := by
  constructor
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlen : (0 : ℝ) < len := Nat.cast_pos.mpr (NeZero.pos len)
  rw [smallCell, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico,
    smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), sub_zero]
  have hmul : (len : ℝ) / (2 * Real.pi) * (2 * Real.pi / len) = 1 := by
    field_simp [hpi.ne', hlen.ne']
  rw [hmul, ENNReal.ofReal_one]

private noncomputable def wrapCell (xx : ℝ) : ℝ :=
  if xx < 0 then xx + 2 * Real.pi else xx

private lemma measurable_wrapCell : Measurable wrapCell :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.add measurable_const) measurable_id

private lemma measurePreserving_wrapCell :
    MeasurePreserving wrapCell filterboundsCell cell0 := by
  refine ⟨measurable_wrapCell, ?_⟩
  ext ss hss
  rw [Measure.map_apply measurable_wrapCell hss, filterboundsCell, cell0,
    Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply (measurable_wrapCell hss),
    Measure.restrict_apply hss]
  congr 1
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsplitL : wrapCell ⁻¹' ss ∩ Set.Ico (-Real.pi) Real.pi =
      (wrapCell ⁻¹' ss ∩ Set.Ico (-Real.pi) 0) ∪ (wrapCell ⁻¹' ss ∩ Set.Ico 0 Real.pi) := by
    ext xx
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro ⟨hx1, hx2, hx3⟩
      rcases lt_or_ge xx 0 with hlt | hge
      · exact Or.inl ⟨hx1, hx2, hlt⟩
      · exact Or.inr ⟨hx1, hge, hx3⟩
    · rintro (⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩)
      · exact ⟨hx1, hx2, lt_trans hx3 hpi⟩
      · exact ⟨hx1, by linarith, hx3⟩
  have hdisjL : Disjoint (wrapCell ⁻¹' ss ∩ Set.Ico (-Real.pi) 0)
      (wrapCell ⁻¹' ss ∩ Set.Ico 0 Real.pi) := by
    rw [Set.disjoint_left]
    intro xx hx1 hx2
    linarith [hx1.2.2, hx2.2.1]
  have hpart1 : wrapCell ⁻¹' ss ∩ Set.Ico (-Real.pi) 0 =
      (fun xx => xx + 2 * Real.pi) ⁻¹' (ss ∩ Set.Ico Real.pi (2 * Real.pi)) := by
    ext xx
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, wrapCell]
    constructor
    · rintro ⟨hx1, hx2, hx3⟩
      rw [if_pos hx3] at hx1
      exact ⟨hx1, by linarith, by linarith⟩
    · rintro ⟨hx1, hx2, hx3⟩
      have hlt : xx < 0 := by linarith
      rw [if_pos hlt]
      exact ⟨hx1, by linarith, hlt⟩
  have hpart2 : wrapCell ⁻¹' ss ∩ Set.Ico 0 Real.pi = ss ∩ Set.Ico 0 Real.pi := by
    ext xx
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, wrapCell]
    constructor
    · rintro ⟨hx1, hx2, hx3⟩
      rw [if_neg (not_lt.mpr hx2)] at hx1
      exact ⟨hx1, hx2, hx3⟩
    · rintro ⟨hx1, hx2, hx3⟩
      rw [if_neg (not_lt.mpr hx2)]
      exact ⟨hx1, hx2, hx3⟩
  have hsplitR : ss ∩ Set.Ico 0 (2 * Real.pi) =
      (ss ∩ Set.Ico 0 Real.pi) ∪ (ss ∩ Set.Ico Real.pi (2 * Real.pi)) := by
    ext xx
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro ⟨hx1, hx2, hx3⟩
      rcases lt_or_ge xx Real.pi with hlt | hge
      · exact Or.inl ⟨hx1, hx2, hlt⟩
      · exact Or.inr ⟨hx1, hge, hx3⟩
    · rintro (⟨hx1, hx2, hx3⟩ | ⟨hx1, hx2, hx3⟩)
      · exact ⟨hx1, hx2, by linarith⟩
      · exact ⟨hx1, by linarith, hx3⟩
  have hdisjR : Disjoint (ss ∩ Set.Ico 0 Real.pi) (ss ∩ Set.Ico Real.pi (2 * Real.pi)) := by
    rw [Set.disjoint_left]
    intro xx hx1 hx2
    linarith [hx1.2.2, hx2.2.1]
  have hm2 : MeasurableSet (ss ∩ Set.Ico 0 Real.pi) := hss.inter measurableSet_Ico
  have hm3 : MeasurableSet (ss ∩ Set.Ico Real.pi (2 * Real.pi)) := hss.inter measurableSet_Ico
  rw [hsplitL, measure_union hdisjL (hpart2 ▸ hm2), hpart1, hpart2, hsplitR,
    measure_union hdisjR hm3]
  have hshift : volume ((fun xx => xx + 2 * Real.pi) ⁻¹' (ss ∩ Set.Ico Real.pi (2 * Real.pi))) =
      volume (ss ∩ Set.Ico Real.pi (2 * Real.pi)) := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (2 * Real.pi)
    rw [← Measure.map_apply hmp.measurable hm3, hmp.map_eq]
  rw [hshift, add_comm]

private noncomputable def wrapVec (qq : Fin d → ℝ) : Fin d → ℝ :=
  fun jj => wrapCell (qq jj)

private lemma measurePreserving_wrapVec :
    MeasurePreserving (wrapVec (d := d)) (momentum d) (cell0Pi d) := by
  haveI : IsProbabilityMeasure cell0 := cell0_isProb
  have hmeas : Measurable (wrapVec (d := d)) :=
    measurable_pi_lambda fun jj => measurable_wrapCell.comp (measurable_pi_apply jj)
  refine ⟨hmeas, ?_⟩
  rw [filterbounds_momentum_eq, cell0Pi]
  symm
  apply Measure.pi_eq
  intro ss hss
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hss)]
  have hpre : wrapVec ⁻¹' Set.univ.pi ss = Set.univ.pi fun jj => wrapCell ⁻¹' ss jj := by
    ext qq; simp [wrapVec, Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun jj _ => ?_
  rw [← Measure.map_apply measurable_wrapCell (hss jj), measurePreserving_wrapCell.map_eq]

private lemma cell0_apply_eq_sum_smallCell (len : ℕ) [NeZero len] {ss : Set ℝ}
    (hss : MeasurableSet ss) :
    cell0 ss = (len : ENNReal)⁻¹ *
      ∑ mm : ZMod len,
        ((smallCell len).map (fun uu => 2 * Real.pi * (mm.val : ℝ) / len + uu)) ss := by
  have hlen_pos : (0 : ℝ) < len := Nat.cast_pos.mpr (NeZero.pos len)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let step : ℝ := 2 * Real.pi / len
  have hstep_pos : 0 < step := div_pos hpi_pos hlen_pos
  have hterm : ∀ mm : ZMod len,
      ((smallCell len).map (fun uu => 2 * Real.pi * (mm.val : ℝ) / len + uu)) ss =
        ENNReal.ofReal ((len : ℝ) / (2 * Real.pi)) *
          volume (ss ∩ Set.Ico ((mm.val : ℝ) * step) (((mm.val + 1 : ℕ) : ℝ) * step)) := by
    intro mm
    have hmeas_add : Measurable (fun uu : ℝ => 2 * Real.pi * (mm.val : ℝ) / len + uu) :=
      (continuous_const_add _).measurable
    rw [Measure.map_apply hmeas_add hss, smallCell, Measure.smul_apply,
      Measure.restrict_apply (hmeas_add hss), smul_eq_mul]
    congr 1
    have hsh : 2 * Real.pi * (mm.val : ℝ) / len = (mm.val : ℝ) * step := by
      simp only [step]; ring
    have hsh1 : ((mm.val + 1 : ℕ) : ℝ) * step = (mm.val : ℝ) * step + step := by
      push_cast; ring
    have hset : (fun uu : ℝ => 2 * Real.pi * (mm.val : ℝ) / len + uu) ⁻¹' ss ∩
          Set.Ico 0 (2 * Real.pi / len) =
        (fun uu : ℝ => (mm.val : ℝ) * step + uu) ⁻¹'
          (ss ∩ Set.Ico ((mm.val : ℝ) * step) (((mm.val + 1 : ℕ) : ℝ) * step)) := by
      ext uu
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, hsh, hsh1]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩⟩
    rw [hset]
    have hmp := measurePreserving_add_left (volume : Measure ℝ) ((mm.val : ℝ) * step)
    have hmT : MeasurableSet
        (ss ∩ Set.Ico ((mm.val : ℝ) * step) (((mm.val + 1 : ℕ) : ℝ) * step)) :=
      hss.inter measurableSet_Ico
    rw [← Measure.map_apply hmp.measurable hmT, hmp.map_eq]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_idx :
      ∑ mm : ZMod len, volume (ss ∩ Set.Ico ((mm.val : ℝ) * step) (((mm.val + 1 : ℕ) : ℝ) * step)) =
      ∑ kk ∈ Finset.range len,
        volume (ss ∩ Set.Ico ((kk : ℝ) * step) (((kk + 1 : ℕ) : ℝ) * step)) := by
    refine Finset.sum_bij (fun mm _ => mm.val)
      (fun mm _ => Finset.mem_range.mpr (ZMod.val_lt mm))
      (fun m1 _ m2 _ heq => by rw [← ZMod.natCast_zmod_val m1, ← ZMod.natCast_zmod_val m2, heq])
      (fun kk hkk => ⟨(kk : ZMod len), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hkk)⟩)
      (fun _ _ => rfl)
  rw [hsum_idx]
  have hdisj : Set.PairwiseDisjoint (Finset.range len : Set ℕ)
      (fun kk => ss ∩ Set.Ico ((kk : ℝ) * step) (((kk + 1 : ℕ) : ℝ) * step)) := by
    intro k1 _ k2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro xx hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ((k1 + 1 : ℕ) : ℝ) ≤ (k2 : ℝ) := Nat.cast_le.mpr hlt
      have : ((k1 + 1 : ℕ) : ℝ) * step ≤ (k2 : ℝ) * step := by gcongr
      linarith [hx1.2.2, hx2.2.1]
    · have hle : ((k2 + 1 : ℕ) : ℝ) ≤ (k1 : ℝ) := Nat.cast_le.mpr hgt
      have : ((k2 + 1 : ℕ) : ℝ) * step ≤ (k1 : ℝ) * step := by gcongr
      linarith [hx2.2.2, hx1.2.1]
  have hmeas_fam : ∀ kk ∈ Finset.range len,
      MeasurableSet (ss ∩ Set.Ico ((kk : ℝ) * step) (((kk + 1 : ℕ) : ℝ) * step)) :=
    fun _ _ => hss.inter measurableSet_Ico
  rw [← measure_biUnion_finset hdisj hmeas_fam]
  have hunion : (⋃ kk ∈ Finset.range len,
      ss ∩ Set.Ico ((kk : ℝ) * step) (((kk + 1 : ℕ) : ℝ) * step)) =
      ss ∩ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    ext xx
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · rintro ⟨kk, hkk, hxs, hlo, hhi⟩
      refine ⟨hxs, le_trans (mul_nonneg (Nat.cast_nonneg kk) hstep_pos.le) hlo, ?_⟩
      have hle : ((kk + 1 : ℕ) : ℝ) ≤ (len : ℝ) := Nat.cast_le.mpr hkk
      have hmul : ((kk + 1 : ℕ) : ℝ) * step ≤ (len : ℝ) * step := by gcongr
      have hlen_step : (len : ℝ) * step = 2 * Real.pi := by
        simp only [step]; field_simp [hlen_pos.ne']
      linarith
    · rintro ⟨hxs, hlo, hhi⟩
      let kk : ℕ := ⌊xx / step⌋₊
      have hdiv_nonneg : 0 ≤ xx / step := div_nonneg hlo hstep_pos.le
      have hdiv_lt : xx / step < len := by
        rw [div_lt_iff₀ hstep_pos]
        have hlen_step : (len : ℝ) * step = 2 * Real.pi := by
          simp only [step]; field_simp [hlen_pos.ne']
        linarith
      have hkk_lt : kk < len := (Nat.floor_lt hdiv_nonneg).mpr hdiv_lt
      refine ⟨kk, hkk_lt, hxs, ?_, ?_⟩
      · exact (le_div_iff₀ hstep_pos).mp (Nat.floor_le hdiv_nonneg)
      · have hlt := Nat.lt_floor_add_one (xx / step)
        have hcast : ((kk + 1 : ℕ) : ℝ) = (kk : ℝ) + 1 := by push_cast; rfl
        rw [hcast]
        exact (div_lt_iff₀ hstep_pos).mp hlt
  rw [hunion, cell0, Measure.smul_apply, Measure.restrict_apply hss, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_natCast len, ← ENNReal.ofReal_inv_of_pos hlen_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hlen_pos.ne', hpi_pos.ne']

private lemma cell0Pi_eq_sum_smallBox (len : ℕ) [NeZero len] :
    cell0Pi d = ((len : ENNReal) ^ d)⁻¹ •
      ∑ nn : Fin d → ZMod len, (smallBox d len).map (fun uu => gridPoint nn + uu) := by
  haveI : IsProbabilityMeasure cell0 := cell0_isProb
  haveI : IsProbabilityMeasure (smallCell len) := smallCell_isProb len
  rw [cell0Pi]
  apply Measure.pi_eq
  intro ss hss
  rw [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]
  have hterm : ∀ nn : Fin d → ZMod len,
      ((smallBox d len).map (fun uu => gridPoint nn + uu)) (Set.univ.pi ss) =
        ∏ jj : Fin d,
          ((smallCell len).map (fun xx => 2 * Real.pi * ((nn jj).val : ℝ) / len + xx)) (ss jj) := by
    intro nn
    have hmeas : Measurable (fun uu : Fin d → ℝ => gridPoint nn + uu) :=
      (continuous_const_add (gridPoint nn)).measurable
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hss)]
    have hpre : (fun uu : Fin d → ℝ => gridPoint nn + uu) ⁻¹' Set.univ.pi ss =
        Set.univ.pi fun jj => (fun xx : ℝ => gridPoint nn jj + xx) ⁻¹' ss jj := by
      ext uu; simp [Set.mem_pi]
    rw [hpre, smallBox, Measure.pi_pi]
    refine Finset.prod_congr rfl fun jj _ => ?_
    exact (Measure.map_apply (continuous_const_add _).measurable (hss jj)).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun (jj : Fin d) (mm : ZMod len) =>
      ((smallCell len).map (fun xx => 2 * Real.pi * (mm.val : ℝ) / len + xx)) (ss jj))]
  have hpow : ((len : ENNReal) ^ d)⁻¹ = ∏ _ : Fin d, (len : ENNReal)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun jj _ => ?_
  exact (cell0_apply_eq_sum_smallCell len (hss jj)).symm

theorem riemann_sum_momentum {len : ℕ} [NeZero len] (hh : (Fin d → ℝ) → ℝ) (lip : ℝ)
    (hlip_nonneg : 0 ≤ lip) (hh_cont : Continuous hh)
    (hh_per : ∀ qq qq' : Fin d → ℝ,
      (∀ jj : Fin d, ∃ mm : ℤ, qq' jj = qq jj + (mm : ℝ) * (2 * Real.pi)) → hh qq' = hh qq)
    (hh_lip : ∀ qq qq' : Fin d → ℝ, ∀ eta : ℝ, 0 ≤ eta →
      (∀ jj : Fin d, |qq jj - qq' jj| ≤ eta) → |hh qq - hh qq'| ≤ lip * eta) :
    |(1 / (len : ℝ) ^ d) * ∑ nn : Fin d → ZMod len, hh (gridPoint nn) -
        ∫ qq, hh qq ∂momentum d| ≤ lip * (2 * Real.pi / len) := by
  haveI : IsProbabilityMeasure (momentum d) := filterbounds_isProbabilityMeasure_momentum
  haveI : IsProbabilityMeasure cell0 := cell0_isProb
  haveI : IsProbabilityMeasure (smallCell len) := smallCell_isProb len
  haveI : IsProbabilityMeasure (smallBox d len) := by unfold smallBox; infer_instance
  have hlen_pos : (0 : ℝ) < len := Nat.cast_pos.mpr (NeZero.pos len)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hstep_nonneg : 0 ≤ 2 * Real.pi / len := by positivity
  have hbnd : ∀ qq : Fin d → ℝ, |hh qq| ≤ |hh 0| + lip * (2 * Real.pi) := by
    intro qq
    let qq' : Fin d → ℝ := fun jj => qq jj - (⌊qq jj / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi)
    have heq : hh qq = hh qq' := hh_per qq' qq fun jj => ⟨⌊qq jj / (2 * Real.pi)⌋, by
      simp only [qq']; ring⟩
    have hclose : ∀ jj : Fin d, |qq' jj - (0 : Fin d → ℝ) jj| ≤ 2 * Real.pi := by
      intro jj
      simp only [qq', Pi.zero_apply, sub_zero]
      have hlo : 0 ≤ qq jj - (⌊qq jj / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
        have := (le_div_iff₀ hpi_pos).mp (Int.floor_le (qq jj / (2 * Real.pi)))
        linarith
      have hhi : qq jj - (⌊qq jj / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
        have := (div_lt_iff₀ hpi_pos).mp (Int.lt_floor_add_one (qq jj / (2 * Real.pi)))
        linarith
      rw [abs_of_nonneg hlo]
      exact hhi.le
    have hdiff := hh_lip qq' 0 (2 * Real.pi) hpi_pos.le hclose
    rw [heq]
    linarith [abs_sub_abs_le_abs_sub (hh qq') (hh 0)]
  have hint_wrap : ∫ qq, hh qq ∂momentum d = ∫ qq, hh qq ∂cell0Pi d := by
    rw [← measurePreserving_wrapVec.map_eq,
      integral_map measurePreserving_wrapVec.measurable.aemeasurable hh_cont.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun qq => ?_)
    refine (hh_per qq (wrapVec qq) fun jj => ?_).symm
    simp only [wrapVec, wrapCell]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have hint_grid : ∫ qq, hh qq ∂cell0Pi d =
      (1 / (len : ℝ) ^ d) * ∑ nn : Fin d → ZMod len,
        ∫ uu, hh (gridPoint nn + uu) ∂smallBox d len := by
    rw [cell0Pi_eq_sum_smallBox len, integral_smul_measure, smul_eq_mul]
    have hcoef : (((len : ENNReal) ^ d)⁻¹).toReal = 1 / (len : ℝ) ^ d := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, one_div]
    rw [hcoef]
    congr 1
    have hint_each : ∀ nn ∈ (Finset.univ : Finset (Fin d → ZMod len)),
        Integrable hh ((smallBox d len).map (fun uu => gridPoint nn + uu)) := by
      intro nn _
      have hmeas : Measurable (fun uu : Fin d → ℝ => gridPoint nn + uu) :=
        (continuous_const_add _).measurable
      haveI : IsFiniteMeasure ((smallBox d len).map (fun uu => gridPoint nn + uu)) := by
        constructor
        rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
        exact lt_top_iff_ne_top.mpr ENNReal.one_ne_top
      exact Integrable.mono' (integrable_const (|hh 0| + lip * (2 * Real.pi)))
        hh_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun qq => by
          simpa [Real.norm_eq_abs] using hbnd qq)
    rw [integral_finset_sum_measure hint_each]
    refine Finset.sum_congr rfl fun nn _ => ?_
    exact integral_map (continuous_const_add _).measurable.aemeasurable hh_cont.aestronglyMeasurable
  have hae_box : ∀ᵐ uu ∂smallBox d len, ∀ jj : Fin d, |uu jj| ≤ 2 * Real.pi / len := by
    let boxSet : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Ico (0 : ℝ) (2 * Real.pi / len)
    have hmeas_box : MeasurableSet boxSet := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hfull : smallBox d len boxSet = 1 := by
      rw [smallBox, Measure.pi_pi]
      refine Finset.prod_eq_one fun jj _ => ?_
      rw [smallCell, Measure.smul_apply, Measure.restrict_apply measurableSet_Ico, Set.inter_self,
        Real.volume_Ico, sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
      have hmul : (len : ℝ) / (2 * Real.pi) * (2 * Real.pi / len) = 1 := by
        field_simp [hlen_pos.ne', hpi_pos.ne']
      rw [hmul, ENNReal.ofReal_one]
    have hnull : smallBox d len boxSetᶜ = 0 := by
      rw [measure_compl hmeas_box (measure_ne_top _ _), measure_univ, hfull, tsub_self]
    have hae : ∀ᵐ uu ∂smallBox d len, uu ∈ boxSet := by
      rw [ae_iff]
      exact hnull
    filter_upwards [hae] with uu huu jj
    have hj := huu jj (Set.mem_univ jj)
    rw [abs_of_nonneg hj.1]
    exact hj.2.le
  have hcell_err : ∀ nn : Fin d → ZMod len,
      |hh (gridPoint nn) - ∫ uu, hh (gridPoint nn + uu) ∂smallBox d len| ≤
        lip * (2 * Real.pi / len) := by
    intro nn
    have hint_shift : Integrable (fun uu => hh (gridPoint nn + uu)) (smallBox d len) :=
      Integrable.mono' (integrable_const (|hh 0| + lip * (2 * Real.pi)))
        (hh_cont.comp (continuous_const_add _)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun uu => by simpa [Real.norm_eq_abs] using hbnd _)
    have hconst : hh (gridPoint nn) = ∫ _ : Fin d → ℝ, hh (gridPoint nn) ∂smallBox d len := by
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hconst, ← integral_sub (integrable_const _) hint_shift]
    calc
      |∫ uu, (hh (gridPoint nn) - hh (gridPoint nn + uu)) ∂smallBox d len|
          ≤ ∫ uu, |hh (gridPoint nn) - hh (gridPoint nn + uu)| ∂smallBox d len := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun uu => hh (gridPoint nn) - hh (gridPoint nn + uu))
      _ ≤ ∫ _ : Fin d → ℝ, lip * (2 * Real.pi / len) ∂smallBox d len := by
            refine integral_mono_ae ((integrable_const _).sub hint_shift).abs (integrable_const _) ?_
            filter_upwards [hae_box] with uu huu
            refine hh_lip (gridPoint nn) (gridPoint nn + uu) (2 * Real.pi / len) hstep_nonneg
              fun jj => ?_
            simpa [Pi.add_apply, sub_add_cancel_left, abs_neg] using huu jj
      _ = lip * (2 * Real.pi / len) := by
            rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hint_wrap, hint_grid, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (len : ℝ) ^ d)]
  calc
    (1 / (len : ℝ) ^ d) * |∑ nn : Fin d → ZMod len,
          (hh (gridPoint nn) - ∫ uu, hh (gridPoint nn + uu) ∂smallBox d len)|
        ≤ (1 / (len : ℝ) ^ d) * ∑ nn : Fin d → ZMod len,
            |hh (gridPoint nn) - ∫ uu, hh (gridPoint nn + uu) ∂smallBox d len| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (len : ℝ) ^ d) * ∑ _ : Fin d → ZMod len, (lip * (2 * Real.pi / len)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun nn _ => hcell_err nn) (by positivity)
    _ = lip * (2 * Real.pi / len) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
          have hpow : ((len : ℝ) ^ d) ≠ 0 := pow_ne_zero d hlen_pos.ne'
          field_simp [hpow]


/-- The grid average of a Lipschitz function of the free energy. -/
theorem grid_average_profile (profile : ℝ → ℂ) (lip : ℝ) (hlip0 : 0 ≤ lip)
    (hlip : ∀ value other : ℝ, ‖profile value - profile other‖ ≤ lip * |value - other|)
    (len : ℕ) [NeZero len] :
    ‖(∑ nn : Fin d → ZMod len, profile (gridDispersion nn)) / (len : ℂ) ^ d -
        ∫ qq, profile (dispersion qq) ∂momentum d‖ ≤ (4 * Real.pi * (d : ℝ) * lip) / (len : ℝ) := by
  haveI : IsProbabilityMeasure (momentum d) := filterbounds_isProbabilityMeasure_momentum
  set total := (∑ nn : Fin d → ZMod len, profile (gridDispersion nn)) / (len : ℂ) ^ d with htotal
  set mean := ∫ qq, profile (dispersion qq) ∂momentum d with hmean
  have hprofile : Continuous profile := by
    refine (LipschitzWith.of_dist_le_mul (K := lip.toNNReal) fun value other => ?_).continuous
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hlip0]
    exact hlip value other
  have hcont : Continuous fun qq : Fin d → ℝ => profile (dispersion qq) :=
    hprofile.comp filterbounds_continuous_dispersion
  by_cases hzero : total - mean = 0
  · rw [hzero, norm_zero]
    positivity
  have hnorm : (0 : ℝ) < ‖total - mean‖ := norm_pos_iff.mpr hzero
  set phase : ℂ := (starRingEnd ℂ) (total - mean) / (‖total - mean‖ : ℂ) with hphase
  have hphase1 : ‖phase‖ = 1 := by
    rw [hphase, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self hnorm.ne']
  have hdisp (qq qq' : Fin d → ℝ) (eta : ℝ) (hh : ∀ jj, |qq jj - qq' jj| ≤ eta) :
      |dispersion qq - dispersion qq'| ≤ 2 * d * eta := by
    have hrw : dispersion qq - dispersion qq' = -2 * ∑ jj : Fin d, (Real.cos (qq jj) - Real.cos (qq' jj)) := by
      rw [dispersion_eq_neg_two_sum_cos, dispersion_eq_neg_two_sum_cos, Finset.sum_sub_distrib]
      ring
    rw [hrw, abs_mul, abs_neg, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) zero_le_two
    calc ∑ jj : Fin d, |Real.cos (qq jj) - Real.cos (qq' jj)| ≤ ∑ _jj : Fin d, eta :=
          Finset.sum_le_sum fun jj _ => (abs_cos_sub_cos_le_local _ _).trans (hh jj)
      _ = d * eta := by simp
  let observed : (Fin d → ℝ) → ℝ := fun qq => (phase * profile (dispersion qq)).re
  have hriemann := riemann_sum_momentum (d := d) (len := len) observed (lip * (2 * d)) (by positivity)
    (Complex.continuous_re.comp (continuous_const.mul hcont))
    (fun qq qq' hper => by
      have hsame : dispersion qq' = dispersion qq := by
        rw [dispersion_eq_neg_two_sum_cos, dispersion_eq_neg_two_sum_cos]
        congr 1
        refine Finset.sum_congr rfl fun jj _ => ?_
        obtain ⟨mm, hmm⟩ := hper jj
        rw [hmm, Real.cos_add_int_mul_two_pi]
      simp only [observed, hsame])
    (fun qq qq' eta heta hh => by
      have hsub : observed qq - observed qq' = (phase * (profile (dispersion qq) - profile (dispersion qq'))).re := by
        simp only [observed]
        rw [mul_sub, Complex.sub_re]
      rw [hsub]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, hphase1, one_mul]
      refine (hlip _ _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hdisp qq qq' eta hh) hlip0)
  have hint : Integrable (fun qq : Fin d → ℝ => profile (dispersion qq)) (momentum d) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (‖profile 0‖ + lip * (2 * d)) (.of_forall fun qq => ?_)
    have hbound : |dispersion qq| ≤ 2 * d := by
      rw [dispersion_eq_neg_two_sum_cos, abs_mul, abs_neg, abs_two]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) zero_le_two
      calc ∑ jj : Fin d, |Real.cos (qq jj)| ≤ ∑ _jj : Fin d, (1 : ℝ) := Finset.sum_le_sum fun jj _ => Real.abs_cos_le_one _
        _ = d := by simp
    have hstep := hlip (dispersion qq) 0
    rw [sub_zero] at hstep
    calc ‖profile (dispersion qq)‖ = ‖profile 0 + (profile (dispersion qq) - profile 0)‖ := by rw [add_sub_cancel]
      _ ≤ ‖profile 0‖ + ‖profile (dispersion qq) - profile 0‖ := norm_add_le _ _
      _ ≤ ‖profile 0‖ + lip * (2 * d) := by gcongr; exact hstep.trans (mul_le_mul_of_nonneg_left hbound hlip0)
  have hgrid : (1 / (len : ℝ) ^ d) * ∑ nn : Fin d → ZMod len, observed (gridPoint nn) = (phase * total).re := by
    have hcast : (phase * total) = ((1 / (len : ℝ) ^ d : ℝ) : ℂ) * ∑ nn : Fin d → ZMod len, phase * profile (gridDispersion nn) := by
      rw [htotal, ← Finset.mul_sum]
      push_cast
      ring
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
    simp only [observed, gridDispersion_eq_dispersion_gridPoint]
  have hintegral : ∫ qq, observed qq ∂momentum d = (phase * mean).re := by
    rw [hmean, ← integral_const_mul]
    exact integral_re (hint.const_mul phase)
  rw [hgrid, hintegral, ← Complex.sub_re, ← mul_sub] at hriemann
  have hself : (phase * (total - mean)).re = ‖total - mean‖ := by
    rw [hphase, div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_div, Complex.ofReal_re, sq,
      mul_div_assoc, div_self hnorm.ne', mul_one]
  rw [hself, abs_of_pos hnorm] at hriemann
  refine hriemann.trans (le_of_eq ?_)
  ring

end AndersonDiffusion.Walk
