-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.PhaseGap
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Lemma 4.4(5): the Laplace bound (4.3)

The averaging bound of Lemma 4.4(3) and the Cauchy--Schwarz inequality bound `ψ_k(s)`, `0 ≤ s ≤ h`,
by the mean phase gap over `[0, 2h]`. The weight `exp(-2ηu)` with `η = 1/(2h)` is at least `e⁻²`
there, which gives the Laplace average in (4.3).
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace Fields

open Set
variable {F : ℝ → ℂ}

theorem root_average {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    {h : ℝ} (hh : 0 < h) :
    (∫ t in (0 : ℝ)..2*h, √(2 * f t)) ≤
    √(2*h) * √(2 * ∫ t in (0 : ℝ)..2*h, f t) := by
  let μ := volume.restrict (Ioc (0:ℝ) (2*h))
  have hi : Integrable f μ := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hs : ∀ t, √(2 * f t) ^ 2 = 2 * f t := fun t =>
    Real.sq_sqrt (mul_nonneg zero_le_two (hn t))
  have hc : Continuous (fun t => √(2 * f t)) := (continuous_const.mul hf).sqrt
  have hl : MemLp (fun t => √(2 * f t)) 2 μ := by
    apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    simp_rw [hs]
    exact hi.const_mul _
  have hcs := cauchy (memLp_const (μ := μ) (p := 2) (1:ℝ)) hl
    (fun _ => zero_le_one) (fun _ => Real.sqrt_nonneg _)
  have h2 : (0:ℝ) ≤ 2*h := by positivity
  simpa only [hs, μ, one_mul, one_pow, integral_const, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal h2, smul_eq_mul,
    mul_one, integral_const_mul, intervalIntegral.integral_of_le h2] using hcs

theorem cesaro_bound (g : ℝ) (hF : IsTestFunction F) (k : Vec d)
    (h s : ℝ) (hh : 0 < h) (hs : s ∈ Icc 0 h) :
    phaseSeminorm g F k s ≤
      4 * √((∫ t in (0:ℝ)..2*h, gap g F k t) / h) + 4 * (2 * √d * fourierWeight F) * ‖k‖ := by
  let c := 2 * √d * fourierWeight F * ‖k‖
  let f := gap g F k
  have hf : Continuous f := gap_cont g hF k
  have hn : ∀ t, 0 ≤ f t := gap_nonneg _ _ _
  have hr : Continuous (fun t => √(2 * f t)) := (continuous_const.mul hf).sqrt
  have hm : (∫ t in (0:ℝ)..2*h, phaseSeminorm g F k t) ≤
      ∫ t in (0:ℝ)..2*h, √(2 * f t) + c := by
    refine intervalIntegral.integral_mono_on (by positivity)
      ((psi_cont g hF k).intervalIntegrable _ _) ((hr.add continuous_const).intervalIntegrable _ _)
      (fun t _ => ?_)
    exact sub_le_iff_le_add'.mp (abs_le.mp (psi_gap g hF k t)).2
  rw [intervalIntegral.integral_add (hr.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  have hstep := (psi_average g hF k h s hh hs).trans
    (mul_le_mul_of_nonneg_left (hm.trans (add_le_add (root_average hf hn hh) le_rfl)) (by positivity))
  let a := ∫ t in (0:ℝ)..2*h, f t
  have ha : 0 ≤ a := intervalIntegral.integral_nonneg_of_forall (by positivity) hn
  refine hstep.trans_eq ?_
  change 2/h * (√(2*h) * √(2*a) + 2*h * c) = 4 * √(a/h) + _
  have he : √(2*h) * √(2*a) = 2*h * √(a/h) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp
  rw [he]
  unfold c
  field_simp
  ring

theorem laplace_majorant {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hb : ∃ C, ∀ t, f t ≤ C) {h : ℝ} (hh : 0 < h) :
    (∫ t in (0:ℝ)..2*h, f t) / h ≤ Real.exp 1 ^ 2 *
      (2 * (1 / (2 * h)) * ∫ u in Ioi (0:ℝ), Real.exp (-(2 * (1 / (2 * h)) * u)) * f u) := by
  let r := 2 * (1 / (2*h))
  let b := fun t => Real.exp (-(r*t)) * f t
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨C,hC⟩ := hb
  have hi : IntegrableOn b (Ioi 0) := by
    have he := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0).mul_const C
    apply he.mono' (show Continuous b from by unfold b; fun_prop).aestronglyMeasurable
    refine .of_forall fun t => ?_
    unfold b
    rw [neg_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hn _))]
    exact mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le
  have hi' : Ioc 0 (2*h) ⊆ Ioi 0 := fun _ hx => hx.1
  have hm : (∫ t in (0:ℝ)..2*h, f t) ≤ Real.exp 1 ^ 2 * ∫ t in Ioi (0:ℝ), b t := by
    rw [intervalIntegral.integral_of_le (by positivity), ← integral_const_mul]
    have hp : ∀ t, 0 ≤ Real.exp 1 ^ 2 * b t :=
      fun t => mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (hn _))
    have hbi : IntegrableOn (fun t => Real.exp 1 ^ 2 * b t) (Ioi 0) := hi.const_mul _
    refine le_trans ?_ (setIntegral_mono_set hbi (.of_forall hp) (ae_of_all _ hi'))
    refine setIntegral_mono_on (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hbi.mono_set hi') measurableSet_Ioc (fun t ht => ?_)
    have ht' : r * t ≤ 2 :=
      (mul_le_mul_of_nonneg_left ht.2 hr.le).trans_eq (by unfold r; field_simp)
    unfold b
    rw [← mul_assoc, sq, ← Real.exp_add, ← Real.exp_add]
    exact le_mul_of_one_le_left (hn _) (Real.one_le_exp_iff.mpr (by linarith))
  refine (div_le_div_of_nonneg_right hm hh.le).trans_eq ?_
  change _ = Real.exp 1 ^ 2 * (r * ∫ t in Ioi (0:ℝ), b t)
  unfold r
  field_simp

end Fields

theorem lemma_4_4_5_proof (F : ℝ → ℂ) (hF : IsTestFunction F) (g : ℝ)
    (k : Vec d) (h s : ℝ) (hh : 0 < h) (hs : s ∈ Set.Icc 0 h) :
    phaseSeminorm g F k s ≤
      4 * Real.exp 1 * √(2 * (1 / (2 * h)) * ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(2 * (1 / (2 * h)) * u)) *
            ∫ ω, ((charZ g F u 0 ω).re - (charZ g F u k ω).re) ∂disorder d) +
        4 * (2 * √d * fourierWeight F) * ‖k‖ := by
  refine (Fields.cesaro_bound g hF k h s hh hs).trans (add_le_add ?_ le_rfl)
  have hle := Real.sqrt_le_sqrt (Fields.laplace_majorant (Fields.gap_cont g hF k)
    (Fields.gap_nonneg _ _ _) (Fields.gap_bounded g hF k) hh)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at hle
  rw [mul_assoc 4]
  exact mul_le_mul_of_nonneg_left hle (by norm_num)

end AndersonDiffusion
