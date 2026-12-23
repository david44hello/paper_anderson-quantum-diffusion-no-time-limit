-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Quadratic
public import Mathlib.Tactic.FieldSimp

/-!
# Lemma 4.4(3) and (4): the averaging bound and the change of the characteristic function

`ψ_k` is continuous, and the subadditivity gives `ψ_k(s) ≤ (2/h) ∫₀^{2h} ψ_k(u) du` for
`0 ≤ s ≤ h`. The Cauchy--Schwarz inequality and the shift invariance give
`𝔼|Z_{t+s,k} - Z_{t,k}| ≤ (𝔼‖F(H)e₀‖²)^{1/2} ψ_k(s)`.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace Fields

variable {F : ℝ → ℂ}

theorem psi_cont (g : ℝ) (hF : IsTestFunction F) (k : Vec d) :
    Continuous (phaseSeminorm g F k) := by
  have he : phaseSeminorm g F k = fun s =>
      √(∫ ω, ‖jump g F k s 0 ω‖ ^ 2 ∂disorder d) :=
    funext fun s => (psi_shift hF g k s 0).symm
  rw [he]
  obtain ⟨C,hC⟩ := wave_bounded d g hF
  apply Continuous.sqrt
  apply continuous_of_dominated (bound := fun _ => (2 * C) ^ 2)
  · exact fun s => ((jump_meas g hF k s 0).pow_const 2).aestronglyMeasurable
  · intro s
    refine .of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((jump_norm_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (hC 0 ω) zero_le_two)) _
  · exact integrable_const _
  · refine .of_forall fun ω => ?_
    have hc := continuous_evol (A := hamiltonian g ω)
    exact (((continuous_const.mul hc).sub
      (hc.mul continuous_const)).clm_apply continuous_const).norm.pow 2

theorem psi_average (g : ℝ) (hF : IsTestFunction F) (k : Vec d)
    (h s : ℝ) (hh : 0 < h) (hs : s ∈ Set.Icc 0 h) :
    phaseSeminorm g F k s ≤ 2 / h * ∫ u in (0 : ℝ)..(2 * h), phaseSeminorm g F k u := by
  let p := phaseSeminorm g F k
  have hp : Continuous p := psi_cont g hF k
  have hi : IntervalIntegrable p volume 0 (2*h) := hp.intervalIntegrable _ _
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (2*h))] p :=
    .of_forall (psi_nonneg _ _ _)
  have ht : IntervalIntegrable (fun u => p (u+s)) volume 0 h :=
    (hp.comp (continuous_id.add (continuous_const (y := s)))).intervalIntegrable 0 h
  have hm : (∫ _ in (0:ℝ)..h, p s) ≤ ∫ u in (0:ℝ)..h, p (u+s) + p u := by
    apply intervalIntegral.integral_mono_on hh.le intervalIntegrable_const
      (ht.add (hp.intervalIntegrable _ _))
    intro u _
    have he := psi_add g hF k (u+s) (-u)
    rw [show u+s+ -u = s by ring, psi_even g hF] at he
    exact he
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_add ht
    (hp.intervalIntegrable _ _), intervalIntegral.integral_comp_add_right, zero_add] at hm
  have ha := intervalIntegral.integral_mono_interval hs.1 (le_add_of_nonneg_left hh.le)
    (show h + s ≤ 2*h by linarith [hs.2]) hn hi
  have hb := intervalIntegral.integral_mono_interval le_rfl hh.le (by linarith : h ≤ 2*h) hn hi
  have hbound := hm.trans (add_le_add ha hb)
  change p s ≤ 2 / h * ∫ u in (0:ℝ)..(2*h), p u
  rw [div_mul_eq_mul_div, le_div_iff₀ hh]
  linarith

theorem char_inner (g t : ℝ) (F : ℝ → ℂ) (k : Vec d) (ω : Disorder d) :
    charZ g F t k ω = ⟪wave g F t ω, phaseOp k (wave g F t ω)⟫_ℂ := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [RCLike.inner_apply, phaseOp_apply, mul_assoc, Complex.mul_conj', Complex.ofReal_pow]

theorem char_meas (g t : ℝ) (hF : IsTestFunction F) (k : Vec d) :
    Measurable (charZ g F t k) := by
  unfold charZ
  exact Measurable.tsum (fun x => measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp ((wave_meas g t hF x).norm.pow_const 2)))

theorem char_cont (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (ω : Disorder d) :
    Continuous (fun t => charZ g F t k ω) := by
  have hw : Continuous (fun t => wave g F t ω) :=
    (continuous_evol (A := hamiltonian g ω)).clm_apply continuous_const
  simp_rw [char_inner]
  exact hw.inner (𝕜 := ℂ) ((phaseOp k).continuous.comp hw)

theorem char_norm (g t : ℝ) (F : ℝ → ℂ) (k : Vec d) (ω : Disorder d) :
    ‖charZ g F t k ω‖ ≤ ‖wave g F t ω‖ ^ 2 := by
  rw [char_inner]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [norm_phaseOp_apply, sq])

theorem char_diff (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (s t : ℝ) (ω : Disorder d) :
    ‖charZ g F (t+s) k ω - charZ g F t k ω‖ ≤ ‖wave g F t ω‖ * ‖jump g F k s t ω‖ := by
  let U := evol (hamiltonian g ω) s
  let v := wave g F t ω
  have hu := evol_mem_unitary (hamiltonian_isSelfAdjoint g ω) s
  have he : wave g F (t+s) ω = U v := by
    unfold wave
    rw [add_comm t s, evol_add]
    rfl
  have hj : jump g F k s t ω = phaseOp k (U v) - U (phaseOp k v) := rfl
  rw [char_inner, char_inner, he, ← ContinuousLinearMap.inner_map_map_of_mem_unitary hu v
    (phaseOp k v), ← inner_sub_right, ← hj]
  exact (norm_inner_le_norm _ _).trans_eq
    (by rw [show ‖U v‖ = ‖v‖ from norm_evol_apply (hamiltonian_isSelfAdjoint g ω) s _])

end Fields

theorem lemma_4_4_3_proof (F : ℝ → ℂ) (hF : IsTestFunction F) (g : ℝ)
    (k : Vec d) (h s : ℝ) (hh : 0 < h) (hs : s ∈ Set.Icc 0 h) :
    phaseSeminorm g F k s ≤ 2 / h * ∫ u in (0 : ℝ)..(2 * h), phaseSeminorm g F k u :=
  Fields.psi_average g hF k h s hh hs

theorem lemma_4_4_4_proof (F : ℝ → ℂ) (hF : IsTestFunction F) (g : ℝ)
    (k : Vec d) (s t : ℝ) :
    ∫ ω, ‖charZ g F (t + s) k ω - charZ g F t k ω‖ ∂disorder d ≤
      √(avgMass d g F) * phaseSeminorm g F k s := by
  have hw := Fields.wave_mem d g t hF
  have hj := Fields.jump_mem g hF k s t
  have hcs := Fields.cauchy hw hj (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (hw.integrable_mul hj) (.of_forall fun ω => Fields.char_diff _ _ _ _ _ _)).trans (hcs.trans_eq ?_)
  rw [Fields.psi_shift hF]
  simp_rw [Fields.wave_norm_eq]
  rfl

end AndersonDiffusion
