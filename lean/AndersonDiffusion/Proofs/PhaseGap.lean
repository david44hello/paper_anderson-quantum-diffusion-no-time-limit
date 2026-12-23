-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Equicontinuity
public import AndersonDiffusion.Proofs.FilterBounds

/-!
# The mean phase gap and the seminorm `ψ_k`

Twice the mean gap `𝔼[Z_{u,0} - Re Z_{u,k}]` is `𝔼‖(W_k - 1) U_u F(H) e₀‖²`, and the square root of
this number differs from `ψ_k(u)` by at most `C_F^{(2)} |k|`, by Lemma 4.1(2). This is used in
Lemma 4.4(5) and in Section 6.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace Fields

variable {F : ℝ → ℂ}

def gap (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (u : ℝ) :=
  ∫ ω, ((charZ g F u 0 ω).re - (charZ g F u k ω).re) ∂disorder d

def displacement (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (u : ℝ) (ω : Disorder d) :=
  ‖phaseOp k (wave g F u ω) - wave g F u ω‖

theorem phase_delta (k : Vec d) : phaseOp k (delta 0) = delta 0 := by
  ext x
  by_cases h : x = 0
  · subst x
    simp [dotSite]
  · simp [delta_apply, h]

theorem zero_phase (v : State d) : phaseOp 0 v = v := by
  ext x
  simp [dotSite]

theorem displacement_squared (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (u : ℝ) (ω : Disorder d) :
    displacement g F k u ω ^ 2 = 2 * ((charZ g F u 0 ω).re - (charZ g F u k ω).re) := by
  rw [displacement, norm_sub_rev, norm_sub_sq (𝕜 := ℂ), norm_phaseOp_apply,
    char_inner, char_inner, zero_phase]
  change _ - 2 * (inner ℂ _ _).re + _ = 2 * (RCLike.re (inner ℂ _ _) - _)
  rw [inner_self_eq_norm_sq]
  ring

theorem displacement_bound (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (u : ℝ) (ω : Disorder d) :
    displacement g F k u ω ≤ 2 * ‖wave g F u ω‖ :=
  (norm_sub_le _ _).trans_eq (by rw [norm_phaseOp_apply, two_mul])

theorem displacement_meas (g : ℝ) (hF : IsTestFunction F) (k : Vec d) (u : ℝ) :
    Measurable (displacement g F k u) := by
  have hw := wave_meas (d := d) g u hF
  exact meas_norm (v := fun ω => phaseOp k (wave g F u ω) - wave g F u ω)
    (fun i => ((phase k).act _ hw i).sub (hw i))

theorem displacement_mem (g : ℝ) (hF : IsTestFunction F) (k : Vec d) (u : ℝ) :
    MemLp (displacement g F k u) 2 (disorder d) := by
  obtain ⟨C, hC⟩ := wave_bounded d g hF
  refine MemLp.of_bound (displacement_meas g hF k u).aestronglyMeasurable (2*C)
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ displacement g F k u ω from norm_nonneg _)]
  exact (displacement_bound _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (hC u ω) zero_le_two)

theorem gap_eq (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (u : ℝ) :
    2 * gap g F k u = ∫ ω, displacement g F k u ω ^ 2 ∂disorder d := by
  simp_rw [displacement_squared, integral_const_mul]
  rfl

theorem gap_nonneg (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (u : ℝ) : 0 ≤ gap g F k u := by
  have he := gap_eq g F k u
  exact nonneg_of_mul_nonneg_right (he.symm ▸ integral_nonneg (fun _ => sq_nonneg _))
    zero_lt_two

theorem gap_bounded (g : ℝ) (hF : IsTestFunction F) (k : Vec d) :
    ∃ C, ∀ u, gap g F k u ≤ C := by
  obtain ⟨C,hC⟩ := wave_bounded d g hF
  refine ⟨(2*C)^2 / 2, fun u => ?_⟩
  rw [le_div_iff₀ zero_lt_two, mul_comm, gap_eq]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (integrable_const ((2*C)^2)) (.of_forall fun ω => ?_)).trans_eq (integral_const _ |>.trans ?_)
  · exact pow_le_pow_left₀ (norm_nonneg _)
      ((displacement_bound _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (hC u ω) zero_le_two)) _
  · simp

theorem gap_cont (g : ℝ) (hF : IsTestFunction F) (k : Vec d) : Continuous (gap g F k) := by
  obtain ⟨C,hC⟩ := wave_bounded d g hF
  have he : gap g F k = fun u => (∫ ω, displacement g F k u ω ^ 2 ∂disorder d) / 2 := by
    funext u
    rw [← gap_eq]
    ring
  rw [he]
  refine Continuous.div_const (continuous_of_dominated
    (fun u => ((displacement_meas g hF k u).pow_const 2).aestronglyMeasurable)
    (bound := fun _ => (2*C)^2) (fun u => .of_forall fun ω => ?_)
    (integrable_const _) (.of_forall fun ω => ?_)) _
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((displacement_bound _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (hC u ω) zero_le_two)) _
  · have hw : Continuous (fun t => wave g F t ω) :=
      (continuous_evol (A := hamiltonian g ω)).clm_apply continuous_const
    exact (((phaseOp k).continuous.comp hw).sub hw).norm.pow _

theorem point_pair (g : ℝ) (hF : IsTestFunction F) (k : Vec d) (u : ℝ) (ω : Disorder d) :
    |‖jump g F k u 0 ω‖ - displacement g F k u ω| ≤ 2 * √d * fourierWeight F * ‖k‖ := by
  let U := evol (hamiltonian g ω) u
  let B := filterOp F (hamiltonian g ω)
  have hsub : jump g F k u 0 ω - (phaseOp k (wave g F u ω) - wave g F u ω) =
      -(U (comm (phaseOp k) B (delta 0))) := by
    have hw : wave g F 0 ω = B (delta 0) := by rw [wave, evol_zero]; rfl
    unfold jump
    rw [hw]
    change phaseOp k (U (B _)) - U (phaseOp k (B _)) -
      (phaseOp k (U (B _)) - U (B _)) = -(U (phaseOp k (B _) - B (phaseOp k (delta 0))))
    rw [phase_delta, map_sub]
    abel
  unfold displacement
  apply (abs_norm_sub_norm_le _ _).trans
  rw [hsub, norm_neg, show ‖U (comm (phaseOp k) B (delta 0))‖ = ‖comm (phaseOp k) B (delta 0)‖
    from norm_evol_apply (hamiltonian_isSelfAdjoint g ω) u _]
  apply ((comm _ _).le_opNorm _).trans
  rw [norm_delta, mul_one]
  exact lemma_4_1_2_proof F hF g ω k

theorem psi_gap (g : ℝ) (hF : IsTestFunction F) (k : Vec d) (u : ℝ) :
    |phaseSeminorm g F k u - √(2 * gap g F k u)| ≤ 2 * √d * fourierWeight F * ‖k‖ := by
  let c := 2 * √d * fourierWeight F * ‖k‖
  have hc : 0 ≤ c := by
    have hw := filterbounds_weight_nonneg F
    unfold c
    positivity
  have hi : MemLp (fun _ => c) 2 (disorder d) := memLp_const _
  have he : √(∫ _ : Disorder d, c ^ 2 ∂disorder d) = c := by simp [Real.sqrt_sq hc]
  have hj := jump_mem g hF k u 0
  have hv := displacement_mem g hF k u
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    rw [add_comm, gap_eq, ← psi_shift hF g k u 0]
    have hh := l2_triangle (r := fun ω => ‖jump g F k u 0 ω‖) hv hi
      (fun _ => norm_nonneg _) (fun _ => hc) (fun _ => norm_nonneg _)
      (fun ω => sub_le_iff_le_add'.mp (abs_le.mp (point_pair g hF k u ω)).2)
    rw [he] at hh
    exact hh
  · apply sub_le_iff_le_add.mpr
    rw [add_comm, gap_eq, ← psi_shift hF g k u 0]
    have hh := l2_triangle (r := displacement g F k u) hj hi
      (fun _ => norm_nonneg _) (fun _ => hc) (fun _ => norm_nonneg _)
      (fun ω => sub_le_iff_le_add'.mp ((abs_sub_le_iff.mp (point_pair g hF k u ω)).2))
    rw [he] at hh
    exact hh

end Fields
end AndersonDiffusion
