-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Random
public import AndersonDiffusion.Proofs.ModelRows
public import Mathlib.Tactic.Positivity

/-!
# Comparison of the commutators at two spectral parameters

`𝔼‖[W_k, G(z₀)]e₀‖²` is at most a constant times `𝔼‖[W_k, G(z)]e₀‖²`. This is the shift from
`E + η r_free(E)` to `E + iη` in the proof of the bound (1.10) in Section 7. It uses the resolvent
shift and the cyclicity of the trace per unit volume.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace Fields
variable {χ : Site d → ℂ} {A B : Disorder d → Op d}

theorem mean_square_int (ha : Covariant transport χ A) {C : ℝ} (hb : ∀ ω, ‖A ω‖ ≤ C) :
    Integrable (fun ω => ‖A ω (delta 0)‖ ^ 2) (disorder d) :=
  sq_integrable (v := fun ω => A ω (delta 0)) (fun i => ha.meas_entry i 0)
    (C := C) (fun ω => ((A ω).le_opNorm _).trans (by rw [norm_delta, mul_one]; exact hb ω))

theorem adj_square_int (ha : Covariant transport χ A) {C : ℝ} (hb : ∀ ω, ‖A ω‖ ≤ C) :
    Integrable (fun ω => ‖star (A ω) (delta 0)‖ ^ 2) (disorder d) := by
  refine sq_integrable (v := fun ω => star (A ω) (delta 0)) ?_ (C := C) (fun ω => ?_)
  · intro i
    have he (ω) : (star (A ω) (delta 0)) i = conj (A ω (delta i) 0) :=
      Covariant.adjoint_entry _ _ _
    simp_rw [he]
    exact Complex.continuous_conj.measurable.comp (ha.meas_entry 0 i)
  · exact ((star (A ω)).le_opNorm _).trans
      (by rw [norm_delta, mul_one]; exact (ContinuousLinearMap.adjoint.norm_map (A ω)).le.trans (hb ω))

theorem left_bound {C : ℝ} (hb : ∀ ω, ‖B ω‖ ≤ C)
    (hi : Integrable (fun ω => ‖A ω (delta 0)‖ ^ 2) (disorder d)) :
    (∫ ω, ‖(B ω * A ω) (delta 0)‖ ^ 2 ∂disorder d) ≤
      C ^ 2 * ∫ ω, ‖A ω (delta 0)‖ ^ 2 ∂disorder d := by
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hi.const_mul _)
  refine .of_forall fun ω => ?_
  change ‖B ω (A ω (delta 0))‖ ^ 2 ≤ C ^ 2 * ‖A ω (delta 0)‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((B ω).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb ω) (norm_nonneg _))) _

theorem swap (ha : Covariant transport χ A) (hχ : ∀ x, ‖χ x‖ = 1) :
    (∫ ω, ‖A ω (delta 0)‖ ^ 2 ∂disorder d) =
      ∫ ω, ‖star (A ω) (delta 0)‖ ^ 2 ∂disorder d :=
  ha.trace_swap (disorder d) transport_measure hχ

set_option maxHeartbeats 500000 in
theorem two_sided (ha : Covariant transport χ A) (hχ : ∀ x, ‖χ x‖ = 1)
    (hb : Covariant transport 1 B) {C M : ℝ} (hb' : ∀ ω, ‖B ω‖ ≤ C) (ha' : ∀ ω, ‖A ω‖ ≤ M) :
    (∫ ω, ‖(B ω * A ω * B ω) (delta 0)‖ ^ 2 ∂disorder d) ≤
      C ^ 4 * ∫ ω, ‖A ω (delta 0)‖ ^ 2 ∂disorder d := by
  have hab := ha.mul hb
  rw [mul_one] at hab
  have hab' (ω) : ‖A ω * B ω‖ ≤ M * C := (norm_mul_le _ _).trans
    (mul_le_mul (ha' ω) (hb' ω) (norm_nonneg _) ((norm_nonneg _).trans (ha' ω)))
  have hleft := left_bound hb' (mean_square_int hab hab')
  have hright := left_bound (B := fun ω => star (B ω)) (A := fun ω => star (A ω))
    (C := C) (fun ω => (ContinuousLinearMap.adjoint.norm_map (B ω)).le.trans (hb' ω)) (adj_square_int ha ha')
  simp_rw [mul_assoc]
  refine hleft.trans ?_
  rw [swap hab hχ, swap ha hχ, show C ^ 4 = C ^ 2 * C ^ 2 by ring, mul_assoc]
  simp_rw [star_mul]
  exact mul_le_mul_of_nonneg_left hright (sq_nonneg _)

end Fields

theorem commutator_comparison_proof (g : ℝ) (k : Vec d) (z₀ z : ℂ) (hz₀ : 0 < z₀.im) (hz : 0 < z.im) :
    ∫ ω, ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z₀) (delta 0)‖ ^ 2 ∂disorder d ≤
      (1 + ‖z₀ - z‖ / z₀.im) ^ 4 *
        ∫ ω, ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z) (delta 0)‖ ^ 2 ∂disorder d := by
  simp_rw [resolvent_shift_proof g _ _ z₀ z hz₀ hz]
  have hW := Fields.phase k
  have hG := Fields.resolvent d g hz.ne'
  have hwg := hW.mul hG
  have hgw := hG.mul hW
  rw [mul_one] at hwg
  rw [one_mul] at hgw
  have hB := Fields.Covariant.one.add ((Fields.resolvent d g hz₀.ne').smul (z₀ - z))
  refine Fields.two_sided (hwg.sub hgw) (Fields.character_norm k) hB
    (M := ‖phaseOp k‖ * |z.im|⁻¹ + |z.im|⁻¹ * ‖phaseOp k‖) (fun ω => ?_) (fun ω => ?_)
  · have h1 : ‖(1 : Op d)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    rw [div_eq_mul_inv]
    refine (norm_smul_le (z₀ - z) (resolventOp (hamiltonian g ω) z₀)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg (z₀ - z)))
    simpa only [abs_of_pos hz₀] using norm_resolventOp_le (hamiltonian_isSelfAdjoint g ω) hz₀.ne'
  · have h := norm_resolventOp_le (hamiltonian_isSelfAdjoint g ω) hz.ne'
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))))

end AndersonDiffusion
