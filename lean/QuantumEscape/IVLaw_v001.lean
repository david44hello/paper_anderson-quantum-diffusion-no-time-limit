-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVInstances_v001
public import QuantumEscape.IVTight_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter OAI.Anderson
open scoped ENNReal Topology Matrix.Norms.L2Operator Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace IV.Time.Limit
open Pairs
variable {d m : ℕ}
theorem packet_read {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    {l : ℝ} (hl : 0 < l) (hs : l ≤ 1) (i : Fin d) (v t : ℝ) :
    D (packet d g) l i v t = ∫ ω, point i v (wavepacket g l t ω) ∂disorderLaw d := by
  let u : Configuration d → StateSpace d := wavepacket g l t
  let μ := disorderLaw d
  have hu (ω) : ‖u ω‖ ≤ 1 := by
    exact ((cfc g (hamiltonian l ω)).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (psi_bound l t ω)).trans (cfc_bound hb _ _))
  have hm (x) : Measurable (fun ω => u ω x) := packet_meas hg hl hs t x
  have hμ : IsFiniteMeasure (cloud u) := by
    letI hh : IsProbabilityMeasure (hold (cloud u)) := packet_probability hg hb (d:=d) hl hs t
    have ht : IsFiniteMeasure (hold (cloud u)) := inferInstance
    exact isFiniteMeasure_of_le (μ:=hold (cloud u)) (Measure.le_add_right le_rfl)
  have hi : Integrable (fun x => loss v (coord i x)) (cloud u) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=2) ?_⟩
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (loss_range _ _).1]
    exact (loss_range _ _).2
  let f := fun (x : Site d) (ω : Configuration d) => loss v (coord i x) * ‖u ω x‖^2
  have hf (x) : Measurable (f x) := measurable_const.mul ((hm x).norm.pow_const 2)
  have hp (x ω) : 0 ≤ f x ω := mul_nonneg (loss_range _ _).1 (sq_nonneg _)
  have hf' : (∑' x, ∫⁻ ω, ‖f x ω‖ₑ ∂μ) ≠ ∞ := by
    rw [← lintegral_tsum (fun x => (hf x).enorm.aemeasurable)]
    have hle : (∫⁻ ω, ∑' x, ‖f x ω‖ₑ ∂μ) ≤ ∫⁻ _ω, ENNReal.ofReal 2 ∂μ := by
      apply lintegral_mono
      intro ω
      simp_rw [Real.enorm_of_nonneg (hp _ _)]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => hp x ω) (point_sum i v (u ω)).summable]
      apply ENNReal.ofReal_le_ofReal
      apply le_trans (hasSum_le (g:=fun x => 2*‖u ω x‖^2)
        (fun x => mul_le_mul_of_nonneg_right (loss_range v (coord i x)).2 (sq_nonneg _))
        (point_sum i v (u ω)) ((mass_sum (u ω)).mul_left 2))
      exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg _) (hu ω))
    exact ne_of_lt (lt_of_le_of_lt hle (by simp [μ]))
  change test (hold (cloud u)) (coord i) v = ∫ ω, ∑' x, f x ω ∂μ
  rw [hold_deficit, test, cloud, integral_tsum (fun x => (hf x).aestronglyMeasurable) hf',
    integral_sum_measure (μ:=fun x => (∫⁻ ω, ENNReal.ofReal (‖u ω x‖^2) ∂disorderLaw d) •
      Measure.dirac x) hi]
  apply tsum_congr
  intro x
  rw [integral_smul_measure,integral_dirac,smul_eq_mul]
  unfold f
  rw [integral_const_mul,integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
    (fun ω => sq_nonneg (‖u ω x‖))) ((hm x).norm.pow_const 2).aestronglyMeasurable,mul_comm]
end IV.Time.Limit
