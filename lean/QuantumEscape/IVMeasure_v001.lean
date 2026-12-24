-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVApprox_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time
open OAI.Anderson
variable {d : ℕ}

def cloud (f : Configuration d → StateSpace d) : Measure (Site d) :=
  Measure.sum fun x => (∫⁻ ω, ENNReal.ofReal (‖f ω x‖^2) ∂disorderLaw d) • Measure.dirac x

theorem cloud_mass (f : Configuration d → StateSpace d)
    (hf : ∀ x, Measurable (fun ω => f ω x)) (S : Set (Site d)) :
    cloud f S = ∫⁻ ω, ENNReal.ofReal (‖cut S (f ω)‖^2) ∂disorderLaw d := by
  let F := fun (x : Site d) (ω : Configuration d) => ENNReal.ofReal (‖cut S (f ω) x‖^2)
  have hm (x) : Measurable (F x) := by
    by_cases hx : x ∈ S
    · simp only [F,cut_in _ _ _ hx]
      fun_prop
    · simp only [F,cut_out _ _ _ hx]
      exact measurable_const
  have he (ω) : ENNReal.ofReal (‖cut S (f ω)‖^2) = ∑' x, F x ω := by
    have h := lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) (cut S (f ω))
    norm_num at h
    rw [← h.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable]
  simp_rw [he]
  rw [cloud,Measure.sum_apply_of_countable,lintegral_tsum (fun i => (hm i).aemeasurable)]
  apply tsum_congr
  intro x
  rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply]
  by_cases hx : x ∈ S
  · simp [hx,F,cut_in S _ x hx]
  · simp [hx,F,cut_out S _ x hx]

def hold (μ : Measure (Site d)) := μ + (1-μ Set.univ) • Measure.dirac (0 : Site d)

theorem hold_prob {μ : Measure (Site d)} (h : μ Set.univ ≤ 1) : IsProbabilityMeasure (hold μ) := by
  constructor
  simp [hold,add_tsub_cancel_of_le h]

theorem hold_same (μ : Measure (Site d)) {S : Set (Site d)} (h : 0 ∉ S) :
    hold μ S = μ S := by simp [hold,Measure.dirac_apply,h]

theorem hold_deficit {μ : Measure (Site d)} [IsFiniteMeasure μ] (i : Fin d) (v : ℝ) :
    test (hold μ) (coord i) v = test μ (coord i) v := by
  have hi (ν : Measure (Site d)) [IsFiniteMeasure ν] :
      Integrable (fun x => loss v (coord i x)) ν := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=2) ?_⟩
    filter_upwards [] with x
    rw [Real.norm_eq_abs,abs_of_nonneg (loss_range _ _).1]
    exact (loss_range _ _).2
  have : IsFiniteMeasure ((1-μ Set.univ) • Measure.dirac (0:Site d)) := by
    constructor
    simp
    exact lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top
  unfold test hold
  rw [integral_add_measure (hi _) (hi _),integral_smul_measure,integral_dirac]
  simp [coord,loss]

end IV.Time


