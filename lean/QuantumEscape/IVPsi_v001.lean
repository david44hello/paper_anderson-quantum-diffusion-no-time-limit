-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVLattice_v001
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

theorem pow_meas (l : ℝ) (f : StateSpace d) (n : ℕ) (x : Site d) :
    Measurable (fun ω : Configuration d => ((hamiltonian l ω)^n) f x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    simp_rw [pow_succ']
    change Measurable (fun ω : Configuration d => hamiltonian l ω (((hamiltonian l ω)^n) f) x)
    simp_rw [hamiltonian_apply]
    apply Measurable.add
    · apply Measurable.neg
      apply Finset.measurable_fun_sum
      intro j _
      exact (ih _).add (ih _)
    · exact (measurable_const.mul ((measurable_subtype_coe.comp
        (measurable_pi_apply x)).complex_ofReal)).mul (ih _)

theorem psi_meas (l t : ℝ) (x : Site d) :
    Measurable (fun ω : Configuration d => psi l t ω x) := by
  let z := ((-t:ℝ):ℂ)*Complex.I
  let f : StateSpace d := lp.single 2 0 (1:ℂ)
  let ev : Op d →L[ℂ] ℂ := (lp.evalCLM ℂ (fun _ : Site d => ℂ) 2 x).comp
    (ContinuousLinearMap.apply ℂ (StateSpace d) f)
  let term := fun (n : ℕ) (ω : Configuration d) =>
    ev ((n.factorial:ℂ)⁻¹ • ((z • hamiltonian l ω)^n))
  have hm (n : ℕ) : Measurable (term n) := by
    unfold term
    simp_rw [smul_pow,map_smul]
    exact ((pow_meas l f n x).const_mul (z^n)).const_mul ((n.factorial:ℂ)⁻¹)
  refine measurable_of_tendsto_metrizable
    (f:=fun n ω => ∑ k ∈ Finset.range n, term k ω)
    (fun n => Finset.measurable_fun_sum _ (fun k _ => hm k)) (tendsto_pi_nhds.mpr ?_)
  intro ω
  exact ((NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (z • hamiltonian l ω)).map
    ev.toLinearMap.toAddMonoidHom ev.continuous).tendsto_sum_nat

theorem physical_int (l t : ℝ) (S : Set (Site d)) :
    Integrable (fun ω => ‖cut S (psi l t ω)‖^2) (disorderLaw d) := by
  refine ⟨Measurable.aestronglyMeasurable ?_,HasFiniteIntegral.of_bounded (C:=1) ?_⟩
  · simp_rw [cut_sq]
    apply Measurable.tsum
    intro x
    by_cases hx : x ∈ S
    · simp_rw [Set.indicator_of_mem hx]
      exact (psi_meas l t x).norm.pow_const _
    · simp_rw [Set.indicator_of_notMem hx]
      exact measurable_const
  · filter_upwards [] with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) ((cut_bound _ _).trans (psi_bound _ _ _))

end IV.Time


