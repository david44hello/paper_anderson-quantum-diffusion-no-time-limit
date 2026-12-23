-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVTriple_v001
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
section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {F : ℝ → X → ℝ}

theorem av_swap (hm : StronglyMeasurable (Function.uncurry F))
    (hb : ∀ s x, ‖F s x‖ ≤ 2) (T : ℝ) :
    Integrable (fun x => average (fun s => F s x) T) μ ∧
      (∫ x, average (fun s => F s x) T ∂μ) = average (fun s => ∫ x, F s x ∂μ) T := by
  let ν := volume.restrict (Set.Ioi (0:ℝ))
  let f (s : ℝ) (x : X) := Real.exp (-s)*F (T*s) x
  have hi : Integrable (fun s : ℝ => Real.exp (-s)) ν := integrableOn_exp_neg_Ioi _
  have hp : Integrable (Function.uncurry f) (ν.prod μ) := by
    refine ((hi.comp_fst (ν:=μ)).mul_const 2).mono' ?_ ?_
    · have h : Measurable (fun p : ℝ × X => F (T*p.1) p.2) :=
        hm.measurable.comp ((measurable_const.mul measurable_fst).prodMk measurable_snd)
      exact (Measurable.mul (by fun_prop : Measurable (fun p : ℝ × X => Real.exp (-p.1))) h).aestronglyMeasurable
    · filter_upwards with p
      simp only [Function.uncurry,f,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (by rw [← Real.norm_eq_abs]; exact hb _ _) (Real.exp_pos _).le
  refine ⟨hp.integral_prod_right,?_⟩
  change (∫ x, ∫ s, f s x ∂ν ∂μ) = _
  rw [← integral_integral_swap hp]
  simp only [average,f,ν,integral_const_mul]

theorem triple_integral (hm : StronglyMeasurable (Function.uncurry F))
    (hb : ∀ s x, ‖F s x‖ ≤ 2) (hr : ∀ x, Rep (fun s => F s x)) (t T U : ℝ) :
    read3 t T U (fun s => ∫ x, F s x ∂μ) ∈ closure (attainable t T U) := by
  have ht : Integrable (F t) μ :=
    ⟨hm.comp_measurable (measurable_const.prodMk measurable_id) |>.aestronglyMeasurable,
     HasFiniteIntegral.of_bounded (C:=2) (Eventually.of_forall (hb t))⟩
  obtain ⟨hT,eT⟩ := av_swap (μ:=μ) hm hb T
  obtain ⟨hU,eU⟩ := av_swap (μ:=μ) hm hb U
  have hh := (convex t T U).closure.integral_mem isClosed_closure
    (f:=fun x => read3 t T U (fun s => F s x))
    (Eventually.of_forall fun x => subset_closure (show read3 t T U (fun s => F s x) ∈
      attainable t T U from ⟨_,hr x,rfl⟩)) (ht.prodMk (hT.prodMk hU))
  unfold read3 at *
  rw [integral_pair ht (hT.prodMk hU),integral_pair hT hU,eT,eU] at hh
  exact hh
end
end IV.Time.Limit
