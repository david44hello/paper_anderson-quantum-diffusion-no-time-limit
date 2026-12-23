-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Translation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith

/-!
# The trace per unit volume is cyclic

`𝒯(AB) = 𝒯(BA)` for bounded covariant random operators `A` and `B`. Section 7 uses this under the
name of tracial cyclicity. The proof writes both sides as sums of matrix entries and shifts the
disorder.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace Fields
open AndersonDiffusion.Fields.Covariant

theorem delta_norm (i : Site d) : ‖delta i‖ = 1 := by
  simp only [delta, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

theorem sq_integrable {v : Disorder d → State d}
    (hm : ∀ i, Measurable fun ω => v ω i) {C : ℝ} (hC : ∀ ω, ‖v ω‖ ≤ C) :
    Integrable (fun ω => ‖v ω‖ ^ 2) (disorder d) := by
  have hmeas : Measurable (fun ω => ‖v ω‖ ^ 2) := by
    simp_rw [norm_sq_eq_tsum]
    exact Measurable.tsum fun i => (hm i).norm.pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C ^ 2) (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2

theorem trace_series (A B : Disorder d → Op d) (hA : IsBoundedRandom A) (hB : IsBoundedRandom B) :
    HasSum (fun i => ∫ ω, (B ω (delta 0)) i * (A ω (delta i)) 0 ∂disorder d)
      (traceVol (fun ω => A ω * B ω)) := by
  let v := fun ω => ContinuousLinearMap.adjoint (A ω) (delta 0)
  let w := fun ω => B ω (delta 0)
  have e (ω : Disorder d) (i : Site d) : v ω i = conj ((A ω (delta i)) 0) :=
    adjoint_entry _ _ _
  obtain ⟨C, hC⟩ := hA.2
  obtain ⟨D, hD⟩ := hB.2
  have iv : Integrable (fun ω => ‖v ω‖ ^ 2) (disorder d) := by
    refine sq_integrable ?_ (C := C) (fun ω => ?_)
    · intro i
      simp_rw [e]
      exact Complex.continuous_conj.measurable.comp (hA.1 0 i)
    · exact ((ContinuousLinearMap.adjoint (A ω)).le_opNorm _).trans
        (by simpa only [delta_norm, mul_one, ContinuousLinearMap.adjoint.norm_map] using hC ω)
  have iw : Integrable (fun ω => ‖w ω‖ ^ 2) (disorder d) := by
    refine sq_integrable (fun i => hB.1 i 0) (C := D) (fun ω => ?_)
    exact ((B ω).le_opNorm _).trans (by simpa only [delta_norm, mul_one] using hD ω)
  apply hasSum_integral_of_dominated_convergence (μ := disorder d)
    (F := fun i ω => (B ω (delta 0)) i * (A ω (delta i)) 0)
    (f := fun ω => ⟪delta 0, (A ω * B ω) (delta 0)⟫_ℂ)
    (fun i ω => ‖v ω i‖ ^ 2 + ‖w ω i‖ ^ 2)
  · exact fun i => ((hB.1 i 0).mul (hA.1 0 i)).aestronglyMeasurable
  · intro i
    refine .of_forall fun ω => ?_
    rw [norm_mul, e, RCLike.norm_conj]
    change ‖w ω i‖ * _ ≤ _
    nlinarith [sq_nonneg (‖w ω i‖ - ‖(A ω (delta i)) 0‖)]
  · exact .of_forall fun ω => (summable_sq _).add (summable_sq _)
  · simp_rw [Summable.tsum_add (summable_sq _) (summable_sq _), ← norm_sq_eq_tsum]
    exact iv.add iw
  · refine .of_forall fun ω => ?_
    have hsum := lp.hasSum_inner (𝕜 := ℂ) (v ω) (w ω)
    have he : ⟪v ω, w ω⟫_ℂ = ⟪delta 0, (A ω * B ω) (delta 0)⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    simp_rw [he, RCLike.inner_apply, e, starRingEnd_self_apply] at hsum
    exact hsum

end Fields

theorem trace_cyclic_proof (A B : Disorder d → Op d) (hA : IsBoundedRandom A)
    (hB : IsBoundedRandom B) (hAc : IsCovariant A) (hBc : IsCovariant B) :
    traceVol (fun ω => A ω * B ω) = traceVol fun ω => B ω * A ω := by
  have hA' := Fields.of_entries hA.1 hAc
  have hB' := Fields.of_entries hB.1 hBc
  rw [← (Fields.trace_series A B hA hB).tsum_eq, ← (Fields.trace_series B A hB hA).tsum_eq,
    ← (Equiv.neg (Site d)).tsum_eq (fun i =>
      ∫ ω, (A ω (delta 0)) i * (B ω (delta i)) 0 ∂disorder d)]
  refine tsum_congr fun i => ?_
  let T := Fields.transport i
  let f := fun ω => (A ω (delta 0)) (-i) * (B ω (delta (-i))) 0
  have hpres := Fields.transport_measure i
  have hf : Measurable f := (hA.1 (-i) 0).mul (hB.1 0 (-i))
  have ht : (∫ ω, f (T ω) ∂disorder d) = ∫ ω, f ω ∂disorder d := by
    have hh := (integral_map (φ := T) (f := f) (μ := disorder d)
      hpres.measurable.aemeasurable hf.aestronglyMeasurable).symm
    rw [show Measure.map T (disorder d) = disorder d from hpres.map_eq] at hh
    exact hh
  refine Eq.trans ?_ ht
  congr 1
  funext ω
  have ha := hA'.shift_entry (-i) (T ω)
  have hb := hB'.shift_entry i ω
  have hτ : Fields.transport (-i) (T ω) = ω := by
    funext x
    simp [Fields.transport, T, shiftDisorder]
  simp only [hτ, neg_neg, Pi.one_apply, one_mul] at ha hb
  change (A (T ω) (delta 0)) (-i) = (A ω (delta i)) 0 at ha
  change (B ω (delta 0)) i = (B (T ω) (delta (-i))) 0 at hb
  change _ = (A (T ω) (delta 0)) (-i) * (B (T ω) (delta (-i))) 0
  rw [ha, hb, mul_comm]
end AndersonDiffusion
