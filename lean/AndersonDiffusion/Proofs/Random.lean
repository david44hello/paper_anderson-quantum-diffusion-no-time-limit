-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Trace
public import AndersonDiffusion.Proofs.Basic

/-!
# The operators of the model are bounded covariant random operators

The evolution, `F(H)`, the resolvent, its imaginary part and the velocity have measurable entries
and a deterministic norm bound, and they are covariant. So the trace per unit volume of Section 1.1
is defined and cyclic on their products.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace Fields

theorem random_of_covariant {A : Disorder d → Op d} (ha : Covariant transport 1 A)
    (hb : ∃ C : ℝ, ∀ ω, ‖A ω‖ ≤ C) : IsBoundedRandom A ∧ IsCovariant A :=
  ⟨⟨ha.meas_entry, hb⟩, as_covariant ha⟩

theorem filtered (d : ℕ) (g : ℝ) {F : ℝ → ℂ} (hF : Continuous F) :
    Covariant transport 1 (fun ω : Disorder d => filterOp F (hamiltonian g ω)) :=
  (hamiltonian_field d g).complex_filter (hamiltonian_isSelfAdjoint g) hF

theorem resolvent (d : ℕ) (g : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Covariant transport 1 (fun ω : Disorder d => resolventOp (hamiltonian g ω) z) := by
  have hc : Continuous (fun u : ℝ => ((u : ℂ) - z)⁻¹) := by
    apply (Complex.continuous_ofReal.sub continuous_const).inv₀
    intro x hx
    have he := congrArg Complex.im (sub_eq_zero.mp hx)
    exact hz he.symm
  simp_rw [resolventOp_eq_filterOp (hamiltonian_isSelfAdjoint g _) hz]
  exact filtered d g hc

end Fields

theorem random_evol (d : ℕ) (g t : ℝ) :
    IsBoundedRandom (fun ω : Disorder d => evol (hamiltonian g ω) t) ∧
    IsCovariant (fun ω : Disorder d => evol (hamiltonian g ω) t) := by
  refine Fields.random_of_covariant (Fields.evolution d g t) ⟨1, fun ω => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro ψ
  rw [norm_evol_apply (hamiltonian_isSelfAdjoint g ω), one_mul]

theorem random_filterOp (d : ℕ) (g : ℝ) {F : ℝ → ℂ} (hF : Continuous F) :
    IsBoundedRandom (fun ω : Disorder d => filterOp F (hamiltonian g ω)) ∧
    IsCovariant (fun ω : Disorder d => filterOp F (hamiltonian g ω)) := by
  let M := 2 * (d : ℝ) + |g|
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn hF.continuousOn
  refine Fields.random_of_covariant (Fields.filtered d g hF) ⟨max C 0, fun ω => ?_⟩
  exact norm_filterOp_le (hamiltonian_isSelfAdjoint g ω) F (norm_hamiltonian_le g ω)
    (le_max_right _ _) (fun u hu => (hC u hu).trans (le_max_left _ _))

theorem random_resolventOp (d : ℕ) (g : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    IsBoundedRandom (fun ω : Disorder d => resolventOp (hamiltonian g ω) z) ∧
    IsCovariant (fun ω : Disorder d => resolventOp (hamiltonian g ω) z) :=
  Fields.random_of_covariant (Fields.resolvent d g hz)
    ⟨_, fun ω => norm_resolventOp_le (hamiltonian_isSelfAdjoint g ω) hz⟩

theorem Fields.im_norm (B : Op d) {C : ℝ} (hb : ‖B‖ ≤ C) :
    ‖imOp B‖ ≤ ‖(2 * Complex.I)⁻¹‖ * (C + C) := by
  have hs : ‖star B‖ ≤ C := (norm_star B).le.trans hb
  have hd := (norm_sub_le B (star B)).trans (add_le_add hb hs)
  exact (norm_smul_le (2 * Complex.I)⁻¹ (B - star B)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _))

theorem random_im_resolventOp (d : ℕ) (g : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    IsBoundedRandom (fun ω : Disorder d => imOp (resolventOp (hamiltonian g ω) z)) ∧
    IsCovariant (fun ω : Disorder d => imOp (resolventOp (hamiltonian g ω) z)) := by
  apply Fields.random_of_covariant
  · simp_rw [imOp, star_resolventOp (hamiltonian_isSelfAdjoint g _) hz]
    exact ((Fields.resolvent d g hz).sub
      (Fields.resolvent d g (z := conj z) (by simpa using hz))).smul _
  · refine ⟨‖(2 * Complex.I)⁻¹‖ * (|z.im|⁻¹ + |z.im|⁻¹), fun ω => ?_⟩
    have hb := norm_resolventOp_le (hamiltonian_isSelfAdjoint g ω) hz
    exact Fields.im_norm _ hb

theorem random_velocityOp (l : Fin d) :
    IsBoundedRandom (fun _ : Disorder d => velocityOp l) ∧
    IsCovariant (fun _ : Disorder d => velocityOp l) :=
  Fields.random_of_covariant
    (((Fields.translation (-unitSite l)).sub (Fields.translation (unitSite l))).smul (-Complex.I))
    ⟨‖velocityOp l‖, fun _ => le_rfl⟩

theorem random_mul {A B : Disorder d → Op d}
    (ha : IsBoundedRandom A ∧ IsCovariant A) (hb : IsBoundedRandom B ∧ IsCovariant B) :
    IsBoundedRandom (fun ω => A ω * B ω) ∧ IsCovariant (fun ω => A ω * B ω) := by
  have hc := (Fields.of_entries ha.1.1 ha.2).mul (Fields.of_entries hb.1.1 hb.2)
  rw [one_mul] at hc
  obtain ⟨C, hC⟩ := ha.1.2
  obtain ⟨D, hD⟩ := hb.1.2
  exact Fields.random_of_covariant hc ⟨C * D, fun ω => (norm_mul_le _ _).trans
    (mul_le_mul (hC ω) (hD ω) (norm_nonneg _) ((norm_nonneg _).trans (hC ω)))⟩

end AndersonDiffusion
