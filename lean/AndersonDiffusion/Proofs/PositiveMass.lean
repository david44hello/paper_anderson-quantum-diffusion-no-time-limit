-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.FilterBounds
public import AndersonDiffusion.Proofs.Convergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The averaged mass is positive

`m = 𝔼‖F(H)e₀‖² > 0` for every nonzero filter in the band and every disorder strength. This is the
last remark in the proof of Proposition 5.4. If the potential is zero, the mass is positive, since
the band lies inside the free spectrum. By continuity it is positive for all potentials that are
small on a finite box, and these have positive probability.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace PositiveMass
open Set

def origin : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩

theorem positive_site {s : Set (Icc (-1:ℝ) 1)} (ho : IsOpen s) (hz : origin ∈ s) :
    0 < uniformSite s := by
  rw [uniformSite, Measure.smul_apply, smul_eq_mul, comap_subtype_coe_apply measurableSet_Icc]
  apply pos_of_ne_zero
  apply mul_ne_zero (by norm_num)
  apply ne_of_gt
  apply Measure.measure_pos_of_mem_nhds volume (x := (0:ℝ))
  obtain ⟨u,hu,hus⟩ := (mem_nhds_subtype _ _ _).mp (ho.mem_nhds hz)
  refine mem_of_superset (inter_mem (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0)
    zero_lt_one) (show u ∈ 𝓝 (0:ℝ) from hu)) ?_
  exact fun x hx => ⟨⟨x,hx.1⟩,hus hx.2,rfl⟩

theorem positive_disorder {s : Set (Disorder d)} (ho : IsOpen s)
    (hz : (fun _ => origin) ∈ s) : 0 < disorder d s := by
  obtain ⟨I,u,hu,hs⟩ := isOpen_pi_iff.mp ho _ hz
  apply lt_of_lt_of_le _ (measure_mono hs)
  unfold disorder
  rw [Measure.infinitePi_pi _ (fun i hi => (hu i hi).1.measurableSet)]
  exact pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i hi =>
    (positive_site (hu i hi).1 (hu i hi).2).ne'))

theorem positive_momentum {s : Set (Fin d → ℝ)} (ho : IsOpen s)
    {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi)
    (hq : (fun _ => θ) ∈ s) : 0 < momentum d s := by
  obtain ⟨u,hu,hs⟩ := isOpen_pi_iff'.mp ho _ hq
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [filterbounds_momentum_eq, Measure.pi_pi]
  apply pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [filterboundsCell, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (hu i).1.measurableSet]
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (Measure.measure_pos_of_mem_nhds volume (inter_mem ((hu i).1.mem_nhds (hu i).2)
      (Ico_mem_nhds hθ.1 hθ.2))).ne'

theorem energy_point (hd : 3 ≤ d) {e₂ E : ℝ} (he : e₂ ∈ Ioo (0:ℝ) (1/100))
    (hE : E ∈ band d e₂) :
    ∃ θ ∈ Ioo (-Real.pi) Real.pi, dispersion (d := d) (fun _ => θ) = E := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  have he' : -2 * (d:ℝ) < E ∧ E < 2 * (d:ℝ) := by
    unfold band at hE
    split at hE
    · next hd3 => rw [hd3]; norm_num; constructor <;> linarith [hE.1, hE.2, he.1, he.2]
    · constructor <;> linarith [hE.1, hE.2]
  let t := -E / (2 * (d:ℝ))
  have hl : -1 < t := (lt_div_iff₀ (by positivity)).mpr (by linarith [he'.2])
  have hr : t < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith [he'.1])
  refine ⟨Real.arccos t, ⟨(neg_lt_zero.mpr Real.pi_pos).trans_le (Real.arccos_nonneg _),
    Real.arccos_lt_pi.mpr hl⟩, ?_⟩
  simp only [dispersion, Real.cos_arccos hl.le hr.le, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold t
  field_simp

theorem free_pos (hd : 3 ≤ d) {e₂ : ℝ} (he : e₂ ∈ Ioo (0:ℝ) (1/100))
    {F : ℝ → ℂ} (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) :
    0 < ‖filterOp F (freeH d) (delta 0)‖ ^ 2 := by
  obtain ⟨E,hE⟩ := Function.ne_iff.mp hF0
  obtain ⟨θ,hθ,hq⟩ := energy_point hd he (hF.support (subset_tsupport F hE))
  rw [filterbounds_free_mass hF.smooth.continuous]
  have hcont : Continuous (fun q : Fin d → ℝ => ‖F (dispersion q)‖ ^ 2) :=
    ((hF.smooth.continuous.comp (show Continuous (@dispersion d) by
      unfold dispersion; fun_prop)).norm).pow 2
  have : IsProbabilityMeasure (momentum d) := filterbounds_isProbabilityMeasure_momentum
  obtain ⟨M,hM⟩ := hF.compact.exists_bound_of_continuous hF.smooth.continuous
  have hi : Integrable (fun q : Fin d → ℝ => ‖F (dispersion q)‖ ^ 2) (momentum d) := by
    apply Integrable.of_bound hcont.aestronglyMeasurable (M^2)
    refine .of_forall fun q => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _) _
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi).2
  apply positive_momentum hcont.isOpen_support hθ
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hq.symm ▸ hE))

end PositiveMass

/-- The averaged mass is positive for every nonzero filter in the band and every disorder
strength. -/
theorem mass_positive_proof (hd : 3 ≤ d) (e₂ : ℝ) (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100))
    (g : ℝ) (F : ℝ → ℂ) (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) :
    0 < avgMass d g F := by
  have hi := convergence_mass_integrable (d := d) g hF.smooth.continuous
  have hc := ((convergence_continuous_filterOp g hF.smooth.continuous
    (delta (0 : Site d))).norm.pow 2)
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hi).2
  apply PositiveMass.positive_disorder hc.isOpen_support
  have hz : potentialOp (fun _ : Site d => PositiveMass.origin) = 0 := by
    ext v x
    simp [potentialOp, PositiveMass.origin]
  change ‖filterOp F (hamiltonian g (fun _ : Site d => PositiveMass.origin)) (delta 0)‖ ^ 2 ≠ 0
  have h0 : (g : ℂ) • (0 : Op d) = 0 := by
    ext v x
    change (g : ℂ) * (0 : ℂ) = 0
    exact mul_zero _
  rw [hamiltonian, hz, h0, add_zero]
  exact (PositiveMass.free_pos hd he hF hF0).ne'

end AndersonDiffusion
