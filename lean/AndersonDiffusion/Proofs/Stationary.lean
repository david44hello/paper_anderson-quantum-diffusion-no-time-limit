-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum

/-!
# Covariant random operators on a countable group

The structure `Covariant` describes random operators that are translated, up to a phase, when the
disorder is translated. Sums, products, limits and continuous functions of such operators are of the
same kind, and `𝔼‖A e₀‖² = 𝔼‖A* e₀‖²`. The last identity is the shift in the proof of Lemma 4.4(1).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ComplexConjugate Topology ENNReal
noncomputable section
namespace AndersonDiffusion

namespace Fields

variable {G Ω : Type*} [AddCommGroup G] [MeasurableSpace Ω]

abbrev Space (G : Type*) := lp (fun _ : G => ℂ) 2
abbrev Operator (G : Type*) := Space G →L[ℂ] Space G

/-- The law of the i.i.d. environment is invariant under every translation. -/
theorem shift_invariant {V : Type*} [MeasurableSpace V] (ν : Measure V)
    [IsProbabilityMeasure ν] (a : G) :
    MeasurePreserving (fun (ω : G → V) y => ω (a + y))
      (Measure.infinitePi (fun _ : G => ν)) (Measure.infinitePi (fun _ : G => ν)) := by
  refine ⟨Measurable.of_eval (fun y => measurable_pi_apply (a + y)), ?_⟩
  let e := (Equiv.addLeft a).symm
  have he : (fun (ω : G → V) y => ω (a + y)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : G => V) e) := by
    funext ω y
    rw [MeasurableEquiv.coe_piCongrLeft]
    have hy := Equiv.piCongrLeft_apply_apply (fun _ : G => V) e ω (e.symm y)
    rw [e.apply_symm_apply] at hy
    exact hy.symm
  rw [he]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : G => ν) e

/-- The random operator `A` maps measurable random vectors to measurable random vectors, and it is
covariant under the action `τ` up to the factor `χ`. With `χ = 1` this is the covariance of
Section 1.1, and the commutator with a spatial phase has a character as its factor. -/
structure Covariant (τ : G → Ω → Ω) (χ : G → ℂ) (A : Ω → Operator G) : Prop where
  act : ∀ (u : Ω → Space G), (∀ i, Measurable fun ω => u ω i) →
    ∀ i, Measurable fun ω => (A ω (u ω)) i
  shift : ∀ a ω (v w : Space G), (∀ y, v (a + y) = w y) →
    ∀ y, (A ω v) (a + y) = χ a * (A (τ a ω) w) y

namespace Covariant
variable {τ : G → Ω → Ω} {χ ξ : G → ℂ} {A B : Ω → Operator G}

theorem one : Covariant τ 1 (fun _ => (1 : Operator G)) where
  act _ h := h
  shift a ω v w h y := by simpa using h y

theorem add (ha : Covariant τ χ A) (hb : Covariant τ χ B) :
    Covariant τ χ (fun ω => A ω + B ω) where
  act u hu i := (ha.act u hu i).add (hb.act u hu i)
  shift a ω v w h y := by
    simp only [add_apply, lp.coeFn_add, Pi.add_apply, mul_add,
      ha.shift a ω v w h, hb.shift a ω v w h]

theorem smul (ha : Covariant τ χ A) (c : ℂ) :
    Covariant τ χ (fun ω => c • A ω) where
  act u hu i := measurable_const.mul (ha.act u hu i)
  shift a ω v w h y := by
    simp only [smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      ha.shift a ω v w h, mul_left_comm c]

theorem mul (ha : Covariant τ χ A) (hb : Covariant τ ξ B) :
    Covariant τ (χ * ξ) (fun ω => A ω * B ω) where
  act u hu := ha.act _ (hb.act u hu)
  shift a ω v w h y := by
    have rel : ∀ i, (B ω v) (a + i) = (ξ a • B (τ a ω) w) i := by
      intro i
      exact hb.shift a ω v w h i
    simpa only [mul_apply_eq_comp, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, Pi.mul_apply, mul_assoc] using ha.shift a ω _ _ rel y

theorem neg (ha : Covariant τ χ A) :
    Covariant τ χ (fun ω => -A ω) where
  act u hu i := (ha.act u hu i).neg
  shift a ω v w h y := by
    change -(A ω v) (a + y) = χ a * -(A (τ a ω) w) y
    rw [ha.shift a ω v w h, mul_neg]

theorem sub (ha : Covariant τ χ A) (hb : Covariant τ χ B) :
    Covariant τ χ (fun ω => A ω - B ω) := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Ω → Operator G)
    (hf : ∀ i, Covariant τ χ (f i)) : Covariant τ χ (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ _ _ => measurable_const, fun _ _ _ _ _ _ => by simp⟩
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem pow (ha : Covariant τ 1 A) (n : ℕ) :
    Covariant τ 1 (fun ω => (A ω) ^ n) := by
  induction n with
  | zero => simpa using (one (τ := τ))
  | succ n ih => simpa only [pow_succ, one_mul] using ih.mul ha

theorem of_limit {F : ℕ → Ω → Operator G} (hF : ∀ n, Covariant τ χ (F n))
    (hlim : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (A ω))) :
    Covariant τ χ A := by
  have hcoord (ω : Ω) (v : Space G) (i : G) :
      Tendsto (fun n => (F n ω v) i) atTop (𝓝 ((A ω v) i)) := by
    exact ((lp.lipschitzWith_one_eval (E := fun _ : G => ℂ) 2 i).continuous.tendsto _).comp
      (((continuous_id (X := Operator G)).clm_apply (continuous_const (y := v))).tendsto _ |>.comp (hlim ω))
  constructor
  · intro u hu i
    exact measurable_of_tendsto_metrizable (fun n => (hF n).act u hu i)
      (tendsto_pi_nhds.mpr fun ω => hcoord ω (u ω) i)
  · intro a ω v w hw y
    exact tendsto_nhds_unique (hcoord ω v (a + y))
      (((hcoord (τ a ω) w y).const_mul (χ a)).congr'
        (Eventually.of_forall fun n => ((hF n).shift a ω v w hw y).symm))

theorem exp (ha : Covariant τ 1 A) :
    Covariant τ 1 (fun ω => NormedSpace.exp (A ω)) := by
  let F := fun n (ω : Ω) => ∑ k ∈ Finset.range n, (k.factorial : ℂ)⁻¹ • A ω ^ k
  apply of_limit (F := F)
  · intro n
    induction n with
    | zero => simp only [F, Finset.range_zero, Finset.sum_empty]
              exact ⟨fun _ _ _ => measurable_const, fun _ _ _ _ _ _ => by simp⟩
    | succ n ih =>
      simpa only [F, Finset.sum_range_succ] using ih.add ((ha.pow n).smul (n.factorial : ℂ)⁻¹)
  · intro ω
    simpa only [F, NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (A ω)).tendsto_sum_nat

theorem aeval (ha : Covariant τ 1 A) (p : Polynomial ℂ) :
    Covariant τ 1 (fun ω => Polynomial.aeval (A ω) p) := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact (one (τ := τ)).smul c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial n c _ =>
    simp only [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (ha.pow (n + 1)).smul c


/-- A continuous real function of a covariant self-adjoint random operator is covariant. -/
theorem continuous_filter (ha : Covariant τ 1 A) (hself : ∀ ω, IsSelfAdjoint (A ω))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Covariant τ 1 (fun ω => cfc (fun z : ℂ => (f z.re : ℂ)) (A ω)) := by
  choose p hp using fun n : ℕ => exists_polynomial_near_of_continuousOn (-(n:ℝ)) n
    f hf.continuousOn (1 / ((n:ℝ) + 1)) (by positivity)
  let q := fun n => (p n).map Complex.ofRealHom
  refine of_limit (F := fun n ω => Polynomial.aeval (A ω) (q n))
    (fun n => ha.aeval _) (fun ω => ?_)
  simp_rw [← cfc_polynomial _ (A ω) (hself ω).isStarNormal]
  refine tendsto_cfc_fun ?_ (.of_forall fun n => (q n).continuous.continuousOn)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (‖A ω‖ * ‖(1 : Operator G)‖)),
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))] with n hn hne
  intro x hx
  have hle := (Complex.abs_re_le_norm x).trans ((spectrum.norm_le_norm_mul_of_mem hx).trans hn)
  have hr : Complex.ofRealHom x.re = x :=
    (SpectrumRestricts.real_iff.mp (hself ω).spectrumRestricts x hx).symm
  have he : (q n).eval x = ↑((p n).eval x.re) := by
    simpa only [hr] using! Polynomial.eval_map_apply (p := p n) Complex.ofRealHom x.re
  rw [he, dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (hp n x.re (abs_le.mp hle)).trans hne

variable [DecidableEq G]

abbrev point (i : G) : Space G := lp.single 2 i (1 : ℂ)

theorem meas_entry (ha : Covariant τ χ A) (i j : G) :
    Measurable fun ω => (A ω (point j)) i :=
  ha.act (fun _ => point j) (fun _ => measurable_const) i

omit [AddCommGroup G] in
theorem adjoint_entry (T : Operator G) (i j : G) :
    (ContinuousLinearMap.adjoint T (point j)) i = conj ((T (point i)) j) := by
  have h := ContinuousLinearMap.adjoint_inner_right T (point i) (point j)
  simpa only [point, lp.inner_single_left, lp.inner_single_right, RCLike.inner_apply,
    map_one, mul_one, one_mul] using h

theorem shift_entry (ha : Covariant τ χ A) (a : G) (ω : Ω) :
    (A ω (point 0)) a = χ a * (A (τ a ω) (point (-a))) 0 := by
  have hv (y : G) : (point 0 : Space G) (a + y) = point (-a) y := by
    simp [point, lp.single_apply, Pi.single_apply, add_eq_zero_iff_neg_eq, eq_comm]
  simpa only [add_zero] using ha.shift a ω _ _ hv 0

omit [AddCommGroup G] [DecidableEq G] in
theorem norm_mass (v : Space G) : HasSum (fun i => ‖v i‖ ^ 2) (‖v‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) v

variable [Countable G]

omit [AddCommGroup G] [DecidableEq G] in
theorem expected_mass {μ : Measure Ω} {v : Ω → Space G}
    (hv : ∀ i, Measurable fun ω => v ω i) :
    (∫ ω, ‖v ω‖ ^ 2 ∂μ) =
    (∑' i, ∫⁻ ω, ENNReal.ofReal (‖v ω i‖ ^ 2) ∂μ).toReal := by
  have hm : Measurable (fun ω => ‖v ω‖ ^ 2) := by
    simp_rw [← (norm_mass _).tsum_eq]
    exact Measurable.tsum fun i => (hv i).norm.pow_const 2
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω => sq_nonneg _) hm.aestronglyMeasurable]
  have hsum (ω : Ω) : ENNReal.ofReal (‖v ω‖ ^ 2) =
      ∑' i, ENNReal.ofReal (‖v ω i‖ ^ 2) := by
    rw [← (norm_mass (v ω)).tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (norm_mass _).summable
  simp_rw [hsum]
  rw [lintegral_tsum (fun i => ((hv i).norm.pow_const 2).ennreal_ofReal.aemeasurable)]

/-- `𝔼‖A e₀‖² = 𝔼‖A* e₀‖²` for a random operator that is covariant up to a factor of absolute value one, under
a measure that the translations `τ` preserve. -/
theorem trace_swap (ha : Covariant τ χ A) (μ : Measure Ω)
    (hτ : ∀ a, MeasurePreserving (τ a) μ μ) (hχ : ∀ a, ‖χ a‖ = 1) :
    (∫ ω, ‖A ω (point 0)‖ ^ 2 ∂μ) =
    ∫ ω, ‖ContinuousLinearMap.adjoint (A ω) (point 0)‖ ^ 2 ∂μ := by
  have hadj (i : G) :
      Measurable fun ω => (ContinuousLinearMap.adjoint (A ω) (point 0)) i := by
    simp_rw [adjoint_entry]
    exact Complex.continuous_conj.measurable.comp (ha.meas_entry 0 i)
  rw [expected_mass (v := fun ω => A ω (point 0)) (fun i => ha.meas_entry i 0),
    expected_mass (v := fun ω => ContinuousLinearMap.adjoint (A ω) (point 0)) hadj,
    ← (Equiv.neg G).tsum_eq (fun i =>
      ∫⁻ ω, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint (A ω) (point 0)) i‖ ^ 2) ∂μ)]
  congr 1
  refine tsum_congr fun a => ?_
  simp only [Equiv.neg_apply, adjoint_entry, RCLike.norm_conj, ha.shift_entry, norm_mul,
    hχ, one_mul]
  exact (hτ a).lintegral_comp ((ha.meas_entry 0 (-a)).norm.pow_const 2).ennreal_ofReal


omit [DecidableEq G] [Countable G] in
theorem complex_filter (ha : Covariant τ 1 A) (hself : ∀ ω, IsSelfAdjoint (A ω))
    {f : ℝ → ℂ} (hf : Continuous f) :
    Covariant τ 1 (fun ω => cfc (fun z : ℂ => f z.re) (A ω)) := by
  let fr : ℂ → ℂ := fun z => ((f z.re).re : ℂ)
  let fi : ℂ → ℂ := fun z => ((f z.re).im : ℂ)
  have hfr : Continuous fr := by unfold fr; fun_prop
  have hfi : Continuous fi := by unfold fi; fun_prop
  have he : (fun z : ℂ => f z.re) = fun z => fr z + Complex.I * fi z := by
    funext z
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  rw [he]
  simp_rw [cfc_add _ fr (fun z => Complex.I * fi z) hfr.continuousOn
    (continuous_const.mul hfi).continuousOn, cfc_const_mul _ fi _ hfi.continuousOn]
  exact (ha.continuous_filter hself (Complex.continuous_re.comp hf)).add ((ha.continuous_filter hself (Complex.continuous_im.comp hf)).smul _)

end Covariant
end Fields
end AndersonDiffusion
