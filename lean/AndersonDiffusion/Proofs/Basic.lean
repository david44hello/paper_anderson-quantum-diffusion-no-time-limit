-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Laws
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Basic facts on the lattice operators, the evolution, the resolvent and the functional calculus

Pointwise formulas, adjoints and norms for the operators of Section 1.1, the rules for `F(A)`,
`exp(-itA)` and `(A - z)⁻¹` for a self-adjoint `A`, the resolvent identity, the Ward identity and
the symmetry of the Green function.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-! ## Pointwise formulas -/

@[simp] theorem mulOp_apply (f : Site d → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (ψ : State d) (x : Site d) :
    (mulOp f hf ψ) x = f x * ψ x := rfl

@[simp] theorem shiftOp_apply (y : Site d) (ψ : State d) (x : Site d) :
    (shiftOp y ψ) x = ψ (x - y) := rfl

@[simp] theorem phaseOp_apply (k : Vec d) (ψ : State d) (x : Site d) :
    (phaseOp k ψ) x = Complex.exp (Complex.I * (dotSite k x : ℂ)) * ψ x := rfl

theorem delta_apply (x y : Site d) : (delta x) y = if y = x then 1 else 0 := by
  rw [delta, lp.single_apply, Pi.single_apply]

theorem norm_delta (x : Site d) : ‖delta x‖ = 1 := by
  rw [delta, lp.norm_single (by norm_num), norm_one]

theorem inner_delta_left (x : Site d) (ψ : State d) : ⟪delta x, ψ⟫_ℂ = ψ x := by
  rw [delta, lp.inner_single_left]
  simp

theorem norm_apply_le (ψ : State d) (x : Site d) : ‖ψ x‖ ≤ ‖ψ‖ := by
  rw [← inner_delta_left]
  simpa [norm_delta] using norm_inner_le_norm (𝕜 := ℂ) (delta x) ψ

/-- Bounded operators that agree on all `e_y` are equal. -/
theorem op_ext {A B : Op d} (h : ∀ x y, (A (delta y)) x = (B (delta y)) x) : A = B := by
  have key : ∀ (C : Op d) (x y : Site d),
      (ContinuousLinearMap.adjoint C (delta x)) y = (starRingEnd ℂ) ((C (delta y)) x) := by
    intro C x y
    rw [← inner_delta_left, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      inner_delta_left]
  ext ψ x
  rw [← inner_delta_left, ← inner_delta_left, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_left]
  congr 1
  refine lp.ext (funext fun y => ?_)
  rw [key, key, h]

theorem freeH_apply (ψ : State d) (x : Site d) :
    (freeH d ψ) x = -∑ j, (ψ (x + unitSite j) + ψ (x - unitSite j)) := by
  have hsum : ∀ s : Finset (Fin d),
      ((∑ j ∈ s, (shiftOp (-unitSite j) + shiftOp (unitSite j)) : Op d) ψ) x =
        ∑ j ∈ s, (ψ (x + unitSite j) + ψ (x - unitSite j)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      simp [sub_neg_eq_add]
  rw [freeH, ← hsum]
  rfl

theorem hamiltonian_apply (g : ℝ) (ω : Disorder d) (ψ : State d) (x : Site d) :
    (hamiltonian g ω ψ) x =
      -∑ j, (ψ (x + unitSite j) + ψ (x - unitSite j)) + (g : ℂ) * (ω x : ℝ) * ψ x := by
  rw [← freeH_apply, mul_assoc]
  rfl

/-! ## Adjoints and norms -/

theorem norm_mulOp_le (f : Site d → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : ‖mulOp f hf‖ ≤ 1 := by
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_shiftOp_le (y : Site d) : ‖(shiftOp y : Op d)‖ ≤ 1 := by
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem star_shiftOp (y : Site d) : star (shiftOp y : Op d) = shiftOp (-y) := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
    ← (Equiv.addRight y).tsum_eq fun x => ⟪u x, (shiftOp y v) x⟫_ℂ]
  refine tsum_congr fun x => ?_
  simp

theorem shiftOp_mul (x y : Site d) : (shiftOp x * shiftOp y : Op d) = shiftOp (x + y) := by
  ext ψ z
  change ψ (z - x - y) = ψ (z - (x + y))
  rw [sub_sub]

theorem shiftOp_zero : (shiftOp 0 : Op d) = 1 := by
  ext ψ z
  change ψ (z - 0) = ψ z
  rw [sub_zero]

theorem shiftOp_delta (x y : Site d) : shiftOp y (delta x) = delta (x + y) := by
  refine lp.ext (funext fun z => ?_)
  rw [shiftOp_apply, delta_apply, delta_apply]
  exact if_congr sub_eq_iff_eq_add rfl rfl

private theorem basic_dotSite_neg (k : Vec d) (x : Site d) : dotSite (-k) x = -dotSite k x := by
  simp [dotSite]

theorem phaseOp_mem_unitary (k : Vec d) : phaseOp k ∈ unitary (Op d) := by
  have hstar : star (phaseOp k) = phaseOp (-k) := by
    symm
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun x => ?_
    simp only [phaseOp_apply, RCLike.inner_apply, map_mul, ← Complex.exp_conj, Complex.conj_I,
      basic_dotSite_neg, Complex.ofReal_neg, map_neg, Complex.conj_ofReal, neg_mul_neg]
    ring
  have hmul : ∀ l : Vec d, phaseOp (-l) * phaseOp l = 1 := by
    intro l
    ext ψ x
    change Complex.exp (Complex.I * (dotSite (-l) x : ℂ)) *
      (Complex.exp (Complex.I * (dotSite l x : ℂ)) * ψ x) = ψ x
    rw [← mul_assoc, ← Complex.exp_add, basic_dotSite_neg]
    simp
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [hstar, hmul]
  · rw [hstar]
    simpa using hmul (-k)

theorem norm_phaseOp_apply (k : Vec d) (ψ : State d) : ‖phaseOp k ψ‖ = ‖ψ‖ := by
  exact ContinuousLinearMap.norm_map_of_mem_unitary (phaseOp_mem_unitary k) ψ

theorem freeH_isSelfAdjoint : IsSelfAdjoint (freeH d) := by
  refine IsSelfAdjoint.neg (R := Op d) (isSelfAdjoint_sum (R := Op d) _ fun j _ => ?_)
  rw [IsSelfAdjoint, star_add, star_shiftOp, star_shiftOp, neg_neg, add_comm]

private theorem basic_potentialOp_isSelfAdjoint (ω : Disorder d) :
    IsSelfAdjoint (potentialOp ω) := by
  refine Eq.symm ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v => ?_)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun x => ?_
  simp only [potentialOp, mulOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem hamiltonian_isSelfAdjoint (g : ℝ) (ω : Disorder d) :
    IsSelfAdjoint (hamiltonian g ω) := by
  have hg : IsSelfAdjoint (g : ℂ) := Complex.conj_ofReal g
  exact IsSelfAdjoint.add (R := Op d) freeH_isSelfAdjoint
    (IsSelfAdjoint.smul (A := Op d) hg (basic_potentialOp_isSelfAdjoint ω))

theorem norm_freeH_le : ‖freeH d‖ ≤ 2 * d := by
  rw [freeH, norm_neg]
  have h : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      ‖(shiftOp (-unitSite j) + shiftOp (unitSite j) : Op d)‖ ≤ 2 := fun j _ =>
    (norm_add_le _ _).trans
      ((add_le_add (norm_shiftOp_le _) (norm_shiftOp_le _)).trans_eq one_add_one_eq_two)
  refine (norm_sum_le_of_le _ h).trans_eq ?_
  simp [mul_comm]

theorem norm_hamiltonian_sub_freeH_le (g : ℝ) (ω : Disorder d) :
    ‖hamiltonian g ω - freeH d‖ ≤ |g| := by
  rw [hamiltonian, add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg g) (norm_mulOp_le _ _)

theorem norm_hamiltonian_le (g : ℝ) (ω : Disorder d) : ‖hamiltonian g ω‖ ≤ 2 * d + |g| := by
  have h : hamiltonian g ω = freeH d + (hamiltonian g ω - freeH d) := by abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add norm_freeH_le (norm_hamiltonian_sub_freeH_le g ω))

/-! ## The functional calculus of a self-adjoint operator -/

section Calculus

set_option linter.unusedSectionVars false

variable {A : Op d} (hA : IsSelfAdjoint A)
include hA

theorem filterOp_mul {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    filterOp (fun u => F u * G u) A = filterOp F A * filterOp G A := by
  have := hA.isStarNormal
  exact cfc_mul (fun z : ℂ => F z.re) (fun z : ℂ => G z.re) A
    (hF.comp Complex.continuous_re).continuousOn (hG.comp Complex.continuous_re).continuousOn

theorem filterOp_add {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    filterOp (fun u => F u + G u) A = filterOp F A + filterOp G A := by
  have := hA.isStarNormal
  exact cfc_add (a := A) (fun z : ℂ => F z.re) (fun z : ℂ => G z.re)
    (hF.comp Complex.continuous_re).continuousOn (hG.comp Complex.continuous_re).continuousOn

theorem filterOp_sub {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    filterOp (fun u => F u - G u) A = filterOp F A - filterOp G A := by
  have := hA.isStarNormal
  exact cfc_sub (a := A) (fun z : ℂ => F z.re) (fun z : ℂ => G z.re)
    (hF.comp Complex.continuous_re).continuousOn (hG.comp Complex.continuous_re).continuousOn

theorem filterOp_const_mul (c : ℂ) {F : ℝ → ℂ} (hF : Continuous F) :
    filterOp (fun u => c * F u) A = c • filterOp F A := by
  have := hA.isStarNormal
  exact cfc_const_mul c (fun z : ℂ => F z.re) A (hF.comp Complex.continuous_re).continuousOn

theorem filterOp_one : filterOp (fun _ => 1) A = 1 := by
  have := hA.isStarNormal
  exact cfc_const_one ℂ A

theorem filterOp_id : filterOp (fun u => (u : ℂ)) A = A := by
  have := hA.isStarNormal
  refine (cfc_congr fun z hz => ?_).trans (cfc_id' ℂ A)
  exact (hA.mem_spectrum_eq_re hz).symm

theorem star_filterOp (F : ℝ → ℂ) :
    star (filterOp F A) = filterOp (fun u => (starRingEnd ℂ) (F u)) A := by
  exact (cfc_star (fun z : ℂ => F z.re) A).symm

theorem filterOp_comm (F G : ℝ → ℂ) : Commute (filterOp F A) (filterOp G A) := by
  exact cfc_commute_cfc _ _ A

omit hA in
private theorem basic_spectrum_re_mem {M : ℝ} (hM : ‖A‖ ≤ M) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    z.re ∈ Set.Icc (-M) M := by
  have h1 : ‖z‖ ≤ ‖A‖ * ‖(1 : Op d)‖ := spectrum.norm_le_norm_mul_of_mem hz
  have h2 : ‖(1 : Op d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact abs_le.1 ((Complex.abs_re_le_norm z).trans
    (h1.trans ((mul_le_of_le_one_right (norm_nonneg A) h2).trans hM)))

/-- Functions that agree on `[-M, M]`, `M ≥ ‖A‖`, give the same operator. -/
theorem filterOp_congr {F G : ℝ → ℂ} {M : ℝ} (hM : ‖A‖ ≤ M)
    (h : ∀ u ∈ Set.Icc (-M) M, F u = G u) : filterOp F A = filterOp G A := by
  exact cfc_congr fun z hz => h _ (basic_spectrum_re_mem hM hz)

theorem norm_filterOp_le (F : ℝ → ℂ) {M C : ℝ} (hM : ‖A‖ ≤ M) (hC : 0 ≤ C)
    (h : ∀ u ∈ Set.Icc (-M) M, ‖F u‖ ≤ C) : ‖filterOp F A‖ ≤ C := by
  exact norm_cfc_le hC fun z hz => h _ (basic_spectrum_re_mem hM hz)

/-! ## The evolution -/

theorem evol_eq_filterOp (t : ℝ) :
    evol A t = filterOp (fun u => Complex.exp (-(Complex.I * t * u))) A := by
  have := hA.isStarNormal
  rw [evol, ← CFC.complex_exp_eq_normedSpace_exp (p := IsStarNormal)
    (IsStarNormal.smul (-((t : ℂ) * Complex.I)) A),
    ← cfc_comp_smul (-((t : ℂ) * Complex.I)) Complex.exp A Complex.continuous_exp.continuousOn]
  refine cfc_congr fun z hz => ?_
  have hz' : z = (z.re : ℂ) := hA.mem_spectrum_eq_re hz
  change Complex.exp (-((t : ℂ) * Complex.I) * z) = Complex.exp (-(Complex.I * t * (z.re : ℂ)))
  rw [← hz']
  congr 1
  ring

theorem evol_mem_unitary (t : ℝ) : evol A t ∈ unitary (Op d) := by
  let +nondep : NormedAlgebra ℚ (Op d) := .restrictScalars ℚ ℂ _
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (hA.smul_mem_skewAdjoint ?_)
  simp [skewAdjoint.mem_iff]

theorem norm_evol_apply (t : ℝ) (ψ : State d) : ‖evol A t ψ‖ = ‖ψ‖ := by
  exact ContinuousLinearMap.norm_map_of_mem_unitary (evol_mem_unitary hA t) ψ

theorem star_evol (t : ℝ) : star (evol A t) = evol A (-t) := by
  rw [evol_eq_filterOp hA, evol_eq_filterOp hA, star_filterOp hA]
  congr 1
  funext u
  rw [← Complex.exp_conj]
  simp

omit hA in
theorem evol_zero : evol A 0 = 1 := by
  rw [evol, Complex.ofReal_zero, zero_mul, neg_zero, zero_smul ℂ A, NormedSpace.exp_zero]

omit hA in
theorem evol_add (s t : ℝ) : evol A (s + t) = evol A s * evol A t := by
  let +nondep : NormedAlgebra ℚ (Op d) := .restrictScalars ℚ ℂ _
  rw [evol, Complex.ofReal_add, add_mul, neg_add, add_smul _ _ A, NormedSpace.exp_add_of_commute]
  · rfl
  · exact ((Commute.refl A).smul_left _).smul_right _

omit hA in
theorem hasDerivAt_evol (t : ℝ) :
    HasDerivAt (evol A) (-(Complex.I • (A * evol A t))) t := by
  have e : evol A = fun u : ℝ => NormedSpace.exp (u • (-(Complex.I • A))) := by
    funext u
    change NormedSpace.exp (-((u : ℂ) * Complex.I) • A) = _
    rw [neg_smul _ A, mul_smul _ _ A]
    congr 1
    rw [smul_neg _ (Complex.I • A)]
    exact congrArg Neg.neg (IsScalarTower.algebraMap_smul ℂ u (Complex.I • A))
  rw [e]
  refine (hasDerivAt_exp_smul_const' (-(Complex.I • A)) t).congr_deriv ?_
  exact (neg_mul (Complex.I • A) _).trans (congrArg Neg.neg (smul_mul_assoc Complex.I A _))

omit hA in
theorem continuous_evol : Continuous (evol A) := by
  exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_evol t).continuousAt

theorem evol_filterOp_comm (t : ℝ) (F : ℝ → ℂ) : Commute (evol A t) (filterOp F A) := by
  rw [evol_eq_filterOp hA]
  exact filterOp_comm hA _ F

/-! ## The resolvent -/

variable {z : ℂ}

omit hA in
private theorem basic_sub_ne (hz : z.im ≠ 0) (u : ℝ) : (u : ℂ) - z ≠ 0 := by
  intro h
  apply hz
  have := congrArg Complex.im h
  simpa using this

private theorem basic_filter_inverse (hz : z.im ≠ 0) :
    (A - z • 1) * filterOp (fun u => ((u : ℂ) - z)⁻¹) A = 1 ∧
      filterOp (fun u => ((u : ℂ) - z)⁻¹) A * (A - z • 1) = 1 := by
  have hc1 : Continuous fun u : ℝ => (u : ℂ) - z := by fun_prop
  have hc2 : Continuous fun u : ℝ => ((u : ℂ) - z)⁻¹ := hc1.inv₀ (basic_sub_ne hz)
  have hA1 : filterOp (fun u => (u : ℂ) - z) A = A - z • 1 := by
    have h := filterOp_const_mul hA z (F := fun _ => 1) continuous_const
    simp only [mul_one, filterOp_one hA] at h
    rw [filterOp_sub hA Complex.continuous_ofReal continuous_const, filterOp_id hA, h]
  constructor
  · rw [← hA1, ← filterOp_mul hA hc1 hc2, ← filterOp_one hA]
    congr 1
    exact funext fun u => mul_inv_cancel₀ (basic_sub_ne hz u)
  · rw [← hA1, ← filterOp_mul hA hc2 hc1, ← filterOp_one hA]
    congr 1
    exact funext fun u => inv_mul_cancel₀ (basic_sub_ne hz u)

private theorem basic_isUnit_sub (hz : z.im ≠ 0) : IsUnit (A - z • (1 : Op d)) :=
  ⟨⟨_, _, (basic_filter_inverse hA hz).1, (basic_filter_inverse hA hz).2⟩, rfl⟩

theorem resolventOp_mul_cancel (hz : z.im ≠ 0) : resolventOp A z * (A - z • 1) = 1 := by
  exact Ring.inverse_mul_cancel _ (basic_isUnit_sub hA hz)

theorem mul_resolventOp_cancel (hz : z.im ≠ 0) : (A - z • 1) * resolventOp A z = 1 := by
  exact Ring.mul_inverse_cancel _ (basic_isUnit_sub hA hz)

private theorem basic_resolventOp_eq (hz : z.im ≠ 0) :
    resolventOp A z = filterOp (fun u => ((u : ℂ) - z)⁻¹) A :=
  left_inv_eq_right_inv (resolventOp_mul_cancel hA hz) (basic_filter_inverse hA hz).1

theorem norm_resolventOp_le (hz : z.im ≠ 0) : ‖resolventOp A z‖ ≤ |z.im|⁻¹ := by
  rw [basic_resolventOp_eq hA hz]
  refine norm_filterOp_le hA _ le_rfl (inv_nonneg.2 (abs_nonneg _)) fun u _ => ?_
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.2 hz) ?_
  simpa using Complex.abs_im_le_norm ((u : ℂ) - z)

theorem resolventOp_eq_filterOp (hz : z.im ≠ 0) :
    resolventOp A z = filterOp (fun u => ((u : ℂ) - z)⁻¹) A := by
  exact basic_resolventOp_eq hA hz

theorem star_resolventOp (hz : z.im ≠ 0) :
    star (resolventOp A z) = resolventOp A ((starRingEnd ℂ) z) := by
  have hz' : ((starRingEnd ℂ) z).im ≠ 0 := by simpa using hz
  rw [resolventOp_eq_filterOp hA hz, resolventOp_eq_filterOp hA hz', star_filterOp hA]
  simp

/-- The resolvent identity `G(z) - G(w) = (z - w) G(z) G(w)`. -/
theorem resolventOp_sub {w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    resolventOp A z - resolventOp A w = (z - w) • (resolventOp A z * resolventOp A w) := by
  have h1 := resolventOp_mul_cancel hA hz
  have h2 := mul_resolventOp_cancel hA hw
  have h3 : ∀ P X Y Q : Op d, P * (X * Q) - P * Y * Q = P * (X - Y) * Q := fun P X Y Q => by
    rw [mul_sub, sub_mul, mul_assoc P X Q]
  calc resolventOp A z - resolventOp A w
      = resolventOp A z * ((A - w • 1) * resolventOp A w) -
          (resolventOp A z * (A - z • 1)) * resolventOp A w := by rw [h1, h2, mul_one, one_mul]
    _ = resolventOp A z * ((A - w • 1) - (A - z • 1)) * resolventOp A w := h3 _ _ _ _
    _ = resolventOp A z * ((z - w) • (1 : Op d)) * resolventOp A w := by
      rw [sub_sub_sub_cancel_left, ← sub_smul z w (1 : Op d)]
    _ = (z - w) • (resolventOp A z * resolventOp A w) := by
      rw [mul_smul_comm, mul_one, smul_mul_assoc]

private theorem basic_resolventOp_comm {w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    resolventOp A z * resolventOp A w = resolventOp A w * resolventOp A z := by
  rw [resolventOp_eq_filterOp hA hz, resolventOp_eq_filterOp hA hw]
  exact filterOp_comm hA _ _

private theorem basic_imOp (hz : z.im ≠ 0) :
    imOp (resolventOp A z) = (z.im : ℂ) • (resolventOp A z * star (resolventOp A z)) := by
  have hz' : ((starRingEnd ℂ) z).im ≠ 0 := by simpa using hz
  rw [imOp, star_resolventOp hA hz, resolventOp_sub hA hz hz', smul_smul, Complex.sub_conj]
  congr 1
  have hI := Complex.I_ne_zero
  push_cast
  field_simp

/-- The Ward identity `Im G(z) = Im z · G(z)* G(z)`. -/
theorem imOp_resolventOp (hz : z.im ≠ 0) :
    imOp (resolventOp A z) = (z.im : ℂ) • (star (resolventOp A z) * resolventOp A z) := by
  have hz' : ((starRingEnd ℂ) z).im ≠ 0 := by simpa using hz
  rw [basic_imOp hA hz, star_resolventOp hA hz, basic_resolventOp_comm hA hz hz']

theorem imOp_resolventOp' (hz : z.im ≠ 0) :
    imOp (resolventOp A z) = (z.im : ℂ) • (resolventOp A z * star (resolventOp A z)) := by
  exact basic_imOp hA hz

end Calculus

/-- The Green function is symmetric, since the matrix of the Hamiltonian is real symmetric. -/
theorem green_symm (g : ℝ) (ω : Disorder d) (z : ℂ) (hz : z.im ≠ 0) (x y : Site d) :
    green (hamiltonian g ω) z x y = green (hamiltonian g ω) z y x := by
  have hH := hamiltonian_isSelfAdjoint g ω
  have hz' : ((starRingEnd ℂ) z).im ≠ 0 := by simpa using hz
  -- the resolvent at the conjugate point is the complex conjugate of the resolvent
  have hconj : ∀ u v : Site d, (starRingEnd ℂ)
      (green (hamiltonian g ω) ((starRingEnd ℂ) z) u v) = green (hamiltonian g ω) z u v := by
    intro u v
    set φ : State d := resolventOp (hamiltonian g ω) ((starRingEnd ℂ) z) (delta v) with hφ
    have hle : ∀ w, ‖(starRingEnd ℂ) (φ w)‖ ≤ ‖φ (Equiv.refl _ w)‖ := fun w => by simp
    set φc : State d := ⟨fun w => (starRingEnd ℂ) (φ w), memlp_of_le (Equiv.refl _) φ _ hle⟩
      with hφc
    have hφc_apply : ∀ w, φc w = (starRingEnd ℂ) (φ w) := fun _ => rfl
    have h1 : (hamiltonian g ω - (starRingEnd ℂ) z • 1) φ = delta v := by
      have := congrArg (fun B : Op d => B (delta v)) (mul_resolventOp_cancel hH hz')
      exact this
    have h2 : (hamiltonian g ω - z • 1) φc = delta v := by
      refine lp.ext (funext fun w => ?_)
      have h3 : (starRingEnd ℂ) (((hamiltonian g ω - (starRingEnd ℂ) z • 1) φ) w) =
          (delta v) w := by
        rw [h1, delta_apply]
        split_ifs <;> simp
      rw [← h3]
      change (hamiltonian g ω φc) w - z * φc w =
        (starRingEnd ℂ) ((hamiltonian g ω φ) w - (starRingEnd ℂ) z * φ w)
      rw [hamiltonian_apply, hamiltonian_apply]
      simp [hφc_apply]
    have h4 : φc = resolventOp (hamiltonian g ω) z (delta v) := by
      rw [← h2]
      have := congrArg (fun B : Op d => B φc) (resolventOp_mul_cancel hH hz)
      exact this.symm
    rw [green, ← hφ, ← hφc_apply, h4]
    rfl
  rw [← hconj y x, green, green, ← inner_delta_left x, ← inner_delta_left y, inner_conj_symm,
    ← star_resolventOp hH hz]
  exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

end AndersonDiffusion
