-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Shell
public import AndersonDiffusion.Proofs.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exponential decay of the Green function and the second derivative of the free symbol

* `prop_3_4_2_decay_proof`, for Proposition 3.4(2): the column `x ↦ G(z)_{x0}` of the resolvent,
  weighted by `exp(κ|x|₁)` with `κ = min(1, Im z/(8d))`, has `ℓ²` norm at most `2/Im z`. The proof
  multiplies the column by the bounded weight `exp(κ min(|x|₁, M))`. The weighted column solves the
  resolvent equation up to a hopping error of norm at most `4dκ ≤ Im z/2`. Then `M → ∞`.
* `prop_3_3_second_derivative_proof`, for Proposition 3.3: the second derivative at `0` of
  `k ↦ ∫ R(q) conj R(q - k) dq/(2π)ᵈ`. The translation invariance of the periodic integral moves
  one of the two derivatives to the other factor.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology Matrix
open scoped ENNReal InnerProductSpace ComplexOrder

variable {d : ℕ}

/-! ## The weighted column of the resolvent -/

theorem propagatordecay_exists_mul (f : Site d → ℂ) {C : ℝ} (hC : 0 < C) (hf : ∀ x, ‖f x‖ ≤ C)
    (χ : State d) : ∃ χ' : State d, (∀ x, χ' x = f x * χ x) ∧ ‖χ'‖ ≤ C * ‖χ‖ := by
  have hC' : (C : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC.ne'
  have h1 : ∀ x, ‖f x / (C : ℂ)‖ ≤ 1 := fun x => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC.le]
    exact (div_le_one hC).2 (hf x)
  refine ⟨(C : ℂ) • mulOp (fun x => f x / (C : ℂ)) h1 χ, fun x => ?_, ?_⟩
  · rw [lp.coeFn_smul, Pi.smul_apply, mulOp_apply, smul_eq_mul, ← mul_assoc,
      mul_div_cancel₀ _ hC']
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC.le]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    simpa using (mulOp (fun x => f x / (C : ℂ)) h1).le_of_opNorm_le (norm_mulOp_le _ h1) χ

theorem propagatordecay_sum_apply (ψ : Fin d → State d) (x : Site d) :
    (∑ j, ψ j : State d) x = ∑ j, ψ j x := by
  rw [lp.coeFn_sum, Finset.sum_apply]

/-- The equation `(H - z) G(z) e₀ = e₀` at each site, for `Im z > 0`. -/
theorem propagatordecay_column_eq (g : ℝ) (ω : Disorder d) {z : ℂ} (hz : 0 < z.im) (x : Site d) :
    -∑ j, (green (hamiltonian g ω) z (x + unitSite j) 0 +
        green (hamiltonian g ω) z (x - unitSite j) 0) +
      (g : ℂ) * (ω x : ℝ) * green (hamiltonian g ω) z x 0 -
      z * green (hamiltonian g ω) z x 0 = (delta 0 : State d) x := by
  have h := congrArg (fun A : Op d => (A (delta 0)) x)
    (mul_resolventOp_cancel (hamiltonian_isSelfAdjoint g ω) hz.ne')
  have h2 : (hamiltonian g ω (resolventOp (hamiltonian g ω) z (delta 0))) x -
      z * (resolventOp (hamiltonian g ω) z (delta 0)) x = (delta 0 : State d) x := h
  rw [hamiltonian_apply] at h2
  exact h2

/-- The weighted bound for a bounded weight `w` with `w(0) = 1` that changes by at most the
relative amount `δ` between neighbours, where `2dδ ≤ Im z/2`. -/
theorem propagatordecay_weighted (g : ℝ) (ω : Disorder d) {z : ℂ} (hz : 0 < z.im)
    (w : Site d → ℝ) (hw : ∀ x, 0 < w x) (hw0 : w 0 = 1) {B δ : ℝ} (hB : ∀ x, w x ≤ B)
    (hδ : 0 < δ) (hδz : 2 * d * δ ≤ z.im / 2)
    (hp : ∀ x j, |w x - w (x + unitSite j)| ≤ δ * w x)
    (hm : ∀ x j, |w x - w (x - unitSite j)| ≤ δ * w x) :
    ∃ φ : State d, (∀ x, φ x = (w x : ℂ) * green (hamiltonian g ω) z x 0) ∧
      ‖φ‖ ≤ 2 / z.im := by
  set H := hamiltonian g ω with hH
  have hHsa : IsSelfAdjoint H := hamiltonian_isSelfAdjoint g ω
  obtain ⟨φ, hφ, -⟩ := propagatordecay_exists_mul (fun x => (w x : ℂ)) ((hw 0).trans_le (hB 0))
    (fun x => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hw x).le]
      exact hB x) (resolventOp H z (delta 0))
  have hφ' : ∀ x, φ x = (w x : ℂ) * green H z x 0 := hφ
  refine ⟨φ, hφ', ?_⟩
  have hratio : ∀ (x : Site d) (y : Site d), |w x - w y| ≤ δ * w x →
      ‖((1 - w y / w x : ℝ) : ℂ)‖ ≤ δ := fun x y h => by
    rw [Complex.norm_real, Real.norm_eq_abs, one_sub_div (hw x).ne', abs_div, abs_of_pos (hw x)]
    exact (div_le_iff₀ (hw x)).2 h
  choose u hu hun using fun j : Fin d => propagatordecay_exists_mul
    (fun x => ((1 - w (x - unitSite j) / w x : ℝ) : ℂ)) hδ (fun x => hratio _ _ (hm x j)) φ
  choose v hv hvn using fun j : Fin d => propagatordecay_exists_mul
    (fun x => ((1 - w (x + unitSite j) / w x : ℝ) : ℂ)) hδ (fun x => hratio _ _ (hp x j)) φ
  set r : State d := ∑ j, (shiftOp (-unitSite j) (u j) + shiftOp (unitSite j) (v j)) with hr
  have hrn : ‖r‖ ≤ z.im / 2 * ‖φ‖ := by
    have h1 : ∀ j : Fin d, ‖shiftOp (-unitSite j) (u j) + shiftOp (unitSite j) (v j)‖ ≤
        2 * δ * ‖φ‖ := fun j => by
      have h2 := (shiftOp (-unitSite j)).le_of_opNorm_le (norm_shiftOp_le _) (u j)
      have h3 := (shiftOp (unitSite j)).le_of_opNorm_le (norm_shiftOp_le _) (v j)
      have h4 := norm_add_le (shiftOp (-unitSite j) (u j)) (shiftOp (unitSite j) (v j))
      have h5 := hun j
      have h6 := hvn j
      linarith
    have h2 : ‖r‖ ≤ ∑ _j : Fin d, 2 * δ * ‖φ‖ := norm_sum_le_of_le _ fun j _ => h1 j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right hδz (norm_nonneg φ)
    linarith
  have hwne : ∀ x, (w x : ℂ) ≠ 0 := fun x => Complex.ofReal_ne_zero.2 (hw x).ne'
  have hcancel : ∀ (x y : Site d) (c : ℂ),
      ((1 - w y / w x : ℝ) : ℂ) * ((w x : ℂ) * c) = ((w x : ℂ) - w y) * c := fun x y c => by
    have := hwne x
    push_cast
    field_simp
  have heq : (H - z • (1 : Op d)) φ = delta 0 - r := by
    refine lp.ext (funext fun x => ?_)
    have h1 : ((H - z • (1 : Op d)) φ) x = (H φ) x - z * φ x := rfl
    have h2 : (delta 0 - r : State d) x = (delta 0 : State d) x - r x := rfl
    have h3 : r x = ∑ j, (((w (x + unitSite j) : ℂ) - w x) * green H z (x + unitSite j) 0 +
        ((w (x - unitSite j) : ℂ) - w x) * green H z (x - unitSite j) 0) := by
      rw [hr, propagatordecay_sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h4 : (shiftOp (-unitSite j) (u j) + shiftOp (unitSite j) (v j) : State d) x =
          u j (x - -unitSite j) + v j (x - unitSite j) := rfl
      rw [h4, sub_neg_eq_add, hu, hv, hφ', hφ', hcancel, hcancel, add_sub_cancel_right,
        sub_add_cancel]
    have h5 : (w x : ℂ) * (delta 0 : State d) x = (delta 0 : State d) x := by
      rw [delta_apply]
      split_ifs with h
      · rw [h, hw0]; simp
      · simp
    have h6 := congrArg (fun c => (w x : ℂ) * c) (propagatordecay_column_eq g ω hz x)
    simp only [h5] at h6
    rw [h1, h2, h3, ← h6, hH, hamiltonian_apply, ← hH]
    simp only [hφ']
    simp only [mul_sub, mul_add, mul_neg, Finset.mul_sum, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  have hφeq : φ = resolventOp H z (delta 0 - r) := by
    rw [← heq]
    exact (congrArg (fun A : Op d => A φ) (resolventOp_mul_cancel hHsa hz.ne')).symm
  have h1 : ‖φ‖ ≤ |z.im|⁻¹ * ‖(delta 0 - r : State d)‖ := by
    conv_lhs => rw [hφeq]
    exact (resolventOp H z).le_of_opNorm_le (norm_resolventOp_le hHsa hz.ne') _
  have h2 : ‖(delta 0 - r : State d)‖ ≤ 1 + z.im / 2 * ‖φ‖ := by
    have := norm_sub_le (delta 0 : State d) r
    rw [norm_delta] at this
    linarith
  rw [abs_of_pos hz] at h1
  have h3 : z.im * ‖φ‖ ≤ 1 + z.im / 2 * ‖φ‖ := by
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2
      (inv_nonneg.2 hz.le))) hz.le
    rwa [← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul] at h4
  rw [le_div_iff₀ hz]
  linarith

/-! ## The graph norm and the truncated weight -/

theorem propagatordecay_siteNormOne_nonneg (x : Site d) : 0 ≤ siteNormOne x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem propagatordecay_siteNormOne_unit (j : Fin d) : siteNormOne (unitSite j) = 1 := by
  rw [siteNormOne, Finset.sum_eq_single j]
  · simp [unitSite]
  · intro i _ hij
    simp [unitSite, Pi.single_eq_of_ne hij]
  · simp

theorem propagatordecay_siteNormOne_sub (x y : Site d) :
    |siteNormOne x - siteNormOne y| ≤ siteNormOne (x - y) := by
  rw [siteNormOne, siteNormOne, siteNormOne, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simpa using abs_abs_sub_abs_le_abs_sub (x i : ℝ) (y i)

theorem propagatordecay_siteNormOne_neg (x : Site d) : siteNormOne (-x) = siteNormOne x := by
  simp [siteNormOne]

/-- For `0 ≤ κ ≤ 1` the truncated weight changes by at most the relative amount `2κ` between neighbours. -/
theorem propagatordecay_weight_step {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (M : ℝ) {x y : Site d}
    (h : siteNormOne (y - x) ≤ 1) :
    |Real.exp (κ * min (siteNormOne x) M) - Real.exp (κ * min (siteNormOne y) M)| ≤
      2 * κ * Real.exp (κ * min (siteNormOne x) M) := by
  set s := κ * min (siteNormOne y) M - κ * min (siteNormOne x) M with hs
  have h1 : |s| ≤ κ := by
    rw [hs, ← mul_sub, abs_mul, abs_of_nonneg hκ]
    refine mul_le_of_le_one_right hκ ?_
    exact (abs_inf_sub_inf_le_abs _ _ _).trans ((propagatordecay_siteNormOne_sub y x).trans h)
  have h2 : Real.exp (κ * min (siteNormOne y) M) =
      Real.exp (κ * min (siteNormOne x) M) * Real.exp s := by
    rw [← Real.exp_add, hs, add_sub_cancel]
  have h3 := Real.abs_exp_sub_one_le (h1.trans hκ1)
  rw [h2, ← mul_one_sub, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm, mul_comm]
  exact mul_le_mul_of_nonneg_right (h3.trans (by linarith)) (Real.exp_pos _).le

/-- The bound for the truncated weight, summed over a finite set of sites. -/
theorem propagatordecay_finset_bound (hd : 0 < d) (g : ℝ) (ω : Disorder d) {z : ℂ}
    (hz : 0 < z.im) (s : Finset (Site d)) :
    ∑ x ∈ s, Real.exp (2 * min 1 (z.im / (8 * d)) * siteNormOne x) *
      ‖green (hamiltonian g ω) z x 0‖ ^ 2 ≤ (2 / z.im) ^ 2 := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  set κ : ℝ := min 1 (z.im / (8 * d)) with hκdef
  have hκ : 0 < κ := lt_min one_pos (by positivity)
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκz : 2 * d * (2 * κ) ≤ z.im / 2 := by
    have h1 : κ ≤ z.im / (8 * d) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, siteNormOne x ≤ M :=
    ⟨∑ x ∈ s, siteNormOne x, Finset.sum_nonneg fun x _ => propagatordecay_siteNormOne_nonneg x,
      fun x hx => Finset.single_le_sum (f := siteNormOne)
        (fun y _ => propagatordecay_siteNormOne_nonneg y) hx⟩
  obtain ⟨φ, hφ, hφn⟩ := propagatordecay_weighted g ω hz
    (fun x => Real.exp (κ * min (siteNormOne x) M)) (fun x => Real.exp_pos _)
    (by simp [siteNormOne, hM0]) (B := Real.exp (κ * M)) (δ := 2 * κ)
    (fun x => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (min_le_right _ _) hκ.le))
    (by positivity) hκz
    (fun x j => propagatordecay_weight_step hκ.le hκ1 M (by
      rw [add_sub_cancel_left, propagatordecay_siteNormOne_unit]))
    (fun x j => propagatordecay_weight_step hκ.le hκ1 M (by
      rw [sub_sub_cancel_left, propagatordecay_siteNormOne_neg,
        propagatordecay_siteNormOne_unit]))
  have h1 : ∀ x ∈ s, Real.exp (2 * κ * siteNormOne x) * ‖green (hamiltonian g ω) z x 0‖ ^ 2 =
      ‖φ x‖ ^ 2 := fun x hx => by
    rw [hφ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      min_eq_left (hM x hx), ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl h1]
  refine ((summable_sq φ).sum_le_tsum s fun _ _ => by positivity).trans ?_
  rw [← norm_sq_eq_tsum]
  exact pow_le_pow_left₀ (norm_nonneg _) hφn 2

/-- The deterministic off-diagonal decay in the proof of Proposition 3.4(2), for `d ≥ 1` and `Im z > 0`: with
`κ₀ = min(1, Im z/(8d))`, `∑ₓ exp(2κ₀|x|₁) |G(z)_{x0}|² ≤ (2/Im z)²`, and the mass outside the ball of radius
`R` is at most `4 (Im z)⁻² exp(-2κ₀R)`. -/
theorem prop_3_4_2_decay_proof (hd : 0 < d) (g : ℝ) (ω : Disorder d) (z : ℂ) (hz : 0 < z.im)
    (R : ℝ) :
    (Summable fun x : Site d => Real.exp (2 * min 1 (z.im / (8 * d)) * siteNormOne x) *
        ‖green (hamiltonian g ω) z x 0‖ ^ 2) ∧
      ∑' x : Site d, Real.exp (2 * min 1 (z.im / (8 * d)) * siteNormOne x) *
        ‖green (hamiltonian g ω) z x 0‖ ^ 2 ≤ (2 / z.im) ^ 2 ∧
      ∑' x : Site d, {x : Site d | R < siteNormOne x}.indicator
        (fun x => ‖green (hamiltonian g ω) z x 0‖ ^ 2) x ≤
          4 * (z.im ^ 2)⁻¹ * Real.exp (-(2 * min 1 (z.im / (8 * d)) * R)) := by
  have hbound := propagatordecay_finset_bound hd g ω hz
  have hκ : 0 < min 1 (z.im / (8 * d)) := lt_min one_pos (by positivity)
  set κ : ℝ := min 1 (z.im / (8 * d)) with hκdef
  have hnn : ∀ x : Site d, 0 ≤ Real.exp (2 * κ * siteNormOne x) *
      ‖green (hamiltonian g ω) z x 0‖ ^ 2 := fun x => by positivity
  have hs : Summable fun x : Site d => Real.exp (2 * κ * siteNormOne x) *
      ‖green (hamiltonian g ω) z x 0‖ ^ 2 := summable_of_sum_le hnn hbound
  have ht : ∑' x : Site d, Real.exp (2 * κ * siteNormOne x) *
      ‖green (hamiltonian g ω) z x 0‖ ^ 2 ≤ (2 / z.im) ^ 2 := hs.tsum_le_of_sum_le hbound
  refine ⟨hs, ht, ?_⟩
  have h1 : ∀ x : Site d, {x : Site d | R < siteNormOne x}.indicator
      (fun x => ‖green (hamiltonian g ω) z x 0‖ ^ 2) x ≤
      Real.exp (-(2 * κ * R)) * (Real.exp (2 * κ * siteNormOne x) *
        ‖green (hamiltonian g ω) z x 0‖ ^ 2) := fun x => by
    by_cases hx : R < siteNormOne x
    · rw [Set.indicator_of_mem (show x ∈ {x : Site d | R < siteNormOne x} from hx), ← mul_assoc,
        ← Real.exp_add]
      refine le_mul_of_one_le_left (by positivity) (Real.one_le_exp ?_)
      have := mul_le_mul_of_nonneg_left hx.le (by positivity : 0 ≤ 2 * κ)
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ {x : Site d | R < siteNormOne x} from hx)]
      exact mul_nonneg (Real.exp_pos _).le (hnn x)
  have h2 : Summable fun x : Site d => {x : Site d | R < siteNormOne x}.indicator
      (fun x => ‖green (hamiltonian g ω) z x 0‖ ^ 2) x :=
    Summable.of_nonneg_of_le (fun x => Set.indicator_nonneg (fun _ _ => by positivity) x) h1
      (hs.mul_left _)
  refine (h2.tsum_le_tsum h1 (hs.mul_left _)).trans ?_
  rw [tsum_mul_left, mul_comm]
  refine mul_le_mul_of_nonneg_right (ht.trans_eq ?_) (Real.exp_pos _).le
  rw [div_pow, div_eq_mul_inv]
  norm_num

/-! ## The periodic momentum integral -/

instance propagatordecay_momentum_finite : IsFiniteMeasure (momentum d) := by
  have h : IsFiniteMeasure (ENNReal.ofReal (2 * Real.pi)⁻¹ •
      (volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold momentum
  infer_instance

/-- The translation by `s` on the circle `[-π,π)`, as a measure-preserving map of the cell. -/
theorem propagatordecay_exists_shift (s : ℝ) : ∃ h : ℝ → ℝ,
    MeasurePreserving h ((volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi))
      ((volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi)) ∧
    ∀ x, ∃ n : ℤ, h x = x + s + n * (2 * Real.pi) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcell : (volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi) =
      (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc
  have h1 := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  have h2 : MeasurePreserving (fun y : AddCircle (2 * Real.pi) => y + (s : AddCircle (2 * Real.pi)))
      volume volume := measurePreserving_add_right _ _
  have h3 := AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := -Real.pi)
  have h4 : MeasurePreserving
      (Subtype.val : Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) → ℝ)
      (Measure.comap Subtype.val volume)
      (volume.restrict (Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) :=
    measurePreserving_subtype_coe measurableSet_Ioc
  refine ⟨_, hcell ▸ h4.comp (h3.comp (h2.comp h1)), fun x => ?_⟩
  have h5 : (((AddCircle.equivIoc (2 * Real.pi) (-Real.pi)
      ((x : AddCircle (2 * Real.pi)) + (s : AddCircle (2 * Real.pi))) : ℝ)) :
        AddCircle (2 * Real.pi)) = ((x + s : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_equivIoc, AddCircle.coe_add]
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 h5.symm)
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul] at hn
  simp only [Function.comp_apply]
  linarith

/-- The momentum integral of a continuous `2π`-periodic function is translation invariant. -/
theorem propagatordecay_integral_shift (F : (Fin d → ℝ) → ℂ) (hF : Continuous F)
    (hper : ∀ q q' : Fin d → ℝ, (∀ i, ∃ n : ℤ, q' i = q i + n * (2 * Real.pi)) → F q' = F q)
    (u : Fin d → ℝ) : ∫ q, F (q + u) ∂momentum d = ∫ q, F q ∂momentum d := by
  choose h hh hn using propagatordecay_exists_shift
  have hfin : IsFiniteMeasure (ENNReal.ofReal (2 * Real.pi)⁻¹ •
      (volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hmp : MeasurePreserving (fun q : Fin d → ℝ => fun i => h (u i) (q i)) (momentum d)
      (momentum d) :=
    measurePreserving_pi _ _ fun i => (hh (u i)).smul_measure _
  have h1 := integral_map (μ := momentum d) hmp.measurable.aemeasurable
    (f := F) hF.aestronglyMeasurable
  rw [hmp.map_eq] at h1
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  exact (hper _ _ fun i => hn (u i) (q i)).symm

/-! ## The derivative of the free propagator under the integral -/

theorem propagatordecay_dispersion_periodic {q q' : Fin d → ℝ}
    (h : ∀ i, ∃ n : ℤ, q' i = q i + n * (2 * Real.pi)) : dispersion q' = dispersion q := by
  unfold dispersion
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨n, hn⟩ := h i
  rw [hn, Real.cos_add_int_mul_two_pi]

theorem propagatordecay_continuous_dispersion : Continuous (dispersion (d := d)) := by
  unfold dispersion
  fun_prop

theorem propagatordecay_sub_ne {w : ℂ} (hw : w.im ≠ 0) (x : ℝ) : (x : ℂ) - w ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this
  exact hw this

theorem propagatordecay_continuous_inv {w : ℂ} (hw : w.im ≠ 0) :
    Continuous fun q : Fin d → ℝ => ((dispersion q : ℂ) - w)⁻¹ :=
  ((Complex.continuous_ofReal.comp propagatordecay_continuous_dispersion).sub
    continuous_const).inv₀ fun _ => propagatordecay_sub_ne hw _

theorem propagatordecay_norm_inv_le {w : ℂ} (hw : w.im ≠ 0) (x : ℝ) :
    ‖((x : ℂ) - w)⁻¹‖ ≤ |w.im|⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (abs_pos.2 hw) ?_
  simpa using Complex.abs_im_le_norm ((x : ℂ) - w)

theorem propagatordecay_hasDerivAt_dispersion (q : Fin d → ℝ) (a : Fin d) (σ s : ℝ) :
    HasDerivAt (fun s : ℝ => dispersion (q + (σ * s) • (Pi.single a (1 : ℝ) : Fin d → ℝ)))
      (σ * (2 * Real.sin (q a + σ * s))) s := by
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun s : ℝ => Real.cos ((q + (σ * s) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) j))
        (-Real.sin ((q + (σ * s) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) j) *
          (σ * (Pi.single a (1 : ℝ) : Fin d → ℝ) j)) s := fun j _ => by
    refine HasDerivAt.cos ?_
    simpa using (((hasDerivAt_id s).const_mul σ).mul_const
      ((Pi.single a (1 : ℝ) : Fin d → ℝ) j)).const_add (q j)
  have h2 := (HasDerivAt.fun_sum h1).const_mul (-2 : ℝ)
  refine h2.congr_deriv ?_
  rw [Finset.sum_eq_single a]
  · simp
    ring
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem propagatordecay_hasDerivAt_integral {w : ℂ} (hw : w.im ≠ 0) (a : Fin d) (σ : ℝ)
    (g : (Fin d → ℝ) → ℂ) (hg : Continuous g) (C : ℝ) (hC : ∀ q, ‖g q‖ ≤ C) :
    HasDerivAt (fun s : ℝ => ∫ q, g q *
        ((dispersion (q + (σ * s) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) : ℂ) - w)⁻¹ ∂momentum d)
      (∫ q, g q * (-((σ * (2 * Real.sin (q a)) : ℝ) : ℂ) * ((dispersion q : ℂ) - w)⁻¹ ^ 2)
        ∂momentum d) 0 := by
  have hshift : ∀ s : ℝ, Continuous fun q : Fin d → ℝ =>
      q + (σ * s) • (Pi.single a (1 : ℝ) : Fin d → ℝ) := fun s => continuous_id.add continuous_const
  have hcont : ∀ s : ℝ, Continuous fun q : Fin d → ℝ => g q *
      ((dispersion (q + (σ * s) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) : ℂ) - w)⁻¹ := fun s =>
    hg.mul ((propagatordecay_continuous_inv hw).comp (hshift s))
  have hcont' : Continuous fun q : Fin d → ℝ => g q *
      (-((σ * (2 * Real.sin (q a + σ * 0)) : ℝ) : ℂ) *
        ((dispersion (q + (σ * 0) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) : ℂ) - w)⁻¹ ^ 2) := by
    refine hg.mul (Continuous.mul ?_ (((propagatordecay_continuous_inv hw).comp (hshift 0)).pow 2))
    fun_prop
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := momentum d) (𝕜 := ℝ)
    (F := fun s q => g q *
      ((dispersion (q + (σ * s) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) : ℂ) - w)⁻¹)
    (F' := fun s q => g q * (-((σ * (2 * Real.sin (q a + σ * s)) : ℝ) : ℂ) *
      ((dispersion (q + (σ * s) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) : ℂ) - w)⁻¹ ^ 2))
    (x₀ := (0 : ℝ)) (s := Set.univ)
    (bound := fun _ => C * (|σ| * 2 * |w.im|⁻¹ ^ 2)) univ_mem
    (Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    (Integrable.of_bound (hcont 0).aestronglyMeasurable (C * |w.im|⁻¹)
      (Eventually.of_forall fun q => ?_))
    hcont'.aestronglyMeasurable
    (Eventually.of_forall fun q s _ => ?_) (integrable_const _)
    (Eventually.of_forall fun q s _ => ?_)).2
  · simpa using key
  · rw [norm_mul]
    exact mul_le_mul (hC q) (propagatordecay_norm_inv_le hw _) (norm_nonneg _) hC0
  · rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_two]
    refine mul_le_mul (hC q) ?_ (by positivity) hC0
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (propagatordecay_norm_inv_le hw _) 2)
      (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (q a + σ * s))
      (by positivity : 0 ≤ |σ| * 2)
    linarith
  · have h1 := (propagatordecay_hasDerivAt_dispersion q a σ s).ofReal_comp.sub_const w
    have h2 := (h1.inv (propagatordecay_sub_ne hw _)).const_mul (g q)
    refine h2.congr_deriv ?_
    rw [inv_pow, div_eq_mul_inv]

/-- The integration by parts in Proposition 3.3: with `R(q) = (a(q) - w)⁻¹`, `Im w > 0` and
`I(k) = ∫ R(q) conj R(q - k) dq/(2π)ᵈ`, `-∂_a ∂_b I(0) = ∫ v_a v_b |R|⁴ dq/(2π)ᵈ`. -/
theorem prop_3_3_second_derivative_proof (w : ℂ) (hw : 0 < w.im) (a b : Fin d) :
    deriv (fun s : ℝ => deriv (fun t : ℝ =>
        ∫ q, ((dispersion q : ℂ) - w)⁻¹ * (starRingEnd ℂ)
          (((dispersion (q - s • Pi.single a 1 - t • Pi.single b 1) : ℝ) : ℂ) - w)⁻¹
            ∂momentum d) 0) 0 =
      -∫ q, (((2 * Real.sin (q a)) * (2 * Real.sin (q b)) *
          ‖((dispersion q : ℂ) - w)⁻¹‖ ^ 4 : ℝ) : ℂ) ∂momentum d := by
  set w' : ℂ := (starRingEnd ℂ) w with hw'def
  have hw0 : w.im ≠ 0 := hw.ne'
  have hw' : w'.im ≠ 0 := by simpa [hw'def] using hw0
  have hconj : ∀ x : ℝ, (starRingEnd ℂ) ((x : ℂ) - w)⁻¹ = ((x : ℂ) - w')⁻¹ := fun x => by
    rw [map_inv₀, map_sub, Complex.conj_ofReal]
  have hcR := propagatordecay_continuous_inv (d := d) hw0
  have hcS := propagatordecay_continuous_inv (d := d) hw'
  -- the translation by `s e_a`
  have hJ : ∀ s t : ℝ, ∫ q, ((dispersion q : ℂ) - w)⁻¹ * (starRingEnd ℂ)
      (((dispersion (q - s • Pi.single a 1 - t • Pi.single b 1) : ℝ) : ℂ) - w)⁻¹ ∂momentum d =
      ∫ q, ((dispersion (q + s • (Pi.single a (1 : ℝ) : Fin d → ℝ)) : ℂ) - w)⁻¹ *
        ((dispersion (q + (-1 * t) • (Pi.single b (1 : ℝ) : Fin d → ℝ)) : ℂ) - w')⁻¹
          ∂momentum d := by
    intro s t
    simp only [hconj]
    refine (propagatordecay_integral_shift (fun q : Fin d → ℝ => ((dispersion q : ℂ) - w)⁻¹ *
      (((dispersion (q - s • Pi.single a 1 - t • Pi.single b 1) : ℝ) : ℂ) - w')⁻¹) ?_ ?_
      (s • (Pi.single a (1 : ℝ) : Fin d → ℝ))).symm.trans ?_
    rotate_left 2
    · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      have h1 : q + s • (Pi.single a (1 : ℝ) : Fin d → ℝ) - s • Pi.single a 1 - t • Pi.single b 1 =
          q + (-1 * t) • (Pi.single b (1 : ℝ) : Fin d → ℝ) := by
        rw [add_sub_cancel_right, neg_one_mul, neg_smul, sub_eq_add_neg]
      simp only [h1]
    · exact hcR.mul (hcS.comp ((continuous_id.sub continuous_const).sub continuous_const))
    · intro q q' h
      have h1 : dispersion (q' - s • Pi.single a 1 - t • Pi.single b 1) =
          dispersion (q - s • Pi.single a 1 - t • Pi.single b 1) := by
        refine propagatordecay_dispersion_periodic fun i => ?_
        obtain ⟨n, hn⟩ := h i
        refine ⟨n, ?_⟩
        simp only [Pi.sub_apply, hn]
        ring
      simp only [propagatordecay_dispersion_periodic h, h1]
  -- the derivative in the direction `b`
  have hinner : ∀ s : ℝ, deriv (fun t : ℝ => ∫ q, ((dispersion q : ℂ) - w)⁻¹ * (starRingEnd ℂ)
      (((dispersion (q - s • Pi.single a 1 - t • Pi.single b 1) : ℝ) : ℂ) - w)⁻¹ ∂momentum d) 0 =
      ∫ q, (((2 * Real.sin (q b) : ℝ) : ℂ) * ((dispersion q : ℂ) - w')⁻¹ ^ 2) *
        ((dispersion (q + (1 * s) • (Pi.single a (1 : ℝ) : Fin d → ℝ)) : ℂ) - w)⁻¹ ∂momentum d := by
    intro s
    simp only [hJ]
    rw [(propagatordecay_hasDerivAt_integral hw' b (-1)
      (fun q : Fin d → ℝ => ((dispersion (q + s • (Pi.single a (1 : ℝ) : Fin d → ℝ)) : ℂ) - w)⁻¹)
      (hcR.comp (continuous_id.add continuous_const)) _
      (fun q => propagatordecay_norm_inv_le hw0 _)).deriv]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [one_mul]
    push_cast
    ring
  simp only [hinner]
  -- the derivative in the direction `a`
  rw [(propagatordecay_hasDerivAt_integral hw0 a 1
    (fun q => ((2 * Real.sin (q b) : ℝ) : ℂ) * ((dispersion q : ℂ) - w')⁻¹ ^ 2)
    (Continuous.mul (by fun_prop) (hcS.pow 2)) (2 * |w'.im|⁻¹ ^ 2) (fun q => ?_)).deriv,
    ← integral_neg]
  · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have h1 : ((dispersion q : ℂ) - w)⁻¹ * ((dispersion q : ℂ) - w')⁻¹ =
        ((‖((dispersion q : ℂ) - w)⁻¹‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : ((‖((dispersion q : ℂ) - w)⁻¹‖ : ℝ) : ℂ) ^ 4 =
        (((dispersion q : ℂ) - w)⁻¹ * ((dispersion q : ℂ) - w')⁻¹) ^ 2 := by
      rw [h1, Complex.ofReal_pow, ← pow_mul]
    push_cast
    rw [h2]
    ring
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (propagatordecay_norm_inv_le hw' _) 2)
      (by positivity) (by positivity)
    linarith [Real.abs_sin_le_one (q b)]

end AndersonDiffusion
