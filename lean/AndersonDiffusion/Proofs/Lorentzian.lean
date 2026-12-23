-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Laws
public import AndersonDiffusion.Proofs.Basic
public import AndersonDiffusion.Proofs.Random
public import AndersonDiffusion.Proofs.Trace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The conductivity as a Lorentzian integral of the current--current spectral measure

This is the formula for `σ_{η,l}(E)` in Section 1.1. By `Im G(E + iη) = L(H)` with the Lorentzian
`L(u) = η/((u - E)² + η²)` it is an integral of `L(a) L(b)`. The Lorentzian is cut off far outside
the spectrum of `H`, which gives compactly supported test functions with the same value at `H`, and
the cutoff is removed by dominated convergence.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-- The Lorentzian `L(u) = η/((u - E)² + η²)`. -/
noncomputable def lorentzianFun (η E u : ℝ) : ℝ := η / ((u - E) ^ 2 + η ^ 2)

theorem lorentzian_denom_pos {η : ℝ} (hη : 0 < η) (E u : ℝ) : 0 < (u - E) ^ 2 + η ^ 2 := by
  positivity

theorem lorentzian_continuous {η : ℝ} (hη : 0 < η) (E : ℝ) : Continuous (lorentzianFun η E) := by
  unfold lorentzianFun
  exact continuous_const.div (by fun_prop) fun u => (lorentzian_denom_pos hη E u).ne'

theorem lorentzian_nonneg {η : ℝ} (hη : 0 < η) (E u : ℝ) : 0 ≤ lorentzianFun η E u :=
  div_nonneg hη.le (lorentzian_denom_pos hη E u).le

theorem lorentzian_le {η : ℝ} (hη : 0 < η) (E u : ℝ) : lorentzianFun η E u ≤ η⁻¹ := by
  unfold lorentzianFun
  rw [div_le_iff₀ (lorentzian_denom_pos hη E u), inv_mul_eq_div, le_div_iff₀ hη]
  nlinarith [sq_nonneg (u - E)]

/-- The imaginary part of the resolvent is the Lorentzian of the operator. -/
theorem lorentzian_imOp {A : Op d} (hA : IsSelfAdjoint A) {η : ℝ} (hη : 0 < η) (E : ℝ) :
    imOp (resolventOp A (E + η * Complex.I)) =
      filterOp (fun u => (lorentzianFun η E u : ℂ)) A := by
  have hz : ((E : ℂ) + η * Complex.I).im ≠ 0 := by simpa using hη.ne'
  have hz' : ((starRingEnd ℂ) ((E : ℂ) + η * Complex.I)).im ≠ 0 := by simpa using hη.ne'
  have hc : ∀ {z : ℂ}, z.im ≠ 0 → Continuous fun u : ℝ => ((u : ℂ) - z)⁻¹ := by
    intro z hz
    refine Continuous.inv₀ (by fun_prop) fun u hu => hz ?_
    have h := congrArg Complex.im (sub_eq_zero.1 hu)
    simpa using h.symm
  have hs : Continuous fun u : ℝ => ((u : ℂ) - (E + η * Complex.I))⁻¹ -
      ((u : ℂ) - (starRingEnd ℂ) (E + η * Complex.I))⁻¹ := (hc hz).sub (hc hz')
  rw [imOp, star_resolventOp hA hz, resolventOp_eq_filterOp hA hz, resolventOp_eq_filterOp hA hz',
    ← filterOp_sub hA (hc hz) (hc hz'), ← filterOp_const_mul hA _ hs]
  congr 1
  funext u
  have h1 : (u : ℂ) - (E + η * Complex.I) ≠ 0 := fun h0 => hz (by
    have h := congrArg Complex.im (sub_eq_zero.1 h0)
    simpa using h.symm)
  have h2 : (u : ℂ) - (starRingEnd ℂ) (E + η * Complex.I) ≠ 0 := fun h0 => hz' (by
    have h := congrArg Complex.im (sub_eq_zero.1 h0)
    simpa using h.symm)
  have h3 : ((u : ℂ) - E) ^ 2 + (η : ℂ) ^ 2 =
      ((u : ℂ) - (E + η * Complex.I)) * ((u : ℂ) - (starRingEnd ℂ) (E + η * Complex.I)) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    linear_combination ((η : ℂ) ^ 2) * Complex.I_sq
  have h4 : (2 * Complex.I) ≠ 0 := by simp
  unfold lorentzianFun
  push_cast
  rw [h3, inv_sub_inv h1 h2, eq_div_iff (mul_ne_zero h1 h2), mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero h1 h2), inv_mul_eq_iff_eq_mul₀ h4]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- A continuous cutoff: `1` on `[-R, R]` and `0` outside `[-R-1, R+1]`. -/
noncomputable def lorentzianCutoff (R u : ℝ) : ℝ := max 0 (min 1 (R + 1 - |u|))

theorem lorentzian_cutoff_continuous (R : ℝ) : Continuous (lorentzianCutoff R) := by
  unfold lorentzianCutoff
  fun_prop

theorem lorentzian_cutoff_eq_one {R u : ℝ} (h : |u| ≤ R) : lorentzianCutoff R u = 1 := by
  unfold lorentzianCutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem lorentzian_cutoff_mem (R u : ℝ) : lorentzianCutoff R u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem lorentzian_cutoff_compact (R : ℝ) : HasCompactSupport (lorentzianCutoff R) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun u hu => ?_
  have h : R + 1 < |u| := by
    by_contra h
    exact hu (abs_le.1 (not_lt.1 h))
  unfold lorentzianCutoff
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- The Lorentzian times the cutoff that is `1` on `[-R, R]` and `0` outside `[-R-1, R+1]`. -/
noncomputable def lorentzianTest (η E R u : ℝ) : ℂ :=
  ((lorentzianCutoff R u * lorentzianFun η E u : ℝ) : ℂ)

theorem lorentzian_test_continuous {η : ℝ} (hη : 0 < η) (E R : ℝ) :
    Continuous (lorentzianTest η E R) :=
  Complex.continuous_ofReal.comp ((lorentzian_cutoff_continuous R).mul (lorentzian_continuous hη E))

theorem lorentzian_test_compact (η E R : ℝ) : HasCompactSupport (lorentzianTest η E R) := by
  have h := (lorentzian_cutoff_compact R).mul_right (f' := lorentzianFun η E)
  exact h.comp_left Complex.ofReal_zero

theorem lorentzian_test_norm_le {η : ℝ} (hη : 0 < η) (E R u : ℝ) :
    ‖lorentzianTest η E R u‖ ≤ η⁻¹ := by
  obtain ⟨h0, h1⟩ := lorentzian_cutoff_mem R u
  rw [lorentzianTest, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg h0 (lorentzian_nonneg hη E u))]
  exact (mul_le_of_le_one_left (lorentzian_nonneg hη E u) h1).trans (lorentzian_le hη E u)

theorem lorentzian_test_tendsto (η E u : ℝ) (M : ℝ) :
    Tendsto (fun n : ℕ => lorentzianTest η E (M + n) u) atTop (𝓝 (lorentzianFun η E u : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|u| - M⌉₊] with n hn
  have h1 : |u| - M ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [lorentzianTest, lorentzian_cutoff_eq_one (by linarith), one_mul]

/-- For the current--current spectral measure,
`∫ L(a) L(b) dm(a,b) = 𝒯(Im G v Im G v)`. -/
theorem lorentzian_integral (g η : ℝ) (hη : 0 < η) (l : Fin d) (E : ℝ) (m : Measure (ℝ × ℝ))
    (hm : IsCurrentMeasure (d := d) g l m) :
    ∫ p, (lorentzianFun η E p.1 : ℂ) * (lorentzianFun η E p.2 : ℂ) ∂m =
      traceVol fun ω : Disorder d =>
        imOp (resolventOp (hamiltonian g ω) (E + η * Complex.I)) * velocityOp l *
          (imOp (resolventOp (hamiltonian g ω) (E + η * Complex.I)) * velocityOp l) := by
  have hfin := hm.finite
  set M : ℝ := 2 * d + |g| with hMdef
  have hconst : ∀ n : ℕ,
      ∫ p, lorentzianTest η E (M + n) p.1 * lorentzianTest η E (M + n) p.2 ∂m =
        traceVol fun ω : Disorder d =>
          imOp (resolventOp (hamiltonian g ω) (E + η * Complex.I)) * velocityOp l *
            (imOp (resolventOp (hamiltonian g ω) (E + η * Complex.I)) * velocityOp l) := by
    intro n
    rw [hm.integral_eq _ _ (lorentzian_test_continuous hη E _) (lorentzian_test_compact η E _)
      (lorentzian_test_continuous hη E _) (lorentzian_test_compact η E _)]
    congr 1
    funext ω
    have h : filterOp (lorentzianTest η E (M + n)) (hamiltonian g ω) =
        imOp (resolventOp (hamiltonian g ω) (E + η * Complex.I)) := by
      rw [lorentzian_imOp (hamiltonian_isSelfAdjoint g ω) hη]
      refine filterOp_congr (hamiltonian_isSelfAdjoint g ω) (norm_hamiltonian_le g ω)
        fun u hu => ?_
      have h1 : |u| ≤ M + n := (abs_le.2 hu).trans (le_add_of_nonneg_right n.cast_nonneg)
      rw [lorentzianTest, lorentzian_cutoff_eq_one h1, one_mul]
    rw [h]
  have hlim : Tendsto (fun n : ℕ =>
      ∫ p, lorentzianTest η E (M + n) p.1 * lorentzianTest η E (M + n) p.2 ∂m) atTop
      (𝓝 (∫ p, (lorentzianFun η E p.1 : ℂ) * (lorentzianFun η E p.2 : ℂ) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => η⁻¹ * η⁻¹) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun p => ?_) (.of_forall fun p => ?_)
    · exact (((lorentzian_test_continuous hη E _).comp continuous_fst).mul
        ((lorentzian_test_continuous hη E _).comp continuous_snd)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (lorentzian_test_norm_le hη E _ _) (lorentzian_test_norm_le hη E _ _)
        (norm_nonneg _) (inv_nonneg.2 hη.le)
    · exact (lorentzian_test_tendsto η E p.1 M).mul (lorentzian_test_tendsto η E p.2 M)
  simp_rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The Lorentzian form of the conductivity, for `η > 0` and the current--current spectral measure `m` in the
direction `l`: `σ_{η,l}(E) = π⁻¹ ∫ L(a) L(b) dm(a,b)`, `L(u) = η/((u - E)² + η²)`. -/
theorem conductivity_lorentzian_proof (g η : ℝ) (hη : 0 < η) (l : Fin d) (E : ℝ)
    (m : Measure (ℝ × ℝ)) (hm : IsCurrentMeasure (d := d) g l m) :
    conductivity g η l E = Real.pi⁻¹ *
      ∫ p, η / ((p.1 - E) ^ 2 + η ^ 2) * (η / ((p.2 - E) ^ 2 + η ^ 2)) ∂m := by
  have hz : ((E : ℂ) + η * Complex.I).im ≠ 0 := by simpa using hη.ne'
  have hv := random_velocityOp (d := d) l
  have hG := random_im_resolventOp d g hz
  have hB := random_mul hG (random_mul hv hG)
  have hcyc : (traceVol fun ω : Disorder d =>
      velocityOp l * imOp (resolventOp (hamiltonian g ω) (E + η * Complex.I)) *
        (velocityOp l * imOp (resolventOp (hamiltonian g ω) (E + η * Complex.I)))) =
      traceVol fun ω : Disorder d =>
        imOp (resolventOp (hamiltonian g ω) (E + η * Complex.I)) * velocityOp l *
          (imOp (resolventOp (hamiltonian g ω) (E + η * Complex.I)) * velocityOp l) := by
    have h := trace_cyclic_proof _ _ hv.1 hB.1 hv.2 hB.2
    simpa only [mul_assoc] using h
  have hint := lorentzian_integral g η hη l E m hm
  have hre : ∫ p, (lorentzianFun η E p.1 : ℂ) * (lorentzianFun η E p.2 : ℂ) ∂m =
      ((∫ p, lorentzianFun η E p.1 * lorentzianFun η E p.2 ∂m : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    push_cast
    rfl
  rw [conductivity, hcyc, ← hint, hre, Complex.ofReal_re]
  rfl

end AndersonDiffusion
