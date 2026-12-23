-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Finite
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Elementary steps: scales, finite matrices, two integrals and the energy alignment

* The choice of the stage (2.1) and the scale ratios of the sweeps in Section 2.1.
* The series of Lemma 2.2 decays faster than every power of the disorder strength.
* The resolvent identity (2.10) and the bounds (2.11) for `B ↦ B (1 - ζ B)⁻¹` on Hermitian matrices,
  and the Cauchy--Schwarz bound for the step from (2.12) to (2.13).
* The two Lorentzian integrals in the proof of Proposition 3.3, the step to the limit (3.8), and the
  solution of `E + η r(E)/Im r(E) = E' + i η` of Lemma 4.3.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology Matrix
open scoped ENNReal InnerProductSpace ComplexOrder

variable {d : ℕ}

/-! ## Scales -/

/-- The choice of the stage: with `s_j = s₀ 4^{n₀ - j}`, every `η ∈ (0, s₀/3]` has
`η/s_m ∈ [1/3, 4/3]` for some `m ≥ n₀`. -/
theorem eq_2_1_schedule_proof (s₀ η : ℝ) (n₀ : ℕ) (hη : 0 < η) (hηs : η ≤ s₀ / 3) :
    ∃ m : ℕ, n₀ ≤ m ∧ η / (s₀ / 4 ^ (m - n₀)) ∈ Set.Icc (1 / 3 : ℝ) (4 / 3) := by
  have hs : 0 < s₀ := by linarith
  have hx : 0 < η / s₀ := div_pos hη hs
  have hx3 : η / s₀ ≤ 1 / 3 := by rw [div_le_iff₀ hs]; linarith
  have hex : ∃ k : ℕ, 1 / 3 ≤ 4 ^ k * (η / s₀) := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / 3 / (η / s₀)) (by norm_num : (1 : ℝ) < 4)
    exact ⟨k, ((div_lt_iff₀ hx).1 hk).le⟩
  classical
  have key : 4 ^ Nat.find hex * (η / s₀) ≤ 4 / 3 := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; linarith
    · have hlt := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at hlt
      have hsucc : (4 : ℝ) ^ Nat.find hex = 4 * 4 ^ (Nat.find hex - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [hsucc]; linarith
  refine ⟨n₀ + Nat.find hex, Nat.le_add_right _ _, ?_⟩
  have heq : η / (s₀ / 4 ^ (n₀ + Nat.find hex - n₀)) = 4 ^ Nat.find hex * (η / s₀) := by
    rw [Nat.add_sub_cancel_left, div_div_eq_mul_div]; ring
  rw [heq]
  exact ⟨Nat.find_spec hex, key⟩

/-- The scale ratios of the sweeps, for `s, η > 0`: `(s/4 + η)/(s + η) ∈ [1/4, 7/16]` if `η ≤ s/3`, and `η/(s
+ η) ∈ [1/4, 4/7]` if `η/s ∈ [1/3, 4/3]`. -/
theorem sweep_ratios_proof (s η : ℝ) (hs : 0 < s) (hη : 0 < η) :
    (η ≤ s / 3 → (s / 4 + η) / (s + η) ∈ Set.Icc (1 / 4 : ℝ) (7 / 16)) ∧
      (η / s ∈ Set.Icc (1 / 3 : ℝ) (4 / 3) → η / (s + η) ∈ Set.Icc (1 / 4 : ℝ) (4 / 7)) := by
  have hsum : 0 < s + η := add_pos hs hη
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [le_div_iff₀ hsum]; linarith
  · rw [div_le_iff₀ hsum]; linarith
  · have h1 := (le_div_iff₀ hs).1 h.1
    rw [le_div_iff₀ hsum]; linarith
  · have h2 := (div_le_iff₀ hs).1 h.2
    rw [div_le_iff₀ hsum]; linarith

/-! ## The series of Lemma 2.2 -/

/-- The stretched exponential beats every geometric sequence. -/
theorem elementary_stretched_le (c : ℝ) (hc : 0 < c) (K : ℕ) :
    ∃ A > 0, ∀ n : ℕ, (2 : ℝ) ^ n * Real.exp (-(4 : ℝ) ^ (c * (n : ℝ))) ≤ A * ((1 / 2) ^ K) ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((K + 1 : ℝ) / (2 * c))
  have hN' : (K + 1 : ℝ) ≤ 2 * c * N := by
    rw [div_le_iff₀ (by positivity)] at hN; linarith
  refine ⟨(N.factorial : ℝ), by positivity, fun n => ?_⟩
  set y : ℝ := (4 : ℝ) ^ (c * (n : ℝ)) with hy
  have hy0 : 0 < y := by positivity
  have hyN : (2 : ℝ) ^ ((K + 1) * n) ≤ y ^ N := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have h1 : y ^ N = (2 : ℝ) ^ (2 * c * N * n) := by
      rw [hy, h4, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [h1, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    exact mul_le_mul_of_nonneg_right hN' (Nat.cast_nonneg n)
  have hexp : (2 : ℝ) ^ ((K + 1) * n) / N.factorial ≤ Real.exp y :=
    (div_le_div_of_nonneg_right hyN (by positivity)).trans (Real.pow_div_factorial_le_exp y hy0.le N)
  have hpos : (0 : ℝ) < 2 ^ ((K + 1) * n) / N.factorial := by positivity
  calc (2 : ℝ) ^ n * Real.exp (-y) ≤ 2 ^ n * ((2 : ℝ) ^ ((K + 1) * n) / N.factorial)⁻¹ := by
        rw [Real.exp_neg]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hexp) (by positivity)
    _ = N.factorial * ((1 / 2) ^ K) ^ n := by
        rw [← pow_mul, one_div, inv_pow, inv_div, add_mul, one_mul, pow_add]
        field_simp

/-- For `c > 0` the tail of the series is summable and bounded by a geometric term. -/
theorem elementary_tail_le (c : ℝ) (hc : 0 < c) (K : ℕ) (hK : 1 ≤ K) :
    ∃ A > 0, ∀ n : ℕ,
      (Summable fun j : ℕ =>
        (2 : ℝ) ^ (n + 1 + j) * Real.exp (-(4 : ℝ) ^ (c * ((n : ℝ) + 1 + j)))) ∧
      ∑' j : ℕ, (2 : ℝ) ^ (n + 1 + j) * Real.exp (-(4 : ℝ) ^ (c * ((n : ℝ) + 1 + j))) ≤
        A * ((1 / 2) ^ n) ^ K := by
  obtain ⟨A, hA, hbound⟩ := elementary_stretched_le c hc K
  refine ⟨A, hA, fun n => ?_⟩
  set q : ℝ := (1 / 2) ^ K with hq
  have hq0 : 0 < q := by positivity
  have hq2 : q ≤ 1 / 2 := by
    calc q ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
      _ = 1 / 2 := pow_one _
  have hterm : ∀ j : ℕ, (2 : ℝ) ^ (n + 1 + j) * Real.exp (-(4 : ℝ) ^ (c * ((n : ℝ) + 1 + j))) ≤
      A * q ^ (n + 1) * q ^ j := fun j => by
    have h := hbound (n + 1 + j)
    push_cast at h
    rwa [pow_add q, ← mul_assoc] at h
  have hgeo : HasSum (fun j : ℕ => A * q ^ (n + 1) * q ^ j) (A * q ^ (n + 1) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0.le (by linarith)).mul_left _
  have hsum : Summable fun j : ℕ =>
      (2 : ℝ) ^ (n + 1 + j) * Real.exp (-(4 : ℝ) ^ (c * ((n : ℝ) + 1 + j))) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hterm hgeo.summable
  refine ⟨hsum, (hsum.tsum_le_tsum hterm hgeo.summable).trans ?_⟩
  rw [hgeo.tsum_eq]
  have h1 : q * (1 - q)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith
  have h2 : ((1 / 2 : ℝ) ^ n) ^ K = q ^ n := by rw [hq, ← pow_mul, ← pow_mul, mul_comm]
  rw [h2]
  calc A * q ^ (n + 1) * (1 - q)⁻¹ = A * q ^ n * (q * (1 - q)⁻¹) := by ring
    _ ≤ A * q ^ n * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = A * q ^ n := mul_one _

/-- For `c, c₁ > 0` the bound `C ∑_{j > n₀} 2^j exp(-4^{cj})`, `4^{n₀} ≥ c₁/g²`, decays faster than every
power of `g` as `g → 0⁺`. -/
theorem lemma_2_2_series_decay_proof (C c c₁ : ℝ) (hc : 0 < c) (hc₁ : 0 < c₁) (p : ℕ)
    (n₀ : ℝ → ℕ) (hn : ∀ g, 0 < g → g < 1 → c₁ / g ^ 2 ≤ 4 ^ n₀ g) :
    (∀ n : ℕ, Summable fun j : ℕ =>
        (2 : ℝ) ^ (n + 1 + j) * Real.exp (-(4 : ℝ) ^ (c * (n + 1 + j)))) ∧
      Tendsto (fun g : ℝ => (g ^ p)⁻¹ * (C * ∑' j : ℕ,
        (2 : ℝ) ^ (n₀ g + 1 + j) * Real.exp (-(4 : ℝ) ^ (c * (n₀ g + 1 + j))))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A, hA, htail⟩ := elementary_tail_le c hc (p + 1) (Nat.le_add_left 1 p)
  refine ⟨fun n => (htail n).1, ?_⟩
  have hsq : 0 < √c₁ := Real.sqrt_pos.2 hc₁
  have hlim : Tendsto (fun g : ℝ => |C| * A * ((√c₁)⁻¹) ^ (p + 1) * g) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun g : ℝ => |C| * A * ((√c₁)⁻¹) ^ (p + 1) * g) (𝓝 0)
        (𝓝 (|C| * A * ((√c₁)⁻¹) ^ (p + 1) * 0)) := tendsto_id.const_mul _
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with g hg
  have hg0 : 0 < g := hg.1
  obtain ⟨-, hS⟩ := htail (n₀ g)
  set S := ∑' j : ℕ, (2 : ℝ) ^ (n₀ g + 1 + j) * Real.exp (-(4 : ℝ) ^ (c * ((n₀ g : ℝ) + 1 + j)))
    with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun j => by positivity
  have hhalf : (1 / 2 : ℝ) ^ n₀ g ≤ g * (√c₁)⁻¹ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h4 : ((1 / 2 : ℝ) ^ n₀ g) ^ 2 = ((4 : ℝ) ^ n₀ g)⁻¹ := by
      rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]; norm_num
    rw [h4, mul_pow, inv_pow, Real.sq_sqrt hc₁.le]
    calc ((4 : ℝ) ^ n₀ g)⁻¹ ≤ (c₁ / g ^ 2)⁻¹ := inv_anti₀ (by positivity) (hn g hg0 hg.2)
      _ = g ^ 2 * c₁⁻¹ := by rw [inv_div, div_eq_mul_inv]
  rw [norm_mul, norm_mul, norm_inv, norm_pow, Real.norm_of_nonneg hg0.le, Real.norm_of_nonneg hS0,
    Real.norm_eq_abs]
  calc (g ^ p)⁻¹ * (|C| * S) ≤ (g ^ p)⁻¹ * (|C| * (A * (g * (√c₁)⁻¹) ^ (p + 1))) := by
        gcongr
        exact hS.trans (by gcongr)
    _ = |C| * A * ((√c₁)⁻¹) ^ (p + 1) * g := by
        rw [mul_pow, pow_succ g]; field_simp

/-! ## The matrix function `B (1 - ζ B)⁻¹` -/

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The lower bound `Im ζ ‖v‖ ≤ |ζ| ‖(1 - ζ T) v‖` for a symmetric operator `T`. -/
theorem elementary_lower_bound (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (ζ : ℂ) (v : E) :
    ζ.im * ‖v‖ ≤ ‖ζ‖ * ‖v - ζ • T v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hreal : (⟪v, T v⟫_ℂ).im = 0 := by
    rw [← Complex.conj_eq_iff_im, inner_conj_symm]; exact hT v v
  have him : (⟪ζ • v, v - ζ • T v⟫_ℂ).im = -(ζ.im * ‖v‖ ^ 2) := by
    rw [inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      hreal, ← Complex.ofReal_pow, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hle : ζ.im * ‖v‖ ^ 2 ≤ ‖ζ‖ * ‖v‖ * ‖v - ζ • T v‖ := by
    calc ζ.im * ‖v‖ ^ 2 = -(⟪ζ • v, v - ζ • T v⟫_ℂ).im := by rw [him, neg_neg]
      _ ≤ ‖⟪ζ • v, v - ζ • T v⟫_ℂ‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
      _ ≤ ‖ζ • v‖ * ‖v - ζ • T v‖ := norm_inner_le_norm _ _
      _ = ‖ζ‖ * ‖v‖ * ‖v - ζ • T v‖ := by rw [norm_smul]
  have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith

/-- The lower bound `Im ζ ‖T v‖ ≤ ‖(1 - ζ T) v‖` for a symmetric operator `T`. -/
theorem elementary_lower_bound_image (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) (ζ : ℂ) (v : E) :
    ζ.im * ‖T v‖ ≤ ‖v - ζ • T v‖ := by
  rcases eq_or_ne (T v) 0 with h0 | h0
  · simp [h0]
  have hreal : (⟪T v, v⟫_ℂ).im = 0 := by
    rw [← Complex.conj_eq_iff_im, inner_conj_symm]; exact (hT v v).symm
  have him : (⟪T v, v - ζ • T v⟫_ℂ).im = -(ζ.im * ‖T v‖ ^ 2) := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.sub_im, Complex.mul_im, hreal, ← Complex.ofReal_pow,
      Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hle : ζ.im * ‖T v‖ ^ 2 ≤ ‖T v‖ * ‖v - ζ • T v‖ := by
    calc ζ.im * ‖T v‖ ^ 2 = -(⟪T v, v - ζ • T v⟫_ℂ).im := by rw [him, neg_neg]
      _ ≤ ‖⟪T v, v - ζ • T v⟫_ℂ‖ := (neg_le_abs _).trans (Complex.abs_im_le_norm _)
      _ ≤ ‖T v‖ * ‖v - ζ • T v‖ := norm_inner_le_norm _ _
  have hpos : 0 < ‖T v‖ := norm_pos_iff.2 h0
  nlinarith

end Operator

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The linear operator of a Hermitian matrix is symmetric. -/
theorem elementary_isSymmetric (B : Matrix n n ℂ) (hB : B.IsHermitian) :
    (toEuclideanLin B).IsSymmetric := isSymmetric_toEuclideanLin_iff.2 hB

theorem elementary_sub_apply (ζ : ℂ) (B : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    toEuclideanCLM (n := n) (𝕜 := ℂ) (1 - ζ • B) v = v - ζ • toEuclideanLin B v := by
  rw [map_sub, map_one, map_smul]; rfl

/-- `1 - ζ B` is invertible for Hermitian `B` and `Im ζ > 0`. -/
theorem elementary_isUnit (ζ : ℂ) (hζ : 0 < ζ.im) (B : Matrix n n ℂ) (hB : B.IsHermitian) :
    IsUnit (1 - ζ • B) := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w hvw
  have h0 : toEuclideanCLM (n := n) (𝕜 := ℂ) (1 - ζ • B) (WithLp.toLp 2 (v - w)) = 0 := by
    rw [toEuclideanCLM_toLp, mulVec_sub]
    rw [hvw, sub_self]; rfl
  have h1 := elementary_lower_bound _ (elementary_isSymmetric B hB) ζ (WithLp.toLp 2 (v - w))
  rw [← elementary_sub_apply, h0, norm_zero, mul_zero] at h1
  have h2 : ‖(WithLp.toLp 2 (v - w) : EuclideanSpace ℂ n)‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h1 hζ) (norm_nonneg _)
  have h3 : v - w = 0 := congrArg WithLp.ofLp (norm_eq_zero.1 h2)
  exact sub_eq_zero.1 h3

/-- For a Hermitian `B` and `Im ζ > 0` the vector `(1 - ζ B)⁻¹ x` solves `(1 - ζ B) v = x`. -/
theorem elementary_solve (ζ : ℂ) (hζ : 0 < ζ.im) (B : Matrix n n ℂ) (hB : B.IsHermitian)
    (x : EuclideanSpace ℂ n) :
    toEuclideanCLM (n := n) (𝕜 := ℂ) (1 - ζ • B)⁻¹ x -
      ζ • toEuclideanLin B (toEuclideanCLM (n := n) (𝕜 := ℂ) (1 - ζ • B)⁻¹ x) = x := by
  have hdet := (isUnit_iff_isUnit_det _).1 (elementary_isUnit ζ hζ B hB)
  rw [← elementary_sub_apply, ← mul_apply_eq_comp, ← map_mul, mul_nonsing_inv _ hdet,
    map_one, one_apply_eq_self]

open scoped Matrix.Norms.L2Operator in
/-- The operator norm bound `‖(1 - ζ B)⁻¹‖ ≤ |ζ|/Im ζ`, for a Hermitian `B` and `Im ζ > 0`. -/
theorem elementary_norm_inv_le (ζ : ℂ) (hζ : 0 < ζ.im) (B : Matrix n n ℂ) (hB : B.IsHermitian) :
    ‖(1 - ζ • B)⁻¹‖ ≤ ‖ζ‖ / ζ.im := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h := elementary_lower_bound _ (elementary_isSymmetric B hB) ζ
    (toEuclideanCLM (n := n) (𝕜 := ℂ) (1 - ζ • B)⁻¹ x)
  rw [elementary_solve ζ hζ B hB x] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hζ]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- The operator norm bound `‖B (1 - ζ B)⁻¹‖ ≤ 1/Im ζ`, for a Hermitian `B` and `Im ζ > 0`. -/
theorem elementary_norm_cayley_le (ζ : ℂ) (hζ : 0 < ζ.im) (B : Matrix n n ℂ)
    (hB : B.IsHermitian) : ‖cayley ζ B‖ ≤ 1 / ζ.im := by
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h := elementary_lower_bound_image _ (elementary_isSymmetric B hB) ζ
    (toEuclideanCLM (n := n) (𝕜 := ℂ) (1 - ζ • B)⁻¹ x)
  rw [elementary_solve ζ hζ B hB x] at h
  have heq : toEuclideanCLM (n := n) (𝕜 := ℂ) (cayley ζ B) x =
      toEuclideanLin B (toEuclideanCLM (n := n) (𝕜 := ℂ) (1 - ζ • B)⁻¹ x) := by
    rw [cayley, map_mul]; rfl
  rw [heq, div_mul_eq_mul_div, one_mul, le_div_iff₀ hζ]
  linarith

end Matrices

/-- The resolvent identity, for Hermitian `B`, `C` and `Im ζ > 0`: `f_ζ(B) - f_ζ(C) = (1 - ζB)⁻¹ (B - C) (1 -
ζC)⁻¹`. -/
theorem eq_2_10_proof {n : Type*} [Fintype n] [DecidableEq n] (ζ : ℂ) (hζ : 0 < ζ.im)
    (B C : Matrix n n ℂ) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    cayley ζ B - cayley ζ C = (1 - ζ • B)⁻¹ * (B - C) * (1 - ζ • C)⁻¹ := by
  have hBdet := (isUnit_iff_isUnit_det _).1 (elementary_isUnit ζ hζ B hB)
  have hCdet := (isUnit_iff_isUnit_det _).1 (elementary_isUnit ζ hζ C hC)
  have h1 : B * (1 - ζ • B)⁻¹ = (1 - ζ • B)⁻¹ * B := by
    have hcomm : (1 - ζ • B) * B = B * (1 - ζ • B) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    calc B * (1 - ζ • B)⁻¹
        = (1 - ζ • B)⁻¹ * ((1 - ζ • B) * B) * (1 - ζ • B)⁻¹ := by
          rw [← mul_assoc, nonsing_inv_mul _ hBdet, one_mul]
      _ = (1 - ζ • B)⁻¹ * B := by
          rw [hcomm, mul_assoc, mul_assoc, mul_nonsing_inv _ hBdet, mul_one]
  have h2 : B - C = B * (1 - ζ • C) - (1 - ζ • B) * C := by
    rw [mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]; abel
  rw [cayley, cayley, h1, h2, mul_sub, sub_mul]
  congr 1
  · rw [mul_assoc, mul_assoc, mul_nonsing_inv _ hCdet, mul_one]
  · rw [← mul_assoc, nonsing_inv_mul _ hBdet, one_mul]

section Matrices

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem elementary_hsSq_nonneg (M : Matrix n n ℂ) : 0 ≤ hsSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

omit [DecidableEq n] in
theorem elementary_hsSq_conjTranspose (M : Matrix n n ℂ) : hsSq Mᴴ = hsSq M := by
  rw [hsSq, hsSq, Finset.sum_comm]
  simp [conjTranspose_apply]

open scoped Matrix.Norms.L2Operator in
/-- `‖X M‖²_HS ≤ ‖X‖² ‖M‖²_HS`. -/
theorem elementary_hsSq_mul_le (X M : Matrix n n ℂ) : hsSq (X * M) ≤ ‖X‖ ^ 2 * hsSq M := by
  have hcol : ∀ N : Matrix n n ℂ, hsSq N =
      ∑ j, ‖(WithLp.toLp 2 (fun i => N i j) : EuclideanSpace ℂ n)‖ ^ 2 := fun N => by
    rw [hsSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
  rw [hcol, hcol, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact l2_opNorm_mulVec X (WithLp.toLp 2 fun i => M i j)

open scoped Matrix.Norms.L2Operator in
/-- `‖M Y‖²_HS ≤ ‖Y‖² ‖M‖²_HS`. -/
theorem elementary_hsSq_mul_le' (M Y : Matrix n n ℂ) : hsSq (M * Y) ≤ ‖Y‖ ^ 2 * hsSq M := by
  rw [← elementary_hsSq_conjTranspose, conjTranspose_mul, ← l2_opNorm_conjTranspose Y,
    ← elementary_hsSq_conjTranspose M]
  exact elementary_hsSq_mul_le _ _

open scoped Matrix.Norms.L2Operator in
/-- `‖M‖²_HS ≤ ‖M‖² rank M`. -/
theorem elementary_hsSq_le_rank (M : Matrix n n ℂ) : hsSq M ≤ ‖M‖ ^ 2 * M.rank := by
  have hA : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  have htr : (hsSq M : ℂ) = ((∑ i, hA.eigenvalues i : ℝ) : ℂ) := by
    have h := hA.trace_eq_sum_eigenvalues
    rw [Complex.ofReal_sum]
    refine Eq.trans ?_ h
    rw [hsSq, Finset.sum_comm, trace]
    simp only [diag_apply, mul_apply, conjTranspose_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hsum : hsSq M = ∑ i, hA.eigenvalues i := Complex.ofReal_injective htr
  have heig : ∀ i, hA.eigenvalues i ≤ ‖M‖ ^ 2 := fun i => by
    have h1 := l2_opNorm_mulVec (Mᴴ * M) (hA.eigenvectorBasis i)
    have h2 : (EuclideanSpace.equiv n ℂ).symm ((Mᴴ * M) *ᵥ ⇑(hA.eigenvectorBasis i)) =
        hA.eigenvalues i • hA.eigenvectorBasis i := by
      rw [hA.mulVec_eigenvectorBasis i]; rfl
    rw [h2, norm_smul, (hA.eigenvectorBasis.orthonormal.1 i), mul_one, mul_one,
      l2_opNorm_conjTranspose_mul_self, ← sq] at h1
    exact (le_abs_self _).trans h1
  have hrank : M.rank = (Finset.univ.filter fun i => hA.eigenvalues i ≠ 0).card := by
    rw [← rank_conjTranspose_mul_self M, hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [hsum, ← Finset.sum_filter_ne_zero, hrank]
  calc ∑ i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0), hA.eigenvalues i
      ≤ ∑ _i ∈ Finset.univ.filter (fun i => hA.eigenvalues i ≠ 0), ‖M‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => heig i
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Matrices

open scoped Matrix.Norms.L2Operator in
/-- The Hilbert--Schmidt and rank bounds for the differences of `f_ζ`, with explicit constants, for Hermitian
matrices and `Im ζ > 0`. -/
theorem eq_2_11_proof {n : Type*} [Fintype n] [DecidableEq n] (ζ : ℂ) (hζ : 0 < ζ.im)
    (B C : Matrix n n ℂ) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    hsSq (cayley ζ B - cayley ζ C) ≤ (‖ζ‖ / ζ.im) ^ 4 * hsSq (B - C) ∧
      hsSq (cayley ζ B - cayley ζ C) ≤ (2 / ζ.im) ^ 2 * (B - C).rank := by
  have hid := eq_2_10_proof ζ hζ B C hB hC
  constructor
  · rw [hid]
    calc hsSq ((1 - ζ • B)⁻¹ * (B - C) * (1 - ζ • C)⁻¹)
        ≤ ‖(1 - ζ • C)⁻¹‖ ^ 2 * hsSq ((1 - ζ • B)⁻¹ * (B - C)) := elementary_hsSq_mul_le' _ _
      _ ≤ ‖(1 - ζ • C)⁻¹‖ ^ 2 * (‖(1 - ζ • B)⁻¹‖ ^ 2 * hsSq (B - C)) :=
          mul_le_mul_of_nonneg_left (elementary_hsSq_mul_le _ _) (by positivity)
      _ ≤ (‖ζ‖ / ζ.im) ^ 2 * ((‖ζ‖ / ζ.im) ^ 2 * hsSq (B - C)) := by
          have h0 := elementary_hsSq_nonneg (B - C)
          gcongr
          · exact elementary_norm_inv_le ζ hζ C hC
          · exact elementary_norm_inv_le ζ hζ B hB
      _ = (‖ζ‖ / ζ.im) ^ 4 * hsSq (B - C) := by ring
  · have hrank : (cayley ζ B - cayley ζ C).rank ≤ (B - C).rank := by
      rw [hid]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    have hnorm : ‖cayley ζ B - cayley ζ C‖ ≤ 2 / ζ.im := by
      calc ‖cayley ζ B - cayley ζ C‖ ≤ ‖cayley ζ B‖ + ‖cayley ζ C‖ := norm_sub_le _ _
        _ ≤ 1 / ζ.im + 1 / ζ.im := add_le_add (elementary_norm_cayley_le ζ hζ B hB)
            (elementary_norm_cayley_le ζ hζ C hC)
        _ = 2 / ζ.im := by ring
    refine (elementary_hsSq_le_rank _).trans ?_
    gcongr

/-- The Cauchy--Schwarz bound for the squared entries of two matrices. -/
theorem eq_2_13_step_proof {m n : Type*} [Fintype m] [Fintype n] (M K : Matrix m n ℂ) :
    ∑ i, ∑ j, |‖M i j‖ ^ 2 - ‖K i j‖ ^ 2| ≤ √(hsSq (M - K)) * (√(hsSq M) + √(hsSq K)) := by
  have hprod : ∀ N : Matrix m n ℂ, hsSq N = ∑ x : m × n, ‖N x.1 x.2‖ ^ 2 := fun N =>
    (Fintype.sum_prod_type fun x : m × n => ‖N x.1 x.2‖ ^ 2).symm
  have hpoint : ∀ x : m × n, |‖M x.1 x.2‖ ^ 2 - ‖K x.1 x.2‖ ^ 2| ≤
      ‖(M - K) x.1 x.2‖ * ‖M x.1 x.2‖ + ‖(M - K) x.1 x.2‖ * ‖K x.1 x.2‖ := fun x => by
    have h1 : |‖M x.1 x.2‖ - ‖K x.1 x.2‖| ≤ ‖(M - K) x.1 x.2‖ := by
      rw [Matrix.sub_apply]; exact abs_norm_sub_norm_le _ _
    have h2 : 0 ≤ ‖M x.1 x.2‖ + ‖K x.1 x.2‖ := by positivity
    calc |‖M x.1 x.2‖ ^ 2 - ‖K x.1 x.2‖ ^ 2|
        = |‖M x.1 x.2‖ - ‖K x.1 x.2‖| * (‖M x.1 x.2‖ + ‖K x.1 x.2‖) := by
          rw [sq_sub_sq, abs_mul, abs_of_nonneg h2, mul_comm]
      _ ≤ ‖(M - K) x.1 x.2‖ * (‖M x.1 x.2‖ + ‖K x.1 x.2‖) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := mul_add _ _ _
  have hcs : ∀ N : Matrix m n ℂ, ∑ x : m × n, ‖(M - K) x.1 x.2‖ * ‖N x.1 x.2‖ ≤
      √(hsSq (M - K)) * √(hsSq N) := fun N => by
    rw [hprod, hprod]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  calc ∑ i, ∑ j, |‖M i j‖ ^ 2 - ‖K i j‖ ^ 2|
      = ∑ x : m × n, |‖M x.1 x.2‖ ^ 2 - ‖K x.1 x.2‖ ^ 2| :=
        (Fintype.sum_prod_type fun x : m × n => |‖M x.1 x.2‖ ^ 2 - ‖K x.1 x.2‖ ^ 2|).symm
    _ ≤ ∑ x : m × n, (‖(M - K) x.1 x.2‖ * ‖M x.1 x.2‖ + ‖(M - K) x.1 x.2‖ * ‖K x.1 x.2‖) :=
        Finset.sum_le_sum fun x _ => hpoint x
    _ ≤ √(hsSq (M - K)) * √(hsSq M) + √(hsSq (M - K)) * √(hsSq K) := by
        rw [Finset.sum_add_distrib]; exact add_le_add (hcs M) (hcs K)
    _ = _ := (mul_add _ _ _).symm

/-! ## The Lorentzian integrals and the normalized eigenvalue -/

/-- The two Lorentzian integrals `∫ (x² + γ²)⁻² dx` and `∫ |x| (x² + γ²)⁻² dx`. -/
theorem prop_3_3_lorentzian_proof (γ : ℝ) (hγ : 0 < γ) :
    ∫ x : ℝ, ((x ^ 2 + γ ^ 2) ^ 2)⁻¹ = Real.pi / (2 * γ ^ 3) ∧
      ∫ x : ℝ, |x| * ((x ^ 2 + γ ^ 2) ^ 2)⁻¹ = (γ ^ 2)⁻¹ := by
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + γ ^ 2 := fun x => by positivity
  have hquad : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y ^ 2 + γ ^ 2) (2 * x) x := fun x => by
    simpa using (hasDerivAt_pow 2 x).add_const (γ ^ 2)
  have htop : Tendsto (fun y : ℝ => y ^ 2 + γ ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  constructor
  · have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt
        (fun y : ℝ => y / (y ^ 2 + γ ^ 2) * (2 * γ ^ 2)⁻¹ + Real.arctan (y / γ) * (2 * γ ^ 3)⁻¹)
        ((x ^ 2 + γ ^ 2) ^ 2)⁻¹ x := fun x _ => by
      have h1 := ((hasDerivAt_id x).div (hquad x) (hpos x).ne').mul_const (2 * γ ^ 2)⁻¹
      have h2 := (((hasDerivAt_id x).div_const γ).arctan).mul_const (2 * γ ^ 3)⁻¹
      refine (h1.add h2).congr_deriv ?_
      have h3 : 1 + (x / γ) ^ 2 = (x ^ 2 + γ ^ 2) / γ ^ 2 := by field_simp; ring
      have h4 := (hpos x).ne'
      simp only [id]
      rw [h3]
      field_simp
      ring
    have hlim1 : Tendsto (fun y : ℝ => y / (y ^ 2 + γ ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
        exact div_nonneg hy (hpos y).le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        rw [div_le_iff₀ (hpos y), inv_mul_eq_div, le_div_iff₀ hy]
        nlinarith [sq_nonneg γ]
    have hlim2 : Tendsto (fun y : ℝ => Real.arctan (y / γ)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.atTop_div_const hγ)
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun x _ => by positivity)
      ((hlim1.mul_const _).add (hlim2.mul_const _))
    have habs := integral_comp_abs (f := fun x : ℝ => ((x ^ 2 + γ ^ 2) ^ 2)⁻¹)
    simp only [sq_abs] at habs
    rw [habs, hint]
    simp only [zero_div, Real.arctan_zero, zero_mul, add_zero, zero_add, sub_zero]
    field_simp
  · have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun y : ℝ => -(2⁻¹ * (y ^ 2 + γ ^ 2)⁻¹))
        (x * ((x ^ 2 + γ ^ 2) ^ 2)⁻¹) x := fun x _ => by
      refine (((hquad x).inv (hpos x).ne').const_mul 2⁻¹).neg.congr_deriv ?_
      have h4 := (hpos x).ne'
      field_simp
    have hlim : Tendsto (fun y : ℝ => -(2⁻¹ * (y ^ 2 + γ ^ 2)⁻¹)) atTop (𝓝 (-(2⁻¹ * 0))) :=
      ((tendsto_inv_atTop_zero.comp htop).const_mul _).neg
    have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
      (fun x hx => mul_nonneg (le_of_lt hx) (by positivity)) hlim
    have habs := integral_comp_abs (f := fun x : ℝ => x * ((x ^ 2 + γ ^ 2) ^ 2)⁻¹)
    simp only [sq_abs] at habs
    rw [habs, hint]
    have hγ' := hγ.ne'
    field_simp
    ring

/-- If `τ → 0⁺` and `(1 - f)/τ → D` with `D ≥ 0`, then `1 - m_τ → 1/(1 + D)`. -/
theorem eq_3_8_step_proof {ι : Type*} {u : Filter ι} (τ f : ι → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hτpos : ∀ᶠ i in u, 0 < τ i) (hτ : Tendsto τ u (𝓝 0))
    (hf : Tendsto (fun i => (1 - f i) / τ i) u (𝓝 D)) :
    Tendsto (fun i => 1 - mTau (τ i) (f i)) u (𝓝 (1 / (1 + D))) := by
  have hne : 1 + (1 - 0) * D ≠ 0 := by positivity
  have hmain : Tendsto (fun i => 1 - (1 - f i) / τ i / (1 + (1 - τ i) * ((1 - f i) / τ i))) u
      (𝓝 (1 - D / (1 + (1 - 0) * D))) :=
    (hf.div (((hτ.const_sub 1).mul hf).const_add 1) hne).const_sub 1
  have hval : 1 - D / (1 + (1 - 0) * D) = 1 / (1 + D) := by
    have h1 : 1 + D ≠ 0 := by positivity
    rw [sub_zero, one_mul]; field_simp; ring
  rw [hval] at hmain
  refine hmain.congr' ?_
  filter_upwards [hτpos] with i hi
  have h2 : τ i + (1 - τ i) * (1 - f i) = τ i * (1 + (1 - τ i) * ((1 - f i) / τ i)) := by
    field_simp
  rw [mTau, h2, div_div]

/-! ## The energy alignment -/

/-- The exact complex-energy alignment, for a boundary function `r` that is `C¹` with
positive imaginary part on a neighbourhood of the closure of `U`. -/
theorem lemma_4_3_proof (r : ℝ → ℂ) (K U O : Set ℝ) (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U)
    (hUc : IsCompact (closure U)) (hO : IsOpen O) (hUO : closure U ⊆ O)
    (hr : ContDiffOn ℝ 1 r O) (hpos : ∀ E ∈ O, 0 < (r E).im) :
    ∃ ηs > 0, ∃ C > 0, ∃ c > 0, ∀ η, 0 < η → η ≤ ηs → ∀ E' ∈ K,
      (∃! E, E ∈ U ∧ E + η * ((r E).re / (r E).im) = E') ∧
        ∀ E ∈ U, E + η * ((r E).re / (r E).im) = E' →
          (E : ℂ) + (η / (r E).im : ℝ) * r E = E' + η * Complex.I ∧ |E - E'| ≤ C * η ∧
            ∀ g : ℝ, η ≤ c * g ^ 2 → η / (r E).im ∈ Set.Ioc (0 : ℝ) (g ^ 2 / 9) := by
  set φ : ℝ → ℝ := fun E => (r E).re / (r E).im with hφ
  have hre : ContDiffOn ℝ 1 (fun E => (r E).re) O := Complex.reCLM.contDiff.comp_contDiffOn hr
  have him : ContDiffOn ℝ 1 (fun E => (r E).im) O := Complex.imCLM.contDiff.comp_contDiffOn hr
  have hφC : ContDiffOn ℝ 1 φ O := hre.div him fun E hE => (hpos E hE).ne'
  obtain ⟨C₀, hC₀⟩ := hUc.exists_bound_of_continuousOn (hφC.continuousOn.mono hUO)
  obtain ⟨p₀, hp₀, hp⟩ := hUc.exists_forall_le' (him.continuousOn.mono hUO)
    (fun E hE => hpos E (hUO hE))
  have hlip : LocallyLipschitzOn (closure U) φ := fun E hE => by
    obtain ⟨L, t, ht, hL⟩ :=
      (hφC.contDiffAt (hO.mem_nhds (hUO hE))).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  obtain ⟨L, hL⟩ := hlip.exists_lipschitzOnWith_of_compact hUc
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set C : ℝ := max C₀ 1 with hC
  have hCpos : 0 < C := lt_max_of_lt_right one_pos
  have hφle : ∀ E ∈ closure U, |φ E| ≤ C := fun E hE => (hC₀ E hE).trans (le_max_left _ _)
  have hL1 : (0 : ℝ) < L + 1 := by positivity
  refine ⟨min (δ / C) (1 / (2 * (L + 1))), by positivity, C, hCpos, p₀ / 9, by positivity,
    fun η hη hηs E' hE' => ?_⟩
  have hηδ : C * η ≤ δ := by
    have h := (le_div_iff₀ hCpos).1 (hηs.trans (min_le_left _ _)); linarith
  have hηL : η * L < 1 := by
    have h := (le_div_iff₀ (by positivity)).1 (hηs.trans (min_le_right _ _))
    nlinarith
  have hball : ∀ E, |E - E'| ≤ C * η → E ∈ U := fun E hE =>
    hδU (Metric.mem_cthickening_of_dist_le E E' δ K hE' ((Real.dist_eq E E').trans_le
      (hE.trans hηδ)))
  have hsub : Set.Icc (E' - C * η) (E' + C * η) ⊆ U := fun E hE =>
    hball E (abs_le.2 ⟨by linarith [hE.1], by linarith [hE.2]⟩)
  have hCη : 0 < C * η := by positivity
  have hcont : ContinuousOn (fun E => E + η * φ E) (Set.Icc (E' - C * η) (E' + C * η)) :=
    continuousOn_id.add (continuousOn_const.mul
      (hφC.continuousOn.mono ((hsub.trans subset_closure).trans hUO)))
  have hleft : (E' - C * η) + η * φ (E' - C * η) ≤ E' := by
    have h := (abs_le.1 (hφle _ (subset_closure (hsub (Set.left_mem_Icc.2 (by linarith)))))).2
    nlinarith
  have hright : E' ≤ (E' + C * η) + η * φ (E' + C * η) := by
    have h := (abs_le.1 (hφle _ (subset_closure (hsub (Set.right_mem_Icc.2 (by linarith)))))).1
    nlinarith
  obtain ⟨E₀, hE₀mem, hE₀⟩ := intermediate_value_Icc (by linarith) hcont ⟨hleft, hright⟩
  refine ⟨⟨E₀, ⟨hsub hE₀mem, hE₀⟩, fun E₁ hE₁ => ?_⟩, fun E hEU hE => ⟨?_, ?_, fun g hg => ?_⟩⟩
  · obtain ⟨hE₁U, hE₁⟩ := hE₁
    have h1 : |φ E₁ - φ E₀| ≤ L * |E₁ - E₀| := by
      simpa [Real.dist_eq] using
        hL.dist_le_mul E₁ (subset_closure hE₁U) E₀ (subset_closure (hsub hE₀mem))
    have h2 : E₁ - E₀ = -(η * (φ E₁ - φ E₀)) := by
      simp only at hE₀
      change E₁ + η * φ E₁ = E' at hE₁
      linarith
    have h3 : |E₁ - E₀| ≤ η * L * |E₁ - E₀| := by
      calc |E₁ - E₀| = η * |φ E₁ - φ E₀| := by
            rw [h2, abs_neg, abs_mul, abs_of_pos hη]
        _ ≤ η * (L * |E₁ - E₀|) := mul_le_mul_of_nonneg_left h1 hη.le
        _ = η * L * |E₁ - E₀| := (mul_assoc _ _ _).symm
    have h4 : |E₁ - E₀| = 0 := by
      by_contra hne
      have hp' : 0 < |E₁ - E₀| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      nlinarith
    exact sub_eq_zero.1 (abs_eq_zero.1 h4)
  · have hne : (r E).im ≠ 0 := (hpos E (hUO (subset_closure hEU))).ne'
    refine Complex.ext ?_ ?_
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      rw [← hE]; field_simp; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      field_simp; ring
  · have h1 : E - E' = -(η * φ E) := by rw [← hE]; simp only [hφ]; ring
    rw [h1, abs_neg, abs_mul, abs_of_pos hη, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hφle E (subset_closure hEU)) hη.le
  · have hrpos : 0 < (r E).im := hpos E (hUO (subset_closure hEU))
    refine ⟨div_pos hη hrpos, ?_⟩
    rw [div_le_iff₀ hrpos]
    have h1 : p₀ ≤ (r E).im := hp E (subset_closure hEU)
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg g)]

end AndersonDiffusion
