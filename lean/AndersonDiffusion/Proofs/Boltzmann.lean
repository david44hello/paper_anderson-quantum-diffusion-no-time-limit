-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Finite
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Instances.Matrix

/-!
# The telescoped Boltzmann generator and the algebra of the local recovery

* Section 3: the normalization of the symbol `F̂₀` of (3.1) on the momentum grid, and the affine
  recursion of nonnegative forms with multiplicative errors, for Lemma 3.2(1).
* Lemma 3.2(2) and (3): the kernel `Q = ∑_{r ≥ 1} τ (1 - τ)^{r-1} F₀^r`, its resolvent identity
  `Q = τ F₀ + (1 - τ) F₀ Q`, the inversion of the reference form and the eigenvalues `m_τ`.
* The row identity (3.9) of the Ward Laplacian.
* Section 5: the matrix identities for the local recovery and for the change of damping, and the
  comparison of Hilbert--Schmidt norms under `-D ≤ B ≤ D`.
-/

@[expose] public section

namespace AndersonDiffusion

open Filter Topology Matrix
open scoped ENNReal InnerProductSpace ComplexOrder

variable {d : ℕ}

/-! ## The symbol on the momentum grid -/

theorem boltzmann_gridDispersion_neg {L : ℕ} [NeZero L] (n : Fin d → ZMod L) :
    gridDispersion (-n) = gridDispersion n := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  unfold gridDispersion
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.neg_apply, ZMod.neg_val]
  split_ifs with h
  · simp [h]
  · have h2 : 2 * Real.pi * (((L - (n j).val : ℕ) : ℝ)) / L =
        2 * Real.pi - 2 * Real.pi * ((n j).val : ℝ) / L := by
      rw [Nat.cast_sub (ZMod.val_lt _).le]
      field_simp
    rw [h2, Real.cos_two_pi_sub]

theorem boltzmann_gridPropagator_neg {L : ℕ} [NeZero L] (E t₀ : ℝ) (r : ℂ) (n : Fin d → ZMod L) :
    gridPropagator E t₀ r (-n) = gridPropagator E t₀ r n := by
  unfold gridPropagator
  rw [boltzmann_gridDispersion_neg]

/-- The Ward identity `Im R = t₀ (Im r) |R|²` of the free propagator. -/
theorem boltzmann_gridPropagator_im {L : ℕ} (E t₀ : ℝ) (r : ℂ) (n : Fin d → ZMod L) :
    (gridPropagator E t₀ r n).im = t₀ * r.im * ‖gridPropagator E t₀ r n‖ ^ 2 := by
  unfold gridPropagator
  rw [Complex.inv_im, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq]
  simp [div_eq_mul_inv]

/-- The normalization `(t₀/N) ∑_q |R(q)|² = 1` at a fixed point `r` with `Im r > 0`. -/
theorem boltzmann_sum_sq {L : ℕ} [NeZero L] (E t₀ : ℝ) (r : ℂ) (hr : 0 < r.im)
    (hfix : r = (∑ q : Fin d → ZMod L, gridPropagator E t₀ r q) / (L : ℂ) ^ d) :
    t₀ / (L : ℝ) ^ d * ∑ q : Fin d → ZMod L, ‖gridPropagator E t₀ r q‖ ^ 2 = 1 := by
  have h1 := congrArg Complex.im hfix
  have hcast : ((L : ℂ) ^ d) = (((L : ℝ) ^ d : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.div_ofReal_im, Complex.im_sum] at h1
  simp_rw [boltzmann_gridPropagator_im] at h1
  rw [← Finset.mul_sum] at h1
  refine mul_left_cancel₀ hr.ne' ?_
  rw [mul_one]
  conv_rhs => rw [h1]
  ring

theorem boltzmann_gridSymbol_neg {L : ℕ} [NeZero L] (E t₀ : ℝ) (r : ℂ) (k : Fin d → ZMod L) :
    gridSymbol E t₀ r (-k) = gridSymbol E t₀ r k := by
  unfold gridSymbol
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun q => ?_
  rw [Equiv.neg_apply, boltzmann_gridPropagator_neg, ← boltzmann_gridPropagator_neg E t₀ r (q - -k)]
  congr 3
  abel

theorem boltzmann_gridSymbol_conj {L : ℕ} [NeZero L] (E t₀ : ℝ) (r : ℂ) (k : Fin d → ZMod L) :
    (starRingEnd ℂ) (gridSymbol E t₀ r k) = gridSymbol E t₀ r (-k) := by
  unfold gridSymbol
  rw [map_mul, map_sum]
  congr 1
  · simp
  · refine Fintype.sum_equiv (Equiv.subRight k) _ _ fun q => ?_
    simp [mul_comm]

/-- The normalization of the symbol, for `t₀ > 0` and at a fixed point `r` with `Im r > 0`: `F̂₀(0) = 1`, and
`F̂₀` is real, even and bounded by one. -/
theorem eq_3_1_symbol_proof {L : ℕ} [NeZero L] (E t₀ : ℝ) (r : ℂ) (ht : 0 < t₀) (hr : 0 < r.im)
    (hfix : r = (∑ q : Fin d → ZMod L, gridPropagator E t₀ r q) / (L : ℂ) ^ d)
    (k : Fin d → ZMod L) :
    gridSymbol (d := d) (L := L) E t₀ r 0 = 1 ∧ (gridSymbol E t₀ r k).im = 0 ∧
      gridSymbol E t₀ r (-k) = gridSymbol E t₀ r k ∧ ‖gridSymbol E t₀ r k‖ ≤ 1 := by
  have hsum := boltzmann_sum_sq E t₀ r hr hfix
  have hL : 0 < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) d
  refine ⟨?_, ?_, boltzmann_gridSymbol_neg E t₀ r k, ?_⟩
  · have h1 : gridSymbol (d := d) (L := L) E t₀ r 0 =
        ((t₀ / (L : ℝ) ^ d * ∑ q : Fin d → ZMod L, ‖gridPropagator E t₀ r q‖ ^ 2 : ℝ) : ℂ) := by
      unfold gridSymbol
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [sub_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [h1, hsum, Complex.ofReal_one]
  · rw [← Complex.conj_eq_iff_im, boltzmann_gridSymbol_conj, boltzmann_gridSymbol_neg]
  · have hshift : ∑ q : Fin d → ZMod L, ‖gridPropagator E t₀ r (q - k)‖ ^ 2 =
        ∑ q : Fin d → ZMod L, ‖gridPropagator E t₀ r q‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.subRight k) _ _ fun q => rfl
    have hbound : ‖∑ q : Fin d → ZMod L, gridPropagator E t₀ r q *
        (starRingEnd ℂ) (gridPropagator E t₀ r (q - k))‖ ≤
          ∑ q : Fin d → ZMod L, ‖gridPropagator E t₀ r q‖ ^ 2 := by
      calc _ ≤ ∑ q : Fin d → ZMod L, ‖gridPropagator E t₀ r q *
              (starRingEnd ℂ) (gridPropagator E t₀ r (q - k))‖ := norm_sum_le _ _
        _ ≤ ∑ q : Fin d → ZMod L, (‖gridPropagator E t₀ r q‖ ^ 2 +
              ‖gridPropagator E t₀ r (q - k)‖ ^ 2) / 2 := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [norm_mul, RCLike.norm_conj]
            nlinarith [sq_nonneg (‖gridPropagator E t₀ r q‖ - ‖gridPropagator E t₀ r (q - k)‖)]
        _ = _ := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, hshift]
            ring
    have hcoef : ‖(t₀ : ℂ) / (L : ℂ) ^ d‖ = t₀ / (L : ℝ) ^ d := by
      rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg ht.le]
    unfold gridSymbol
    rw [norm_mul, hcoef, ← hsum]
    exact mul_le_mul_of_nonneg_left hbound (div_pos ht hL).le

/-! ## The affine recursion -/

/-- The affine recursion, for `X₀ ≥ 0`, `b ≥ 0`, ratios `θ` in `[0,1]` and `ε`, `ρ` in `[0,1)`: if each stage
changes the form by the affine update with ratio `θ` up to the factors `1 ± ε`, and the diagonal terms are `b`
up to the factors `1 ± ρ`, then the final value is `τ X₀ + (1 - τ) b` up to the product of the factors, where
`τ` is the product of the ratios. -/
theorem lemma_3_2_1_recursion_proof (X B θ ε : ℕ → ℝ) (b ρ : ℝ) (M : ℕ) (hX : 0 ≤ X 0)
    (hb : 0 ≤ b)
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hθ : ∀ n, θ n ∈ Set.Icc (0 : ℝ) 1)
    (hε : ∀ n, ε n ∈ Set.Ico (0 : ℝ) 1)
    (hB : ∀ n, B n ∈ Set.Icc ((1 - ρ) * b) ((1 + ρ) * b))
    (hstep : ∀ n, X (n + 1) ∈ Set.Icc ((1 - ε n) * (θ n * X n + (1 - θ n) * B n))
      ((1 + ε n) * (θ n * X n + (1 - θ n) * B n))) :
    X M ∈ Set.Icc
      ((1 - ρ) * (∏ n ∈ Finset.range M, (1 - ε n)) *
        ((∏ n ∈ Finset.range M, θ n) * X 0 + (1 - ∏ n ∈ Finset.range M, θ n) * b))
      ((1 + ρ) * (∏ n ∈ Finset.range M, (1 + ε n)) *
        ((∏ n ∈ Finset.range M, θ n) * X 0 + (1 - ∏ n ∈ Finset.range M, θ n) * b)) := by
  obtain ⟨hρ0, hρ1⟩ := hρ
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, one_mul, sub_self, zero_mul,
      add_zero, Set.mem_Icc]
    constructor <;> nlinarith [mul_nonneg hρ0 hX]
  | succ m ih =>
    obtain ⟨hlo, hhi⟩ := ih
    obtain ⟨hθ0, hθ1⟩ := hθ m
    obtain ⟨hε0, hε1⟩ := hε m
    obtain ⟨hB0, hB1⟩ := hB m
    obtain ⟨hs0, hs1⟩ := hstep m
    have hP0 : 0 ≤ ∏ n ∈ Finset.range m, (1 - ε n) :=
      Finset.prod_nonneg fun n _ => by linarith [(hε n).2]
    have hP1 : ∏ n ∈ Finset.range m, (1 - ε n) ≤ 1 :=
      Finset.prod_le_one₀ (fun n _ => by linarith [(hε n).2]) fun n _ => by linarith [(hε n).1]
    have hR1 : 1 ≤ ∏ n ∈ Finset.range m, (1 + ε n) :=
      Finset.one_le_prod₀ fun n _ => by linarith [(hε n).1]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    generalize (∏ n ∈ Finset.range m, (1 - ε n)) = P at *
    generalize (∏ n ∈ Finset.range m, (1 + ε n)) = R at *
    generalize (∏ n ∈ Finset.range m, θ n) = T at *
    have h1θ : 0 ≤ 1 - θ m := by linarith
    constructor
    · refine le_trans ?_ hs0
      have h1 : θ m * ((1 - ρ) * P * (T * X 0 + (1 - T) * b)) ≤ θ m * X m :=
        mul_le_mul_of_nonneg_left hlo hθ0
      have h2 : (1 - θ m) * ((1 - ρ) * P * b) ≤ (1 - θ m) * B m := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ hB0) h1θ
        have h3 : 0 ≤ (1 - ρ) * b := mul_nonneg (by linarith) hb
        nlinarith
      calc _ = (1 - ε m) * (θ m * ((1 - ρ) * P * (T * X 0 + (1 - T) * b)) +
              (1 - θ m) * ((1 - ρ) * P * b)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith)
    · refine le_trans hs1 ?_
      have h1 : θ m * X m ≤ θ m * ((1 + ρ) * R * (T * X 0 + (1 - T) * b)) :=
        mul_le_mul_of_nonneg_left hhi hθ0
      have h2 : (1 - θ m) * B m ≤ (1 - θ m) * ((1 + ρ) * R * b) := by
        refine mul_le_mul_of_nonneg_left (le_trans hB1 ?_) h1θ
        have h3 : 0 ≤ (1 + ρ) * b := mul_nonneg (by linarith) hb
        nlinarith
      calc _ ≤ (1 + ε m) * (θ m * ((1 + ρ) * R * (T * X 0 + (1 - T) * b)) +
              (1 - θ m) * ((1 + ρ) * R * b)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith)
        _ = _ := by ring

/-! ## The telescoped kernel -/

section Kernel

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The resolvent identity `Q = τ F₀ + (1 - τ) F₀ Q`. -/
theorem boltzmann_kernel_left {F₀ Q : Matrix n n ℝ} {τ : ℝ}
    (hQ : HasSum (fun r : ℕ => (τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) Q) :
    Q = τ • F₀ + (1 - τ) • (F₀ * Q) := by
  have h1 := (hQ.mul_left F₀).const_smul (1 - τ)
  have h2 := (hasSum_nat_add_iff' (f := fun r : ℕ => (τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) 1).2 hQ
  have h3 : (fun r : ℕ => (τ * (1 - τ) ^ (r + 1)) • F₀ ^ (r + 1 + 1)) =
      fun r : ℕ => (1 - τ) • (F₀ * ((τ * (1 - τ) ^ r) • F₀ ^ (r + 1))) := by
    funext r
    rw [Matrix.mul_smul, smul_smul, ← pow_succ' F₀]
    congr 1
    ring
  rw [h3] at h2
  have h4 := h2.unique h1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, zero_add, pow_one] at h4
  rw [← h4]
  abel

/-- The resolvent identity `Q = τ F₀ + (1 - τ) Q F₀`. -/
theorem boltzmann_kernel_right {F₀ Q : Matrix n n ℝ} {τ : ℝ}
    (hQ : HasSum (fun r : ℕ => (τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) Q) :
    Q = τ • F₀ + (1 - τ) • (Q * F₀) := by
  have h1 : HasSum (fun r : ℕ => (τ * (1 - τ) ^ r) • F₀ᵀ ^ (r + 1)) Qᵀ := by
    simpa only [Matrix.transpose_smul, Matrix.transpose_pow] using hQ.matrix_transpose
  have h2 := congrArg Matrix.transpose (boltzmann_kernel_left h1)
  simpa [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul] using h2

theorem boltzmann_geometric {τ : ℝ} (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) :
    HasSum (fun r : ℕ => τ * (1 - τ) ^ r) 1 := by
  have h1 := (hasSum_geometric_of_lt_one (r := 1 - τ) (by linarith [hτ.2])
    (by linarith [hτ.1])).mul_left τ
  rwa [sub_sub_cancel, mul_inv_cancel₀ hτ.1.ne'] at h1

theorem boltzmann_pow_nonneg {F₀ : Matrix n n ℝ} (hpos : ∀ i j, 0 ≤ F₀ i j) (r : ℕ) (i j : n) :
    0 ≤ (F₀ ^ r) i j := by
  induction r generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hpos l j)

theorem boltzmann_pow_row {F₀ : Matrix n n ℝ} (hrow : ∀ i, ∑ j, F₀ i j = 1) (r : ℕ) (i : n) :
    ∑ j, (F₀ ^ r) i j = 1 := by
  induction r generalizing i with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow, mul_one]
    exact ih i

end Kernel

/-- Let `p > 0` and `0 < τ ≤ 1`. For a symmetric doubly stochastic `F₀` and the neutral inverse `X₀` of `D₀ =
p²(1 - F₀)`, the reference form `τ X₀ + (1 - τ) p⁻²` is inverted on neutral charges by `p²(1 - Q)`, where `Q =
∑_{r ≥ 1} τ(1 - τ)^{r-1} F₀^r` is symmetric and doubly stochastic. -/
theorem lemma_3_2_2_proof {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (F₀ X₀ : Matrix n n ℝ) (p τ : ℝ) (hp : 0 < p) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hsymm : F₀.IsSymm)
    (hpos : ∀ i j, 0 ≤ F₀ i j) (hrow : ∀ i, ∑ j, F₀ i j = 1)
    (hX : X₀ * (p ^ 2 • (1 - F₀)) = 1 - Matrix.of fun _ _ => (Fintype.card n : ℝ)⁻¹) :
    ∃ Q : Matrix n n ℝ,
      HasSum (fun r : ℕ => (τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) Q ∧ Q.IsSymm ∧
        (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j, Q i j = 1) ∧
        (τ • X₀ + ((1 - τ) * (p ^ 2)⁻¹) • (1 - Matrix.of fun _ _ => (Fintype.card n : ℝ)⁻¹)) *
            (p ^ 2 • (1 - Q)) = 1 - Matrix.of fun _ _ => (Fintype.card n : ℝ)⁻¹ := by
  have hgeo := boltzmann_geometric hτ
  have hc : ∀ r : ℕ, 0 ≤ τ * (1 - τ) ^ r := fun r =>
    mul_nonneg hτ.1.le (pow_nonneg (by linarith [hτ.2]) r)
  have hle : ∀ (r : ℕ) (i j : n), (F₀ ^ r) i j ≤ 1 := fun r i j => by
    rw [← boltzmann_pow_row hrow r i]
    exact Finset.single_le_sum (fun l _ => boltzmann_pow_nonneg hpos r i l) (Finset.mem_univ j)
  have hterm : ∀ (r : ℕ) (i j : n), 0 ≤ ((τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) i j := fun r i j =>
    mul_nonneg (hc r) (boltzmann_pow_nonneg hpos _ i j)
  have hsummable : ∀ i j : n, Summable fun r : ℕ => ((τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) i j :=
    fun i j => Summable.of_nonneg_of_le (fun r => hterm r i j)
      (fun r => mul_le_of_le_one_right (hc r) (hle _ i j)) hgeo.summable
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix n n ℝ,
      HasSum (fun r : ℕ => (τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) Q :=
    ⟨fun i j => ∑' r : ℕ, ((τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) i j,
      Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => (hsummable i j).hasSum⟩
  have hQe : ∀ i j, HasSum (fun r : ℕ => ((τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) i j) (Q i j) :=
    fun i j => Pi.hasSum.1 (Pi.hasSum.1 hQ i) j
  refine ⟨Q, hQ, ?_, fun i j => (hQe i j).nonneg fun r => hterm r i j, fun i => ?_, ?_⟩
  · refine HasSum.unique ?_ hQ
    simpa only [Matrix.transpose_smul, Matrix.transpose_pow, hsymm.eq] using hQ.matrix_transpose
  · refine (hasSum_sum fun j _ => hQe i j).unique ?_
    refine hgeo.congr_fun ?_
    intro r
    simp_rw [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, boltzmann_pow_row hrow, mul_one]
  · generalize (1 - Matrix.of fun _ _ => (Fintype.card n : ℝ)⁻¹ : Matrix n n ℝ) = G at hX ⊢
    have hp2 : p ^ 2 ≠ 0 := (pow_pos hp 2).ne'
    have hleft := boltzmann_kernel_left hQ
    have hright := boltzmann_kernel_right hQ
    -- the right inverse of `1 - (1 - τ) F₀`
    have hinv : (1 - (1 - τ) • F₀) * (1 + ((1 - τ) * τ⁻¹) • Q) = 1 := by
      have h1 : F₀ * Q * (1 : Matrix n n ℝ) = F₀ * Q := mul_one _
      have h2 : (1 - (1 - τ) • F₀) * Q = τ • F₀ := by
        rw [sub_mul, one_mul, Matrix.smul_mul]
        conv_lhs => lhs; rw [hleft]
        abel
      rw [mul_add, mul_one, Matrix.mul_smul, h2, smul_smul, mul_assoc, inv_mul_cancel₀ hτ.1.ne',
        mul_one]
      abel
    have hQA : (1 - Q) * (1 - (1 - τ) • F₀) = 1 - F₀ := by
      have h2 : Q * (1 - (1 - τ) • F₀) = τ • F₀ := by
        rw [mul_sub, mul_one, Matrix.mul_smul]
        conv_lhs => lhs; rw [hright]
        abel
      rw [sub_mul, one_mul, h2, sub_smul, one_smul]
      abel
    have hkey : (τ • X₀ + ((1 - τ) * (p ^ 2)⁻¹) • G) * (p ^ 2 • (1 - Q)) *
        (1 - (1 - τ) • F₀) = G * (1 - (1 - τ) • F₀) := by
      rw [mul_assoc, Matrix.smul_mul, hQA, add_mul, Matrix.smul_mul, hX, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, mul_assoc (1 - τ), inv_mul_cancel₀ hp2, mul_one,
        mul_sub, mul_one, mul_sub, mul_one, Matrix.mul_smul, smul_sub, sub_smul, sub_smul,
        one_smul, one_smul]
      abel
    calc _ = (τ • X₀ + ((1 - τ) * (p ^ 2)⁻¹) • G) * (p ^ 2 • (1 - Q)) *
            ((1 - (1 - τ) • F₀) * (1 + ((1 - τ) * τ⁻¹) • Q)) := by rw [hinv, mul_one]
      _ = G * ((1 - (1 - τ) • F₀) * (1 + ((1 - τ) * τ⁻¹) • Q)) := by
          rw [← mul_assoc, hkey, mul_assoc]
      _ = G := by rw [hinv, mul_one]

/-- Let `0 < τ ≤ 1` and `Q = ∑_{r ≥ 1} τ(1 - τ)^{r-1} F₀^r`. An eigenvector of the one-step kernel `F₀` with
eigenvalue `f ∈ [-1,1]` is an eigenvector of `p²(1 - Q)` with eigenvalue `p² m_τ(f)`; moreover `m_τ(f) ∈
[0,2]` and `1 - m_τ(f) = τ f / (1 - (1 - τ) f)`. -/
theorem lemma_3_2_3_proof {n : Type*} [Fintype n] [DecidableEq n] (F₀ Q : Matrix n n ℝ) (p τ f : ℝ)
    (ψ : n → ℂ) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hf : f ∈ Set.Icc (-1 : ℝ) 1)
    (hQ : HasSum (fun r : ℕ => (τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) Q)
    (hψ : F₀.map Complex.ofReal *ᵥ ψ = (f : ℂ) • ψ) :
    (p ^ 2 • (1 - Q)).map Complex.ofReal *ᵥ ψ = ((p ^ 2 * mTau τ f : ℝ) : ℂ) • ψ ∧
      mTau τ f ∈ Set.Icc (0 : ℝ) 2 ∧ 1 - mTau τ f = τ * f / (1 - (1 - τ) * f) := by
  obtain ⟨hτ0, hτ1⟩ := hτ
  obtain ⟨hf0, hf1⟩ := hf
  have hden : 0 < 1 - (1 - τ) * f := by nlinarith
  have hden' : τ + (1 - τ) * (1 - f) = 1 - (1 - τ) * f := by ring
  have hm : mTau τ f = (1 - f) / (1 - (1 - τ) * f) := by rw [mTau, hden']
  have hm1 : 1 - mTau τ f = τ * f / (1 - (1 - τ) * f) := by
    rw [hm, eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']
    ring
  refine ⟨?_, ⟨?_, ?_⟩, hm1⟩
  · have hright := boltzmann_kernel_right hQ
    have hmapQ : Q.map Complex.ofReal = (τ : ℂ) • F₀.map Complex.ofReal +
        ((1 - τ : ℝ) : ℂ) • (Q.map Complex.ofReal * F₀.map Complex.ofReal) := by
      conv_lhs => rw [hright]
      ext i j
      simp [Matrix.mul_apply]
    have h1 : Q.map Complex.ofReal *ᵥ ψ = ((τ * f : ℝ) : ℂ) • ψ +
        (((1 - τ) * f : ℝ) : ℂ) • (Q.map Complex.ofReal *ᵥ ψ) := by
      conv_lhs => rw [hmapQ]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hψ,
        Matrix.mulVec_smul, smul_smul, smul_smul]
      push_cast
      rfl
    have h2 : Q.map Complex.ofReal *ᵥ ψ = ((1 - mTau τ f : ℝ) : ℂ) • ψ := by
      have h3 : ((1 - (1 - τ) * f : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hden.ne'
      have h4 : ((1 - (1 - τ) * f : ℝ) : ℂ) • (Q.map Complex.ofReal *ᵥ ψ) =
          ((τ * f : ℝ) : ℂ) • ψ := by
        rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
        exact sub_eq_of_eq_add h1
      rw [hm1, Complex.ofReal_div, div_eq_inv_mul, mul_smul, ← h4, smul_smul,
        inv_mul_cancel₀ h3, one_smul]
    have h5 : (p ^ 2 • (1 - Q)).map Complex.ofReal =
        ((p ^ 2 : ℝ) : ℂ) • (1 - Q.map Complex.ofReal) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [h5, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, h2, Complex.ofReal_mul,
      mul_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, sub_sub_cancel]
  · rw [hm]
    exact div_nonneg (by linarith) hden.le
  · rw [hm, div_le_iff₀ hden]
    nlinarith

/-! ## The row identity of the Ward Laplacian -/

/-- The row identity, for positive `p`, `q` and entries `Fᵢⱼ ≥ 0`: if `F p = q`, then each row `Fᵢⱼ pⱼ/qᵢ` is
a probability law, and for unimodular `χ` the Ward Laplacian satisfies `(D χ)ᵢ = pᵢ qᵢ χᵢ (1 - φᵢ)`, `φᵢ = ∑ⱼ
(Fᵢⱼ pⱼ/qᵢ) χⱼ/χᵢ`. -/
theorem eq_3_9_proof {n : Type*} [Fintype n] [DecidableEq n] (p q : n → ℝ) (F : Matrix n n ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hF : ∀ i j, 0 ≤ F i j) (hward : F *ᵥ p = q)
    (χ : n → ℂ) (hχ : ∀ i, ‖χ i‖ = 1) (i : n) :
    (∀ j, 0 ≤ F i j * p j / q i) ∧ ∑ j, F i j * p j / q i = 1 ∧
      ((wardForm p q F).map Complex.ofReal *ᵥ χ) i =
        (p i * q i : ℝ) * χ i * (1 - ∑ j, ((F i j * p j / q i : ℝ) : ℂ) * (χ j / χ i)) := by
  have hsum : ∑ j, F i j * p j = q i := by
    rw [← hward]
    rfl
  refine ⟨fun j => div_nonneg (mul_nonneg (hF i j) (hp j).le) (hq i).le, ?_, ?_⟩
  · rw [← Finset.sum_div, hsum, div_self (hq i).ne']
  · have hχi : χ i ≠ 0 := norm_ne_zero_iff.1 (by rw [hχ i]; exact one_ne_zero)
    have hqi : ((q i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hq i).ne'
    have h1 : ∀ j, (wardForm p q F).map Complex.ofReal i j * χ j =
        (if i = j then ((p i * q i : ℝ) : ℂ) * χ j else 0) -
          ((p i * q i : ℝ) : ℂ) * χ i * (((F i j * p j / q i : ℝ) : ℂ) * (χ j / χ i)) := by
      intro j
      rw [Matrix.map_apply, wardForm]
      split_ifs <;> · push_cast; field_simp; try ring
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      ite_eq_left (Finset.mem_univ i), ← Finset.mul_sum, mul_sub, mul_one]

/-! ## The algebra of the local recovery -/

/-- If `(H-E)B = B(H-E) = η` and `Π = L P + J (H-E)` with `Π` and `H - E` Hermitian, then
`Π B Π - L P B P* L* = η J Π + η L P J*`. -/
theorem lemma_5_2_identity_proof {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a]
    [DecidableEq a] (K B Pr J : Matrix n n ℂ) (P : Matrix a n ℂ) (L : Matrix n a ℂ) (η : ℝ)
    (hK : K.IsHermitian) (hPr : Pr.IsHermitian) (hKB : K * B = (η : ℂ) • 1)
    (hBK : B * K = (η : ℂ) • 1) (hrec : Pr = L * P + J * K) :
    Pr * B * Pr - L * P * B * Pᴴ * Lᴴ = (η : ℂ) • (J * Pr) + (η : ℂ) • (L * P * Jᴴ) := by
  have hadj : Pr = Pᴴ * Lᴴ + K * Jᴴ := by
    rw [← hPr.eq, hrec, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hK.eq]
  have h1 : Pr * B = L * P * B + (η : ℂ) • J := by
    conv_lhs => rw [hrec]
    rw [Matrix.add_mul, Matrix.mul_assoc J, hKB, Matrix.mul_smul, Matrix.mul_one]
  have h2 : L * P * B * Pr = L * P * B * Pᴴ * Lᴴ + (η : ℂ) • (L * P * Jᴴ) := by
    conv_lhs => rw [hadj]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (L * P) B K, hBK,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [h1, Matrix.add_mul, h2, Matrix.smul_mul]
  abel

/-- `1 - i Y` is invertible for Hermitian `Y`. -/
theorem boltzmann_isUnit_det {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ}
    (hY : Y.IsHermitian) : IsUnit (1 - Complex.I • Y).det := by
  have h1 : (1 + Complex.I • Y) * (1 - Complex.I • Y) = 1 + Yᴴ * Y := by
    rw [hY.eq, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  have h2 : (1 + Yᴴ * Y).PosDef := PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self Y)
  have h3 := (Matrix.isUnit_iff_isUnit_det _).1 h2.isUnit
  rw [← h1, det_mul] at h3
  exact isUnit_of_mul_isUnit_right h3

/-- The change of damping, for a Hermitian `B_A`: with `Y = L B_A L*`, `U = L* L` and `C = B_A (1 - i U
B_A)⁻¹`, `f_i(Y) = L C L*` and `Im C = C* U C`. -/
theorem prop_5_4_damping_proof {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a]
    [DecidableEq a] (BA : Matrix a a ℂ) (L : Matrix n a ℂ) (hB : BA.IsHermitian) :
    cayley Complex.I (L * BA * Lᴴ) =
        L * (BA * (1 - Complex.I • (Lᴴ * L * BA))⁻¹) * Lᴴ ∧
      (2 * Complex.I)⁻¹ • (BA * (1 - Complex.I • (Lᴴ * L * BA))⁻¹ -
          (BA * (1 - Complex.I • (Lᴴ * L * BA))⁻¹)ᴴ) =
        (BA * (1 - Complex.I • (Lᴴ * L * BA))⁻¹)ᴴ * (Lᴴ * L) *
          (BA * (1 - Complex.I • (Lᴴ * L * BA))⁻¹) := by
  have hY : (L * BA * Lᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hB.eq,
      Matrix.mul_assoc]
  have hdetY := boltzmann_isUnit_det hY
  have hdetM : IsUnit (1 - Complex.I • (Lᴴ * L * BA)).det := by
    have h1 : (1 - Complex.I • (Lᴴ * L * BA)).det = (1 - Complex.I • (L * BA * Lᴴ)).det := by
      rw [Matrix.mul_assoc Lᴴ, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul]
    rwa [h1]
  set U : Matrix a a ℂ := Lᴴ * L with hU
  have hUh : Uᴴ = U := by rw [hU, conjTranspose_mul, conjTranspose_conjTranspose]
  set M : Matrix a a ℂ := 1 - Complex.I • (U * BA) with hM
  have hMinv : M⁻¹ * M = 1 := nonsing_inv_mul M hdetM
  constructor
  · have h1 : M * Lᴴ = Lᴴ * (1 - Complex.I • (L * BA * Lᴴ)) := by
      rw [hM, hU, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    have h2 : M⁻¹ * Lᴴ * (1 - Complex.I • (L * BA * Lᴴ)) = Lᴴ := by
      rw [Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, hMinv, Matrix.one_mul]
    rw [cayley]
    have h3 : L * BA * Lᴴ =
        L * (BA * M⁻¹) * Lᴴ * (1 - Complex.I • (L * BA * Lᴴ)) := by
      conv_lhs => rw [← h2]
      simp only [Matrix.mul_assoc]
    conv_lhs => lhs; rw [h3]
    rw [Matrix.mul_assoc _ _ (1 - Complex.I • (L * BA * Lᴴ))⁻¹, mul_nonsing_inv _ hdetY,
      Matrix.mul_one]
  · have hMh : Mᴴ = 1 + Complex.I • (BA * U) := by
      rw [hM, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, hB.eq,
        hUh, ← starRingEnd_apply, Complex.conj_I, neg_smul, sub_neg_eq_add]
    have hMhinv : Mᴴ * (M⁻¹)ᴴ = 1 := by
      rw [← conjTranspose_mul, hMinv, conjTranspose_one]
    have hMhinv' : (M⁻¹)ᴴ * Mᴴ = 1 := by
      rw [← conjTranspose_mul, mul_nonsing_inv M hdetM, conjTranspose_one]
    have hC : (BA * M⁻¹)ᴴ = (M⁻¹)ᴴ * BA := by rw [conjTranspose_mul, hB.eq]
    have h1 : Mᴴ * BA - BA * M = (2 * Complex.I) • (BA * U * BA) := by
      rw [hMh, hM, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc BA U BA, two_mul, add_smul]
      abel
    have h2 : BA * M⁻¹ - (BA * M⁻¹)ᴴ = (M⁻¹)ᴴ * (Mᴴ * BA - BA * M) * M⁻¹ := by
      rw [hC, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hMhinv', Matrix.one_mul,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ M, mul_nonsing_inv M hdetM, Matrix.mul_one]
    have hI : (2 * Complex.I)⁻¹ * (2 * Complex.I) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    rw [h2, h1, hC, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hI, one_smul]
    simp only [Matrix.mul_assoc]

/-- The trace of the product of two positive semidefinite matrices is nonnegative. -/
theorem boltzmann_trace_mul_nonneg {n : Type*} [Fintype n] {X Y : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (X * Y).trace := by
  classical
  open scoped MatrixOrder in
  obtain ⟨Z, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [star_eq_conjTranspose, Matrix.mul_assoc, trace_mul_comm]
  exact (hY.mul_mul_conjTranspose_same Z).trace_nonneg

theorem boltzmann_trace_sq {n : Type*} [Fintype n] {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (X * X).trace = (hsSq X : ℂ) := by
  rw [hsSq, Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hX.apply j i, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- The order comparison: if `-D ≤ B ≤ D`, then `‖B‖_HS ≤ ‖D‖_HS`. -/
theorem prop_5_4_hs_comparison_proof {n : Type*} [Fintype n] [DecidableEq n] (B D : Matrix n n ℂ)
    (h₁ : (D - B).PosSemidef) (h₂ : (D + B).PosSemidef) : hsSq B ≤ hsSq D := by
  have h1 := h₁.isHermitian.eq
  have h2 := h₂.isHermitian.eq
  rw [conjTranspose_sub] at h1
  rw [conjTranspose_add] at h2
  have hD : D.IsHermitian := by
    have h3 : (2 : ℂ) • Dᴴ = (2 : ℂ) • D := by
      rw [two_smul, two_smul]
      calc Dᴴ + Dᴴ = (Dᴴ - Bᴴ) + (Dᴴ + Bᴴ) := by abel
        _ = D + D := by rw [h1, h2]; abel
    exact smul_right_injective _ (two_ne_zero' ℂ) h3
  have hB : B.IsHermitian := by
    rw [hD.eq] at h2
    exact add_left_cancel h2
  have h4 := boltzmann_trace_mul_nonneg h₁ h₂
  have h5 : ((D - B) * (D + B)).trace = ((hsSq D - hsSq B : ℝ) : ℂ) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, trace_sub, trace_add, trace_add,
      boltzmann_trace_sq hD, boltzmann_trace_sq hB, trace_mul_comm B D]
    push_cast
    ring
  rw [h5] at h4
  exact sub_nonneg.1 (Complex.zero_le_real.1 h4)

end AndersonDiffusion
