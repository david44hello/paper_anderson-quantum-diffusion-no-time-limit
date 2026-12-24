-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Finite
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Proposition 3.4(1): the plane-wave step on the active sites

Let `Q` be a symmetric doubly stochastic matrix on a finite set `V` whose only fixed vectors are
the constants, and let `A` be a nonempty subset of `V`. A function `h` is harmonic off `A` if
`Q h = h` outside `A`.

* `survivorrows_max_le`: the maximum principle for functions which are harmonic off `A`.
* `survivorrows_exists_ext`: every function on `A` has an extension which is harmonic off `A`.
* `survivorrows_form_cs`: the Cauchy--Schwarz inequality for a symmetric form `K` with
  `|K(f,f)| ≤ c B(f,f)`.
* `survivorrows_real_row`: the `ℓ²` bound for the Ward Laplacian on a real eigenvector of `Q`.
* `prop_3_4_1_proof`: the averaged bound for the characteristic functions of the active rows.
-/

@[expose] public section

namespace AndersonDiffusion

open Matrix

section Harmonic

variable {V : Type*} [Fintype V]

/-- The maximum principle: a function which is harmonic off `A` and at most `M` on `A` is at most
`M` everywhere. -/
theorem survivorrows_max_le {Q : Matrix V V ℝ} (hsymm : Q.IsSymm) (hpos : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, Q x y = 1) (hker : ∀ f : V → ℝ, Q *ᵥ f = f → ∀ x y, f x = f y)
    {A : Finset V} (hA : A.Nonempty) {f : V → ℝ} (hf : ∀ x, x ∉ A → (Q *ᵥ f) x = f x) {M : ℝ}
    (hM : ∀ x ∈ A, f x ≤ M) (x : V) : f x ≤ M := by
  classical
  obtain ⟨a, ha⟩ := hA
  have : Nonempty V := ⟨a⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max f
  by_contra hcon
  have hmax : M < f x₀ := (not_le.1 hcon).trans_le (hx₀ x)
  have hzero : ∀ x y, f x = f x₀ → f y ≠ f x₀ → Q x y = 0 := by
    intro x y hx hy
    have hxA : x ∉ A := fun h => by have := hM x h; linarith
    have h1 : ∑ y, Q x y * (f x₀ - f y) = 0 := by
      have h := hf x hxA
      simp only [mulVec, dotProduct] at h
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, h, hx]
      ring
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg (hpos x y) (sub_nonneg.2 (hx₀ y))).1 h1 y (Finset.mem_univ y)
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd (by linarith) hy
  have hg : Q *ᵥ (fun x => if f x = f x₀ then (1 : ℝ) else 0) =
      fun x => if f x = f x₀ then (1 : ℝ) else 0 := by
    funext x
    simp only [mulVec, dotProduct]
    by_cases hx : f x = f x₀
    · rw [ite_eq_left hx]
      refine (Finset.sum_congr rfl fun y _ => ?_).trans (hrow x)
      by_cases hy : f y = f x₀
      · rw [ite_eq_left hy, mul_one]
      · rw [ite_eq_right hy, hzero x y hx hy, zero_mul]
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hy : f y = f x₀
      · rw [← hsymm.apply, hzero y x hy hx, zero_mul]
      · rw [ite_eq_right hy, mul_zero]
  have h3 := hker _ hg x₀ a
  have hfa : f a ≠ f x₀ := fun h => by have := hM a ha; linarith
  simp [hfa] at h3

/-- Every function has a modification off `A` which is harmonic off `A`. -/
theorem survivorrows_exists_ext {Q : Matrix V V ℝ} (hsymm : Q.IsSymm) (hpos : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, Q x y = 1) (hker : ∀ f : V → ℝ, Q *ᵥ f = f → ∀ x y, f x = f y)
    {A : Finset V} (hA : A.Nonempty) (g : V → ℝ) :
    ∃ h : V → ℝ, (∀ x ∈ A, h x = g x) ∧ ∀ x, x ∉ A → (Q *ᵥ h) x = h x := by
  classical
  let T : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f x => if x ∈ A then f x else f x - (Q *ᵥ f) x
      map_add' := fun f f' => by
        funext x
        by_cases hx : x ∈ A
        · simp [hx]
        · simp only [hx, ite_false, mulVec_add, Pi.add_apply]; ring
      map_smul' := fun c f => by
        funext x
        by_cases hx : x ∈ A
        · simp [hx]
        · simp only [hx, ite_false, mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
  have hT : ∀ f x, T f x = if x ∈ A then f x else f x - (Q *ᵥ f) x := fun _ _ => rfl
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun f hf => ?_
    have h1 : ∀ x ∈ A, f x = 0 := fun x hx => by
      have h := congrFun hf x
      rw [hT, ite_eq_left hx] at h
      exact h
    have h2 : ∀ x, x ∉ A → (Q *ᵥ f) x = f x := fun x hx => by
      have h := congrFun hf x
      rw [hT, ite_eq_right hx, Pi.zero_apply] at h
      linarith
    funext x
    have h3 := survivorrows_max_le hsymm hpos hrow hker hA h2 (fun x hx => (h1 x hx).le) x
    have h4 := survivorrows_max_le (f := -f) hsymm hpos hrow hker hA
      (fun x hx => by rw [mulVec_neg, Pi.neg_apply, Pi.neg_apply, h2 x hx])
      (fun x hx => by rw [Pi.neg_apply, h1 x hx, neg_zero]) x
    rw [Pi.neg_apply] at h4
    exact le_antisymm h3 (neg_nonpos.1 h4)
  obtain ⟨h, hh⟩ := (LinearMap.injective_iff_surjective.1 hinj) fun x => if x ∈ A then g x else 0
  refine ⟨h, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := congrFun hh x
    rw [hT, ite_eq_left hx, ite_eq_left hx] at h1
    exact h1
  · have h1 := congrFun hh x
    rw [hT, ite_eq_right hx, ite_eq_right hx] at h1
    linarith

/-- The modulus bound for harmonic extensions of pairs: if `u² + v² ≤ 1` on `A`, the same holds
everywhere. -/
theorem survivorrows_max_sq {Q : Matrix V V ℝ} (hsymm : Q.IsSymm) (hpos : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, Q x y = 1) (hker : ∀ f : V → ℝ, Q *ᵥ f = f → ∀ x y, f x = f y)
    {A : Finset V} (hA : A.Nonempty) {u v : V → ℝ} (hu : ∀ x, x ∉ A → (Q *ᵥ u) x = u x)
    (hv : ∀ x, x ∉ A → (Q *ᵥ v) x = v x) (huv : ∀ x ∈ A, u x ^ 2 + v x ^ 2 ≤ 1) (x : V) :
    u x ^ 2 + v x ^ 2 ≤ 1 := by
  have h := survivorrows_max_le (f := u x • u + v x • v) (M := (u x ^ 2 + v x ^ 2 + 1) / 2)
    hsymm hpos hrow hker hA (fun y hy => by
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu y hy,
        hv y hy]) (fun y hy => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [huv y hy, sq_nonneg (u x - u y), sq_nonneg (v x - v y)]) x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  nlinarith

/-- A symmetric doubly stochastic matrix is an `ℓ²` contraction. -/
theorem survivorrows_contraction {Q : Matrix V V ℝ} (hsymm : Q.IsSymm) (hpos : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, Q x y = 1) (f : V → ℝ) : ∑ x, (Q *ᵥ f) x ^ 2 ≤ ∑ x, f x ^ 2 := by
  have h1 : ∀ x, (Q *ᵥ f) x ^ 2 ≤ ∑ y, Q x y * f y ^ 2 := fun x => by
    have h := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) =>
      mul_nonneg (hpos x y) (sq_nonneg (f y - (Q *ᵥ f) x))
    have h2 : ∑ y, Q x y * (f y - (Q *ᵥ f) x) ^ 2 =
        ∑ y, Q x y * f y ^ 2 - (Q *ᵥ f) x ^ 2 := by
      have h3 : ∀ y, Q x y * (f y - (Q *ᵥ f) x) ^ 2 =
          Q x y * f y ^ 2 - 2 * (Q *ᵥ f) x * (Q x y * f y) + (Q *ᵥ f) x ^ 2 * Q x y :=
        fun y => by ring
      have h4 : ∑ y, Q x y * f y = (Q *ᵥ f) x := rfl
      simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hrow, h4]
      ring
    linarith
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  have h5 : ∑ x, Q x y = 1 := by
    rw [← hrow y]
    exact Finset.sum_congr rfl fun x _ => hsymm.apply y x
  rw [h5, one_mul]

/-- The Dirichlet form `⟨f, (1 - Q) g⟩`. -/
def survivorrowsForm (Q : Matrix V V ℝ) (f g : V → ℝ) : ℝ := ∑ x, f x * (g x - (Q *ᵥ g) x)

theorem survivorrows_form_symm {Q : Matrix V V ℝ} (hsymm : Q.IsSymm) (f g : V → ℝ) :
    survivorrowsForm Q f g = survivorrowsForm Q g f := by
  have h : ∑ x, f x * (Q *ᵥ g) x = ∑ x, g x * (Q *ᵥ f) x := by
    have h1 : f ⬝ᵥ Q *ᵥ g = g ⬝ᵥ Q *ᵥ f := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
    exact h1
  simp only [survivorrowsForm, mul_sub, Finset.sum_sub_distrib, h]
  simp only [mul_comm]

theorem survivorrows_form_add_left (Q : Matrix V V ℝ) (f f' g : V → ℝ) :
    survivorrowsForm Q (f + f') g = survivorrowsForm Q f g + survivorrowsForm Q f' g := by
  simp only [survivorrowsForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem survivorrows_form_smul_left (Q : Matrix V V ℝ) (c : ℝ) (f g : V → ℝ) :
    survivorrowsForm Q (c • f) g = c * survivorrowsForm Q f g := by
  simp only [survivorrowsForm, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem survivorrows_form_bounds {Q : Matrix V V ℝ} (hsymm : Q.IsSymm) (hpos : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, Q x y = 1) (f : V → ℝ) :
    0 ≤ survivorrowsForm Q f f ∧ survivorrowsForm Q f f ≤ 2 * ∑ x, f x ^ 2 := by
  have hc := survivorrows_contraction hsymm hpos hrow f
  constructor
  · have h : ∑ x, (f x ^ 2 - (Q *ᵥ f) x ^ 2) ≤ ∑ x, 2 * (f x * (f x - (Q *ᵥ f) x)) :=
      Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x - (Q *ᵥ f) x)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    unfold survivorrowsForm
    linarith
  · have h : ∑ x, 2 * (f x * (f x - (Q *ᵥ f) x)) ≤ ∑ x, (3 * f x ^ 2 + (Q *ᵥ f) x ^ 2) :=
      Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x + (Q *ᵥ f) x)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
    unfold survivorrowsForm
    linarith

/-- `‖(1 - Q) f‖² ≤ 4 ‖f‖²`. -/
theorem survivorrows_laplacian_sq {Q : Matrix V V ℝ} (hsymm : Q.IsSymm) (hpos : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, Q x y = 1) (f : V → ℝ) :
    ∑ x, (f x - (Q *ᵥ f) x) ^ 2 ≤ 4 * ∑ x, f x ^ 2 := by
  have hc := survivorrows_contraction hsymm hpos hrow f
  have h : ∑ x, (f x - (Q *ᵥ f) x) ^ 2 ≤ ∑ x, (2 * f x ^ 2 + 2 * (Q *ᵥ f) x ^ 2) :=
    Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x + (Q *ᵥ f) x)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  linarith

/-- The Dirichlet principle: among the functions with given values on `A`, the one which is
harmonic off `A` has the smallest form. -/
theorem survivorrows_dirichlet {Q : Matrix V V ℝ} (hsymm : Q.IsSymm) (hpos : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, Q x y = 1) {A : Finset V} {h g : V → ℝ} (hg : ∀ x ∈ A, h x = g x)
    (hh : ∀ x, x ∉ A → (Q *ᵥ h) x = h x) : survivorrowsForm Q h h ≤ survivorrowsForm Q g g := by
  have h1 : g = h + (g - h) := by abel
  have h2 : survivorrowsForm Q (g - h) h = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ A
    · rw [Pi.sub_apply, hg x hx, sub_self, zero_mul]
    · rw [hh x hx, sub_self, mul_zero]
  have h3 : survivorrowsForm Q g g =
      survivorrowsForm Q h h + survivorrowsForm Q (g - h) (g - h) := by
    conv_lhs => rw [h1]
    rw [survivorrows_form_add_left, survivorrows_form_symm hsymm h,
      survivorrows_form_symm hsymm (g - h) (h + (g - h)), survivorrows_form_add_left,
      survivorrows_form_add_left, h2, survivorrows_form_symm hsymm h (g - h), h2]
    ring
  linarith [(survivorrows_form_bounds hsymm hpos hrow (g - h)).1]

end Harmonic

/-- The Cauchy--Schwarz inequality for a form `K` with `|K| ≤ c B` on the line through `g` in the
direction `f`, in terms of the coefficients of the two quadratic polynomials. -/
theorem survivorrows_form_cs {Kff Kfg Kgg Bff Bfg Bgg c : ℝ}
    (hK : ∀ t : ℝ, |t ^ 2 * Kff + 2 * t * Kfg + Kgg| ≤ c * (t ^ 2 * Bff + 2 * t * Bfg + Bgg)) :
    Kfg ^ 2 ≤ c ^ 2 * (Bff * Bgg) := by
  have h : ∀ t : ℝ, 0 ≤ (c * Bff) * (t * t) + (-(2 * Kfg)) * t + c * Bgg := fun t => by
    have h1 := (abs_le.1 (hK t)).2
    have h2 := (abs_le.1 (hK (-t))).1
    nlinarith
  have h3 := discrim_le_zero h
  unfold discrim at h3
  nlinarith

section Ward

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem survivorrows_ward_apply {n : Type*} [Fintype n] [DecidableEq n] (p q : n → ℝ)
    (F : Matrix n n ℝ) (f : n → ℝ) (i : n) :
    (wardForm p q F *ᵥ f) i = p i * q i * f i - p i * ∑ j, F i j * p j * f j := by
  simp only [mulVec, dotProduct, wardForm, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

theorem survivorrows_ward_symm {n : Type*} [Fintype n] [DecidableEq n] (p q : n → ℝ)
    {F : Matrix n n ℝ} (hF : F.IsSymm) : (wardForm p q F).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  unfold wardForm
  rw [hF.apply]
  by_cases h : i = j
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring

theorem survivorrows_form_eq (Q : Matrix V V ℝ) (P : ℝ) (f : V → ℝ) :
    f ⬝ᵥ (P ^ 2 • (1 - Q)) *ᵥ f = P ^ 2 * survivorrowsForm Q f f := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, sub_mulVec, one_mulVec]
  rfl

/-- The row bound for a real eigenvector `c` of `Q` with harmonic extension `h` of `c|_A`. -/
theorem survivorrows_real_row {Q : Matrix V V ℝ} (hsymm : Q.IsSymm) (hpos : ∀ x y, 0 ≤ Q x y)
    (hrow : ∀ x, ∑ y, Q x y = 1) (hker : ∀ f : V → ℝ, Q *ᵥ f = f → ∀ x y, f x = f y)
    {A : Finset V} (hA : A.Nonempty) {P m ε : ℝ} (hm : m ≤ 2)
    (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 2)) (D : Matrix A A ℝ) (hD : D.IsSymm)
    (hlow : ∀ f : V → ℝ, (∀ x, x ∉ A → (Q *ᵥ f) x = f x) →
      (1 + ε)⁻¹ * (f ⬝ᵥ (P ^ 2 • (1 - Q)) *ᵥ f) ≤
        (fun i : A => f i) ⬝ᵥ D *ᵥ fun i : A => f i)
    (hupp : ∀ f : V → ℝ, (∀ x, x ∉ A → (Q *ᵥ f) x = f x) →
      (fun i : A => f i) ⬝ᵥ D *ᵥ (fun i : A => f i) ≤
        (1 - ε)⁻¹ * (f ⬝ᵥ (P ^ 2 • (1 - Q)) *ᵥ f))
    {c h : V → ℝ} (hc : Q *ᵥ c = (1 - m) • c) (hhA : ∀ x ∈ A, h x = c x)
    (hh : ∀ x, x ∉ A → (Q *ᵥ h) x = h x) :
    ∑ i : A, (P ^ 2 * m * c i - (D *ᵥ fun j : A => c j) i) ^ 2 ≤
      8 * P ^ 4 * ∑ x, (c x - h x) ^ 2 + 32 * ε ^ 2 * P ^ 4 * ∑ x, c x ^ 2 := by
  obtain ⟨hε0, hε1⟩ := hε
  have hrestr : (fun j : A => c j) = fun j : A => h j := funext fun j => (hhA j j.2).symm
  -- the difference of the two operators on the boundary values
  set v : A → ℝ := fun i => (D *ᵥ fun j : A => h j) i - P ^ 2 * (h i - (Q *ᵥ h) i) with hv
  obtain ⟨e, heA, he⟩ := survivorrows_exists_ext hsymm hpos hrow hker hA
    fun x => if hx : x ∈ A then v ⟨x, hx⟩ else 0
  have hev : ∀ i : A, e i = v i := fun i => by rw [heA i i.2, dite_eq_left i.2]
  have hsumA : ∀ u : V → ℝ, (∀ x, x ∉ A → u x = 0) → ∑ i : A, u i = ∑ x, u x := fun u hu => by
    rw [Finset.sum_coe_sort A u]
    exact Finset.sum_subset (Finset.subset_univ A) fun x _ hx => hu x hx
  -- the form of the difference on functions which are harmonic off `A`
  let K : (V → ℝ) → (V → ℝ) → ℝ := fun f g =>
    (fun i : A => f i) ⬝ᵥ D *ᵥ (fun i : A => g i) - P ^ 2 * survivorrowsForm Q f g
  have hKabs : ∀ f : V → ℝ, (∀ x, x ∉ A → (Q *ᵥ f) x = f x) →
      |K f f| ≤ 2 * ε * P ^ 2 * survivorrowsForm Q f f := fun f hf => by
    have h1 := hlow f hf
    have h2 := hupp f hf
    rw [survivorrows_form_eq] at h1 h2
    have hB : 0 ≤ P ^ 2 * survivorrowsForm Q f f :=
      mul_nonneg (sq_nonneg P) (survivorrows_form_bounds hsymm hpos hrow f).1
    have h3 : 1 - 2 * ε ≤ (1 + ε)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
    have h4 : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
      rw [← one_div, div_le_iff₀ (by linarith)]; nlinarith
    have h5 := mul_le_mul_of_nonneg_right h3 hB
    have h6 := mul_le_mul_of_nonneg_right h4 hB
    rw [abs_le]
    constructor
    · change _ ≤ _ - _; linarith
    · change _ - _ ≤ _; linarith
  have hDsymm : ∀ f g : A → ℝ, f ⬝ᵥ D *ᵥ g = g ⬝ᵥ D *ᵥ f := fun f g => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hD.eq, dotProduct_comm]
  have hcs : K e h ^ 2 ≤
      (2 * ε * P ^ 2) ^ 2 * (survivorrowsForm Q e e * survivorrowsForm Q h h) := by
    refine survivorrows_form_cs (Kff := K e e) (Kgg := K h h) (Bfg := survivorrowsForm Q e h)
      fun t => ?_
    have h1 : ∀ x, x ∉ A → (Q *ᵥ (t • e + h)) x = (t • e + h) x := fun x hx => by
      simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, he x hx,
        hh x hx]
    have hBexp : survivorrowsForm Q (t • e + h) (t • e + h) =
        t ^ 2 * survivorrowsForm Q e e + 2 * t * survivorrowsForm Q e h +
          survivorrowsForm Q h h := by
      rw [survivorrows_form_add_left, survivorrows_form_smul_left,
        survivorrows_form_symm hsymm e (t • e + h), survivorrows_form_symm hsymm h (t • e + h),
        survivorrows_form_add_left, survivorrows_form_add_left, survivorrows_form_smul_left,
        survivorrows_form_smul_left, survivorrows_form_symm hsymm h e]
      ring
    have hDexp : (fun i : A => (t • e + h) i) ⬝ᵥ D *ᵥ (fun i : A => (t • e + h) i) =
        t ^ 2 * ((fun i : A => e i) ⬝ᵥ D *ᵥ fun i : A => e i) +
          2 * t * ((fun i : A => e i) ⬝ᵥ D *ᵥ fun i : A => h i) +
            (fun i : A => h i) ⬝ᵥ D *ᵥ fun i : A => h i := by
      have h2 : (fun i : A => (t • e + h) i) = t • (fun i : A => e i) + fun i : A => h i := rfl
      rw [h2, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
        hDsymm (fun i : A => h i) (fun i : A => e i)]
      simp only [smul_eq_mul]
      ring
    have h3 := hKabs _ h1
    rw [hBexp] at h3
    have h4 : K (t • e + h) (t • e + h) = t ^ 2 * K e e + 2 * t * K e h + K h h := by
      change _ - _ = _
      rw [hBexp, hDexp]
      change _ = t ^ 2 * (_ - _) + 2 * t * (_ - _) + (_ - _)
      ring
    rwa [h4] at h3
  -- the norm of the difference is the form at `(e, h)`
  have hKv : K e h = ∑ i : A, v i ^ 2 := by
    have h1 : survivorrowsForm Q e h = ∑ i : A, e i * (h i - (Q *ᵥ h) i) :=
      (hsumA (fun x => e x * (h x - (Q *ᵥ h) x)) fun x hx => by
        rw [hh x hx, sub_self, mul_zero]).symm
    change (∑ i : A, e i * (D *ᵥ fun j : A => h j) i) - P ^ 2 * survivorrowsForm Q e h = _
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hev i, hv]
    ring
  have hBe : survivorrowsForm Q e e ≤ 2 * ∑ i : A, v i ^ 2 := by
    refine (survivorrows_dirichlet hsymm hpos hrow heA he).trans
      ((survivorrows_form_bounds hsymm hpos hrow _).2.trans_eq ?_)
    rw [← hsumA _ fun x hx => by rw [dite_eq_right hx]; ring]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [dite_eq_left i.2]
  have hBh : survivorrowsForm Q h h ≤ 2 * ∑ x, c x ^ 2 := by
    have h1 : survivorrowsForm Q c c = m * ∑ x, c x ^ 2 := by
      unfold survivorrowsForm
      rw [hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      ring
    refine (survivorrows_dirichlet hsymm hpos hrow hhA hh).trans (h1.trans_le ?_)
    exact mul_le_mul_of_nonneg_right hm (Finset.sum_nonneg fun x _ => sq_nonneg _)
  have hBh0 := (survivorrows_form_bounds hsymm hpos hrow h).1
  have hv0 : 0 ≤ ∑ i : A, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hvle : ∑ i : A, v i ^ 2 ≤ 16 * ε ^ 2 * P ^ 4 * ∑ x, c x ^ 2 := by
    rw [hKv] at hcs
    have h1 : (∑ i : A, v i ^ 2) ^ 2 ≤
        (∑ i : A, v i ^ 2) * (16 * ε ^ 2 * P ^ 4 * ∑ x, c x ^ 2) := by
      calc (∑ i : A, v i ^ 2) ^ 2
          ≤ (2 * ε * P ^ 2) ^ 2 * (survivorrowsForm Q e e * survivorrowsForm Q h h) := hcs
        _ ≤ (2 * ε * P ^ 2) ^ 2 * ((2 * ∑ i : A, v i ^ 2) * (2 * ∑ x, c x ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hBe hBh hBh0 (mul_nonneg zero_le_two hv0)) (sq_nonneg _)
        _ = (∑ i : A, v i ^ 2) * (16 * ε ^ 2 * P ^ 4 * ∑ x, c x ^ 2) := by ring
    rcases hv0.eq_or_lt with h0 | h0
    · rw [← h0]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
    · rw [sq] at h1
      exact le_of_mul_le_mul_left h1 h0
  -- the error of the harmonic extension
  have hw : ∑ i : A, (P ^ 2 * ((c i - h i) - (Q *ᵥ (c - h)) i)) ^ 2 ≤
      4 * P ^ 4 * ∑ x, (c x - h x) ^ 2 := by
    have h1 := survivorrows_laplacian_sq hsymm hpos hrow (c - h)
    have h2 : ∑ i : A, ((c - h) i - (Q *ᵥ (c - h)) i) ^ 2 ≤
        ∑ x, ((c - h) x - (Q *ᵥ (c - h)) x) ^ 2 := by
      rw [Finset.sum_coe_sort A fun x => ((c - h) x - (Q *ᵥ (c - h)) x) ^ 2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ => sq_nonneg _
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity : (0 : ℝ) ≤ P ^ 4)
    calc _ = P ^ 4 * ∑ i : A, ((c - h) i - (Q *ᵥ (c - h)) i) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
      _ ≤ _ := h3
      _ = _ := by simp only [Pi.sub_apply]; ring
  have hsplit : ∀ i : A, (P ^ 2 * m * c i - (D *ᵥ fun j : A => c j) i) ^ 2 ≤
      2 * (P ^ 2 * ((c i - h i) - (Q *ᵥ (c - h)) i)) ^ 2 + 2 * v i ^ 2 := fun i => by
    have h1 : P ^ 2 * m * c i - (D *ᵥ fun j : A => c j) i =
        P ^ 2 * ((c i - h i) - (Q *ᵥ (c - h)) i) - v i := by
      rw [hrestr, hv, mulVec_sub, hc]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    nlinarith [sq_nonneg (P ^ 2 * ((c i - h i) - (Q *ᵥ (c - h)) i) + v i)]
  refine (Finset.sum_le_sum fun i _ => hsplit i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

end Ward

/-- The averaged bound for the characteristic functions of the active rows: the form comparison
with the harmonic extension across `Aᶜ` controls `φᵢ - (1 - m)` in the mean square. -/
theorem prop_3_4_1_proof {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ)
    (hsymm : Q.IsSymm) (hpos : ∀ x y, 0 ≤ Q x y) (hrow : ∀ x, ∑ y, Q x y = 1)
    (hker : ∀ f : V → ℝ, Q *ᵥ f = f → ∀ x y, f x = f y) (A : Finset V) (hA : A.Nonempty)
    (P m ε ρ : ℝ) (hP : 0 < P) (hm : m ∈ Set.Icc (0 : ℝ) 2) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 2))
    (χ : V → ℂ) (hχ : ∀ x, ‖χ x‖ = 1)
    (hQχ : Q.map Complex.ofReal *ᵥ χ = ((1 - m : ℝ) : ℂ) • χ)
    (p q : A → ℝ) (F : Matrix A A ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hF : F.IsSymm) (hFpos : ∀ i j, 0 ≤ F i j) (hward : F *ᵥ p = q)
    (hpq : ∀ i, |p i * q i - P ^ 2| ≤ ρ * P ^ 2)
    (hlow : ∀ f : V → ℝ, (∀ x, x ∉ A → (Q *ᵥ f) x = f x) →
      (1 + ε)⁻¹ * (f ⬝ᵥ (P ^ 2 • (1 - Q)) *ᵥ f) ≤
        (fun i : A => f i) ⬝ᵥ wardForm p q F *ᵥ fun i : A => f i)
    (hupp : ∀ f : V → ℝ, (∀ x, x ∉ A → (Q *ᵥ f) x = f x) →
      (fun i : A => f i) ⬝ᵥ wardForm p q F *ᵥ (fun i : A => f i) ≤
        (1 - ε)⁻¹ * (f ⬝ᵥ (P ^ 2 • (1 - Q)) *ᵥ f)) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : A,
        ‖∑ j : A, ((F i j * p j / q i : ℝ) : ℂ) * (χ j / χ i) - ((1 - m : ℝ) : ℂ)‖ ^ 2 ≤
      64 * (ε ^ 2 + ((Aᶜ.card : ℝ) / Fintype.card V)) + 8 * ρ ^ 2 := by
  have hD := survivorrows_ward_symm p q hF
  -- the real and imaginary parts of `χ`
  have hre : Q *ᵥ (fun x => (χ x).re) = (1 - m) • fun x => (χ x).re := by
    funext x
    have h := congrArg Complex.re (congrFun hQχ x)
    simpa [mulVec, dotProduct, Complex.re_sum] using h
  have him : Q *ᵥ (fun x => (χ x).im) = (1 - m) • fun x => (χ x).im := by
    funext x
    have h := congrArg Complex.im (congrFun hQχ x)
    simpa [mulVec, dotProduct, Complex.im_sum] using h
  have hχsq : ∀ x, (χ x).re ^ 2 + (χ x).im ^ 2 = 1 := fun x => by
    have h := Complex.sq_norm (χ x)
    rw [hχ x, Complex.normSq_apply] at h
    nlinarith
  obtain ⟨h₁, h₁A, hh₁⟩ := survivorrows_exists_ext hsymm hpos hrow hker hA fun x => (χ x).re
  obtain ⟨h₂, h₂A, hh₂⟩ := survivorrows_exists_ext hsymm hpos hrow hker hA fun x => (χ x).im
  have hmax := survivorrows_max_sq hsymm hpos hrow hker hA hh₁ hh₂ fun x hx => by
    rw [h₁A x hx, h₂A x hx, hχsq x]
  have hr₁ := survivorrows_real_row hsymm hpos hrow hker hA hm.2 hε _ hD hlow hupp hre h₁A hh₁
  have hr₂ := survivorrows_real_row hsymm hpos hrow hker hA hm.2 hε _ hD hlow hupp him h₂A hh₂
  -- the two error sums
  have hw : ∑ x, ((χ x).re - h₁ x) ^ 2 + ∑ x, ((χ x).im - h₂ x) ^ 2 ≤ 4 * (Aᶜ.card : ℝ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ x ∈ Finset.univ, x ∉ Aᶜ →
        ((χ x).re - h₁ x) ^ 2 + ((χ x).im - h₂ x) ^ 2 = 0 := fun x _ hx => by
      have hxA : x ∈ A := by simpa using hx
      rw [h₁A x hxA, h₂A x hxA]; ring
    rw [← Finset.sum_subset (Finset.subset_univ Aᶜ) h1]
    refine (Finset.sum_le_card_nsmul Aᶜ _ 4 fun x _ => ?_).trans_eq ?_
    · nlinarith [hχsq x, hmax x, sq_nonneg ((χ x).re + h₁ x), sq_nonneg ((χ x).im + h₂ x)]
    · rw [nsmul_eq_mul, mul_comm]
  have hone : ∑ x, (χ x).re ^ 2 + ∑ x, (χ x).im ^ 2 = Fintype.card V := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => hχsq x]
    simp
  -- the pointwise row identity
  have hrowbound : ∀ i : A,
      P ^ 4 * ‖∑ j : A, ((F i j * p j / q i : ℝ) : ℂ) * (χ j / χ i) - ((1 - m : ℝ) : ℂ)‖ ^ 2 ≤
        2 * ((P ^ 2 * m * (χ i).re - (wardForm p q F *ᵥ fun j : A => (χ j).re) i) ^ 2 +
          (P ^ 2 * m * (χ i).im - (wardForm p q F *ᵥ fun j : A => (χ j).im) i) ^ 2) +
            8 * ρ ^ 2 * P ^ 4 := by
    intro i
    set φ : ℂ := ∑ j : A, ((F i j * p j / q i : ℝ) : ℂ) * (χ j / χ i) with hφ
    set X : ℂ := (P ^ 2 * m : ℝ) * χ i - (p i * q i : ℝ) * χ i * (1 - φ) with hX
    have hχ0 : χ i ≠ 0 := fun h0 => by have := hχ i; rw [h0, norm_zero] at this; norm_num at this
    have hq0 : (q i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hq i).ne'
    have hφ1 : ‖φ‖ ≤ 1 := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ j : A, ‖((F i j * p j / q i : ℝ) : ℂ) * (χ j / χ i)‖ = F i j * p j / q i :=
        fun j => by
          rw [norm_mul, norm_div, hχ, hχ, Complex.norm_real, Real.norm_eq_abs, div_one, mul_one]
          exact abs_of_nonneg (div_nonneg (mul_nonneg (hFpos i j) (hp j).le) (hq i).le)
      rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.sum_div]
      have h2 : ∑ j, F i j * p j = q i := congrFun hward i
      rw [h2, div_self (hq i).ne']
    have hφ2 : (p i * q i : ℝ) * χ i * φ = (p i : ℂ) * ∑ j : A, ((F i j * p j : ℝ) : ℂ) * χ j := by
      rw [hφ, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      field_simp
    have hXeq : X = (P ^ 2 * m : ℝ) * χ i -
        ((p i * q i : ℝ) * χ i - (p i : ℂ) * ∑ j : A, ((F i j * p j : ℝ) : ℂ) * χ j) := by
      rw [hX, ← hφ2]; ring
    have hXre : X.re = P ^ 2 * m * (χ i).re - (wardForm p q F *ᵥ fun j : A => (χ j).re) i := by
      rw [hXeq, survivorrows_ward_apply, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
      simp only [Complex.re_ofReal_mul]
    have hXim : X.im = P ^ 2 * m * (χ i).im - (wardForm p q F *ᵥ fun j : A => (χ j).im) i := by
      rw [hXeq, survivorrows_ward_apply, Complex.sub_im, Complex.sub_im, Complex.im_ofReal_mul,
        Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_sum]
      simp only [Complex.im_ofReal_mul]
    have hXsq : ‖X‖ ^ 2 = X.re ^ 2 + X.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hXre, ← hXim, ← hXsq]
    have hmain : ((P ^ 2 : ℝ) : ℂ) * χ i * (φ - ((1 - m : ℝ) : ℂ)) =
        X + ((p i * q i - P ^ 2 : ℝ) : ℂ) * χ i * (1 - φ) := by
      rw [hX]; push_cast; ring
    have hnorm : P ^ 2 * ‖φ - ((1 - m : ℝ) : ℂ)‖ ≤ ‖X‖ + 2 * (ρ * P ^ 2) := by
      have h1 := congrArg norm hmain
      rw [norm_mul, norm_mul, hχ, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg P)] at h1
      rw [h1]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, norm_mul, hχ, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_comm 2]
      have h2 : ‖1 - φ‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
      exact mul_le_mul (hpq i) h2 (norm_nonneg _) ((abs_nonneg _).trans (hpq i))
    have h0 : 0 ≤ P ^ 2 * ‖φ - ((1 - m : ℝ) : ℂ)‖ := by positivity
    have h3 := pow_le_pow_left₀ h0 hnorm 2
    nlinarith [sq_nonneg (‖X‖ - 2 * (ρ * P ^ 2))]
  -- the sum over the rows
  have hcard : (0 : ℝ) < Fintype.card V := by
    obtain ⟨a, _⟩ := hA
    exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  have hAcard : (A.card : ℝ) ≤ Fintype.card V := by exact_mod_cast A.card_le_univ
  have hP4 : 0 < P ^ 4 := by positivity
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset A)) => hrowbound i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum
  have hρ : (A.card : ℝ) * (8 * ρ ^ 2 * P ^ 4) ≤ Fintype.card V * (8 * ρ ^ 2 * P ^ 4) :=
    mul_le_mul_of_nonneg_right hAcard (by positivity)
  have hw' := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 16 * P ^ 4)
  have hfin : P ^ 4 * ∑ i : A,
      ‖∑ j : A, ((F i j * p j / q i : ℝ) : ℂ) * (χ j / χ i) - ((1 - m : ℝ) : ℂ)‖ ^ 2 ≤
        P ^ 4 * (Fintype.card V *
          (64 * (ε ^ 2 + ((Aᶜ.card : ℝ) / Fintype.card V)) + 8 * ρ ^ 2)) := by
    have h1 : P ^ 4 * ((Fintype.card V : ℝ) *
        (64 * (ε ^ 2 + ((Aᶜ.card : ℝ) / Fintype.card V)) + 8 * ρ ^ 2)) =
        64 * ε ^ 2 * P ^ 4 * Fintype.card V + 64 * P ^ 4 * Aᶜ.card +
          Fintype.card V * (8 * ρ ^ 2 * P ^ 4) := by
      field_simp
    rw [h1, ← hone]
    rw [← hone] at hρ
    linarith
  rw [inv_mul_le_iff₀ hcard]
  exact le_of_mul_le_mul_left hfin hP4

end AndersonDiffusion
