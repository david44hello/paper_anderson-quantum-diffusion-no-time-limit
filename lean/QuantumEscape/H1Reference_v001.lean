-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import AndersonAC.AgentS78.Construction.StagePhasePkgBase
public import AndersonAC.AgentS78.Construction.PrefixSteps
@[expose] public section
/- The comparison with the explicit reference form (Lemma 3.2(1) of the paper).
   The affine steps of all stages telescope. The run is Yao Xu's, see the source notices. -/
open Finset
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace AndersonAC.AgentS78
open AndersonAC.S78

/-- The reference form `tau X_init + (1 - tau) p_init^{-2}`. -/
def refForm (d m : ℕ) (E t₀ : ℝ) (ρ : ℂ) (τ : ℝ) (y : Torus d m → ℝ) : ℝ :=
  τ * inverseEnergy Finset.univ (endpointEnergy (initialEndpoint d m E t₀ ρ) (fun _ => ρ) t₀) y +
    (1 - τ) * ((∑ i, y i ^ 2) / ρ.im ^ 2)

/-! ## Scales -/

theorem stageScale_half [AndersonAC.S78.Ratio] {u : ℝ} (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1) {n m : ℕ}
    (h : n + 1 ≤ m) : stageScale u (n + 1) m ≤ 1 / 2 * stageScale u n m := by
  have hu0 : 0 < u := lt_trans (by norm_num) hu.1
  have hfirst : u / (4 : ℝ) ^ (n + 1) = 1 / 4 * (u / (4 : ℝ) ^ n) := by
    rw [pow_succ]; field_simp
  have hterm := kappa_term_le_next hu0 h
  have hpos : 0 < u / (4 : ℝ) ^ n := by positivity
  unfold stageScale
  rw [hfirst]
  linarith

/-- For a power `a > 0`, and `u` in `(1/4, 1]`, the sum of the powers of the scales from one stage up to at
most the last stage `m` is at most a constant times the first one. The constant depends only on `a`. -/
theorem scale_power_sum (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ [AndersonAC.S78.Ratio], ∀ (m n₀ k : ℕ) (u : ℝ), u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      n₀ ≤ k → k ≤ m →
      ∑ n ∈ Finset.Ico n₀ k, stageScale u n m ^ a ≤ C * stageScale u n₀ m ^ a := by
  set q : ℝ := (1 / 2 : ℝ) ^ a with hq
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have h1q : 0 < 1 - q := by linarith
  refine ⟨(1 - q)⁻¹, inv_pos.mpr h1q, ?_⟩
  intro _ m n₀ k u hu hk hkm
  have key : (1 - q) * ∑ n ∈ Finset.Ico n₀ k, stageScale u n m ^ a + stageScale u k m ^ a ≤
      stageScale u n₀ m ^ a := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hstep : stageScale u (k + 1) m ^ a ≤ q * stageScale u k m ^ a := by
        have hpos := stageScale_pos' hu k m
        calc stageScale u (k + 1) m ^ a ≤ (1 / 2 * stageScale u k m) ^ a :=
              Real.rpow_le_rpow (stageScale_pos' hu _ _).le (stageScale_half hu hkm) ha.le
          _ = q * stageScale u k m ^ a := by rw [Real.mul_rpow (by norm_num) hpos.le]
      rw [Finset.sum_Ico_succ_top hk]
      have := ih (by omega)
      nlinarith
  have hlast : 0 ≤ stageScale u k m ^ a := Real.rpow_nonneg (stageScale_pos' hu _ _).le _
  rw [inv_mul_eq_div, le_div_iff₀ h1q]
  linarith

/-! ## One step of the telescoping, for real numbers -/

theorem ref_step {X X' S' X₀ S₀ θ τ ε a : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hτ0 : 0 ≤ τ)
    (hX₀ : 0 ≤ X₀) (hS₀ : 0 ≤ S₀) (hτ1 : τ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ha0 : 0 ≤ a)
    (ha : a ≤ 1 / 2)
    (hX : (1 - a) * (τ * X₀ + (1 - τ) * S₀) ≤ X ∧ X ≤ (1 + 2 * a) * (τ * X₀ + (1 - τ) * S₀))
    (hS : (1 - a) * S₀ ≤ S' ∧ S' ≤ (1 + 2 * a) * S₀)
    (hstep : (1 - ε) * (θ * X + (1 - θ) * S') ≤ X' ∧ X' ≤ (1 + ε) * (θ * X + (1 - θ) * S')) :
    (1 - (a + ε)) * (θ * τ * X₀ + (1 - θ * τ) * S₀) ≤ X' ∧
      X' ≤ (1 + 2 * (a + ε)) * (θ * τ * X₀ + (1 - θ * τ) * S₀) := by
  set T := θ * τ * X₀ + (1 - θ * τ) * S₀ with hT
  have hθτ : θ * τ ≤ 1 := by nlinarith
  have hT0 : 0 ≤ T := by
    have : 0 ≤ 1 - θ * τ := by linarith
    positivity
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hsplit : θ * (τ * X₀ + (1 - τ) * S₀) + (1 - θ) * S₀ = T := by rw [hT]; ring
  have hlo : (1 - a) * T ≤ θ * X + (1 - θ) * S' := by
    have h1 := mul_le_mul_of_nonneg_left hX.1 hθ0
    have h2 := mul_le_mul_of_nonneg_left hS.1 h1θ
    calc (1 - a) * T = θ * ((1 - a) * (τ * X₀ + (1 - τ) * S₀)) + (1 - θ) * ((1 - a) * S₀) := by
          rw [← hsplit]; ring
      _ ≤ _ := add_le_add h1 h2
  have hhi : θ * X + (1 - θ) * S' ≤ (1 + 2 * a) * T := by
    have h1 := mul_le_mul_of_nonneg_left hX.2 hθ0
    have h2 := mul_le_mul_of_nonneg_left hS.2 h1θ
    calc θ * X + (1 - θ) * S'
        ≤ θ * ((1 + 2 * a) * (τ * X₀ + (1 - τ) * S₀)) + (1 - θ) * ((1 + 2 * a) * S₀) :=
          add_le_add h1 h2
      _ = (1 + 2 * a) * T := by rw [← hsplit]; ring
  constructor
  · refine le_trans ?_ hstep.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by linarith))
    have : 0 ≤ a * ε * T := by positivity
    nlinarith
  · refine hstep.2.trans ?_
    refine (mul_le_mul_of_nonneg_left hhi (by linarith)).trans ?_
    have : 0 ≤ (1 - 2 * a) * ε * T := by
      have : 0 ≤ 1 - 2 * a := by linarith
      positivity
    nlinarith

/-- Two dampings that are close have close weights. -/
theorem weight_close {cP CP η p q x : ℝ} (hcP : 0 < cP) (hp : cP ≤ p) (hq : cP ≤ q) (hpC : p ≤ CP)
    (hqC : q ≤ CP) (hpq : |q - p| ≤ η) (hx : 0 ≤ x) :
    (1 - 2 * CP / cP ^ 2 * η) * (x / p ^ 2) ≤ x / q ^ 2 ∧
      x / q ^ 2 ≤ (1 + 2 * CP / cP ^ 2 * η) * (x / p ^ 2) := by
  have hp0 : 0 < p := hcP.trans_le hp
  have hq0 : 0 < q := hcP.trans_le hq
  have hη : 0 ≤ η := (abs_nonneg _).trans hpq
  have hCP : 0 < CP := hp0.trans_le hpC
  have hrel : |p ^ 2 / q ^ 2 - 1| ≤ 2 * CP / cP ^ 2 * η := by
    have h1 : p ^ 2 / q ^ 2 - 1 = (p - q) * ((p + q) / q ^ 2) := by field_simp; ring
    rw [h1, abs_mul, abs_sub_comm, abs_of_pos (show 0 < (p + q) / q ^ 2 by positivity)]
    have h2 : (p + q) / q ^ 2 ≤ 2 * CP / cP ^ 2 :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) (pow_le_pow_left₀ hcP.le hq 2)
    calc |q - p| * ((p + q) / q ^ 2) ≤ η * (2 * CP / cP ^ 2) :=
          mul_le_mul hpq h2 (by positivity) hη
      _ = _ := by ring
  have hx2 : x / q ^ 2 = p ^ 2 / q ^ 2 * (x / p ^ 2) := by field_simp
  have hxp : 0 ≤ x / p ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp hrel
  rw [hx2]
  constructor <;> apply mul_le_mul_of_nonneg_right _ hxp <;> linarith

/-! ## The telescoping along a history -/

/-- A history ends in histories of all its earlier stages. -/
theorem hist_prefix [AndersonAC.S78.Ratio] {d m n₀ k : ℕ} {u E C : ℝ} {ρ : ℂ}
    {state : ℕ → Endpoint (Torus d m)} {r : ℕ → Torus d m → ℂ}
    (h0 : state n₀ = initialEndpoint d m E (stageScale u n₀ m) ρ) (hr0 : r n₀ = fun _ => ρ)
    (h : (∀ n, n₀ ≤ n → n < k → Nonempty (StageStep d m C (stageScale u n m)
        (stageScale u (n + 1) m) (state n) (state (n + 1)) (r n) (r (n + 1)))) ∧
      (∀ n, n₀ ≤ n → n ≤ k → IsDampedEndpoint (state n) (r n) (stageScale u n m)) ∧
      (∀ n, n₀ ≤ n → n ≤ k → ∀ i ∈ (state n).active, (state n).g i i = r n i) ∧
      (∀ n, n₀ ≤ n → n ≤ k → ∀ i,
        rowFour (normalizedInverse (state n) (stageScale u n m)) i ≤ stageScale u n m ^ (1 + delta)) ∧
      (∀ n, n₀ ≤ n → n ≤ k →
        constantKernel (state n).active (endpointEnergy (state n) (r n) (stageScale u n m))) ∧
      (∀ n, n₀ ≤ n → n ≤ k → Fintype.card (Torus d m) ≤ 2 * (state n).active.card) ∧
      (∀ n, n₀ ≤ n → n ≤ k → ∀ y z,
        physicalDistance d m y z / 2 - stageScale u n m ^ (-1.03 : ℝ) ≤
          terminalDistance (nnGraph d m) (Finset.univ \ (state n).active) y z))
    {n : ℕ} (hn : n ≤ k) : BoundaryHist n₀ u E ρ C n (state n) (r n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨state, r, h0, hr0, rfl, rfl, fun j a b => h1 j a (by omega), fun j a b => h2 j a (by omega),
    fun j a b => h3 j a (by omega), fun j a b => h4 j a (by omega), fun j a b => h5 j a (by omega),
    fun j a b => h6 j a (by omega), fun j a b => h7 j a (by omega)⟩

/-- **The affine maps telescope.** All constants come before the ratio, the volume and the energy.
The first part sums the resets, the last part compares the weights. -/
theorem hist_reference {cP CP C : ℝ} (hcP : 0 < cP) (hCP : cP ≤ CP) (hC : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ [AndersonAC.S78.Ratio], ∀ {d m : ℕ} (n₀ k : ℕ) (u E : ℝ) (ρ : ℂ)
      (s : Endpoint (Torus d m)) (rk : Torus d m → ℂ),
      u ∈ Set.Ioc (1 / 4 : ℝ) 1 → 1 ≤ n₀ → n₀ ≤ k → k ≤ m →
      C * stageScale u n₀ m ^ (0.10 * delta) ≤ 1 / 4 →
      B * stageScale u n₀ m ^ (0.10 * delta) ≤ 1 / 2 →
      (∀ (k : ℕ) (s : Endpoint (Torus d m)) (rk : Torus d m → ℂ), n₀ ≤ k → k ≤ m →
        BoundaryHist n₀ u E ρ C k s rk → ∀ i ∈ s.active, cP ≤ (rk i).im ∧ (rk i).im ≤ CP) →
      BoundaryHist n₀ u E ρ C k s rk →
      (cP ≤ ρ.im ∧ ρ.im ≤ CP) ∧
      (∀ i, ‖rk i - ρ‖ ≤ B * stageScale u n₀ m ^ (0.35 * delta)) ∧
      ∀ y, neutral s.active y →
        ((1 - B * stageScale u n₀ m ^ (0.10 * delta)) *
            refForm d m E (stageScale u n₀ m) ρ (stageScale u k m / stageScale u n₀ m) y ≤
              Xof s rk (stageScale u k m) y ∧
          Xof s rk (stageScale u k m) y ≤ (1 + 2 * (B * stageScale u n₀ m ^ (0.10 * delta))) *
            refForm d m E (stageScale u n₀ m) ρ (stageScale u k m / stageScale u n₀ m) y) ∧
        ((1 - B * stageScale u n₀ m ^ (0.10 * delta)) * ((∑ i, y i ^ 2) / ρ.im ^ 2) ≤
            ∑ i ∈ s.active, y i ^ 2 / (rk i).im ^ 2 ∧
          ∑ i ∈ s.active, y i ^ 2 / (rk i).im ^ 2 ≤
            (1 + 2 * (B * stageScale u n₀ m ^ (0.10 * delta))) * ((∑ i, y i ^ 2) / ρ.im ^ 2)) := by
  obtain ⟨B₁, hB₁, hsum₁⟩ := scale_power_sum (0.35 * delta) (by norm_num [delta])
  obtain ⟨B₂, hB₂, hsum₂⟩ := scale_power_sum (0.10 * delta) (by norm_num [delta])
  have hCP0 : 0 < CP := hcP.trans_le hCP
  set c := 2 * CP / cP ^ 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c * B₁ + (8 * C + 4) * B₂ + B₁ + 1, by
    have : 0 < c * B₁ + (8 * C + 4) * B₂ + B₁ := by positivity
    linarith, ?_⟩
  intro _ d m n₀ k u E ρ s rk hu hn₀ hk hkm hsmall hsmallB hbroad hist
  set B := c * B₁ + (8 * C + 4) * B₂ + B₁ + 1 with hB
  set t₀ := stageScale u n₀ m with ht₀
  have ht₀pos : 0 < t₀ := stageScale_pos' hu _ _
  have ht₀one : t₀ ≤ 1 := stageScale_le_one hu hn₀ (by omega)
  have hpow : t₀ ^ (0.35 * delta) ≤ t₀ ^ (0.10 * delta) :=
    Real.rpow_le_rpow_of_exponent_ge ht₀pos ht₀one (by norm_num [delta])
  have hp1 : 0 ≤ t₀ ^ (0.35 * delta) := Real.rpow_nonneg ht₀pos.le _
  have hp2 : 0 ≤ t₀ ^ (0.10 * delta) := Real.rpow_nonneg ht₀pos.le _
  -- the resets
  have hreset : ∀ (n : ℕ) (s : Endpoint (Torus d m)) (rn : Torus d m → ℂ), n₀ ≤ n → n ≤ m → BoundaryHist n₀ u E ρ C n s rn →
      ∀ i, ‖rn i - ρ‖ ≤ B₁ * t₀ ^ (0.35 * delta) := by
    intro n s rn h1 h2 hh
    refine broad_of_hist hh h1 _ (le_trans ?_ (hsum₁ m n₀ n u hu h1 h2))
    exact Finset.sum_le_sum fun j hj => Real.rpow_le_rpow (stageScale_pos' hu _ _).le
      (stageScale_anti hu m (Nat.le_succ j)) (by norm_num [delta])
  have hist' := hist
  obtain ⟨state, r, h0, hr0, hk1, hk2, hfacts⟩ := hist
  have hpre : ∀ n, n ≤ k → BoundaryHist n₀ u E ρ C n (state n) (r n) := fun n hn =>
    hist_prefix h0 hr0 hfacts hn
  have hρ : cP ≤ ρ.im ∧ ρ.im ≤ CP := by
    have h := hbroad n₀ _ _ le_rfl (hk.trans hkm) (hpre n₀ hk) (fun _ => 0)
      (by rw [h0]; exact Finset.mem_univ _)
    rwa [hr0] at h
  have hρ0 : 0 < ρ.im := hcP.trans_le hρ.1
  -- the weights of all stages
  have hweight : ∀ (n : ℕ) (s : Endpoint (Torus d m)) (rn : Torus d m → ℂ), n₀ ≤ n → n ≤ m → BoundaryHist n₀ u E ρ C n s rn →
      ∀ A : Finset (Torus d m), A ⊆ s.active → ∀ y : Torus d m → ℝ, (∀ i ∉ A, y i = 0) →
      (1 - c * B₁ * t₀ ^ (0.10 * delta)) * ((∑ i, y i ^ 2) / ρ.im ^ 2) ≤
          ∑ i ∈ A, y i ^ 2 / (rn i).im ^ 2 ∧
        ∑ i ∈ A, y i ^ 2 / (rn i).im ^ 2 ≤
          (1 + c * B₁ * t₀ ^ (0.10 * delta)) * ((∑ i, y i ^ 2) / ρ.im ^ 2) := by
    intro n s rn h1 h2 hh A hA y hy
    have hall : ∑ i, y i ^ 2 = ∑ i ∈ A, y i ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ A) fun i _ hi => by simp [hy i hi]).symm
    have hterm : ∀ i ∈ A, (1 - c * B₁ * t₀ ^ (0.10 * delta)) * (y i ^ 2 / ρ.im ^ 2) ≤
          y i ^ 2 / (rn i).im ^ 2 ∧
        y i ^ 2 / (rn i).im ^ 2 ≤ (1 + c * B₁ * t₀ ^ (0.10 * delta)) * (y i ^ 2 / ρ.im ^ 2) := by
      intro i hi
      have hb := hbroad n s rn h1 h2 hh i (hA hi)
      have hdist : |(rn i).im - ρ.im| ≤ B₁ * t₀ ^ (0.10 * delta) := by
        have h3 := hreset n s rn h1 h2 hh i
        have h4 : |(rn i - ρ).im| ≤ ‖rn i - ρ‖ := Complex.abs_im_le_norm _
        rw [Complex.sub_im] at h4
        exact (h4.trans h3).trans (mul_le_mul_of_nonneg_left hpow hB₁.le)
      have h := weight_close hcP hρ.1 hb.1 hρ.2 hb.2 hdist (sq_nonneg (y i))
      rw [← hc, ← mul_assoc] at h
      exact h
    rw [hall, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i hi => (hterm i hi).1, Finset.sum_le_sum fun i hi => (hterm i hi).2⟩
  -- the affine steps
  have hst := hfacts.1
  have H := prefix_of_steps hu hC hn₀ hkm state r hsmall (fun n h1 h2 => (hst n h1 h2).some)
    hfacts.2.1 hfacts.2.2.1 hfacts.2.2.2.1 hfacts.2.2.2.2.1 hfacts.2.2.2.2.2.1 hfacts.2.2.2.2.2.2
  have hnest : ∀ n, n₀ ≤ n → n < k → (state (n + 1)).active ⊆ (state n).active := fun n h1 h2 =>
    (stage_step_fields (hst n h1 h2).some hC (stageScale_pos' hu _ _)
      (stageScale_anti hu m (Nat.le_succ n)) (stageScale_le_one hu (hn₀.trans h1) (by omega))
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (stageScale_pos' hu _ _).le
        (stageScale_anti hu m h1) (by norm_num [delta])) (by linarith)).trans hsmall)).1
  have hstep : ∀ n, n₀ ≤ n → n < k → ∀ y, neutral (state (n + 1)).active y →
      (1 - (8 * C + 4) * stageScale u n m ^ (0.10 * delta)) *
          (stageScale u (n + 1) m / stageScale u n m * Xof (state n) (r n) (stageScale u n m) y +
            (1 - stageScale u (n + 1) m / stageScale u n m) *
              ∑ i ∈ (state (n + 1)).active, y i ^ 2 / (r n i).im ^ 2) ≤
          Xof (state (n + 1)) (r (n + 1)) (stageScale u (n + 1) m) y ∧
        Xof (state (n + 1)) (r (n + 1)) (stageScale u (n + 1) m) y ≤
          (1 + (8 * C + 4) * stageScale u n m ^ (0.10 * delta)) *
          (stageScale u (n + 1) m / stageScale u n m * Xof (state n) (r n) (stageScale u n m) y +
            (1 - stageScale u (n + 1) m / stageScale u n m) *
              ∑ i ∈ (state (n + 1)).active, y i ^ 2 / (r n i).im ^ 2) := by
    intro n h1 h2 y hy
    have F := stage_step_fields (hst n h1 h2).some hC (stageScale_pos' hu _ _)
      (stageScale_anti hu m (Nat.le_succ n)) (stageScale_le_one hu (hn₀.trans h1) (by omega))
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (stageScale_pos' hu _ _).le
        (stageScale_anti hu m h1) (by norm_num [delta])) (by linarith)).trans hsmall)
    exact F.2.2.2 y hy
  -- the accumulated error
  let err : ℕ → ℝ := fun n => c * B₁ * t₀ ^ (0.10 * delta) +
    (8 * C + 4) * ∑ j ∈ Finset.Ico n₀ n, stageScale u j m ^ (0.10 * delta)
  have herr0 : ∀ n, 0 ≤ err n := fun n => by
    have : 0 ≤ ∑ j ∈ Finset.Ico n₀ n, stageScale u j m ^ (0.10 * delta) :=
      Finset.sum_nonneg fun j _ => Real.rpow_nonneg (stageScale_pos' hu _ _).le _
    positivity
  have herrB : ∀ n, n₀ ≤ n → n ≤ k → err n ≤ B * t₀ ^ (0.10 * delta) := fun n h1 h2 => by
    have h3 := hsum₂ m n₀ n u hu h1 (by omega)
    have h4 : (8 * C + 4) * ∑ j ∈ Finset.Ico n₀ n, stageScale u j m ^ (0.10 * delta) ≤
        (8 * C + 4) * (B₂ * t₀ ^ (0.10 * delta)) := mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : 0 ≤ (B₁ + 1) * t₀ ^ (0.10 * delta) := by positivity
    have h6 : B * t₀ ^ (0.10 * delta) = c * B₁ * t₀ ^ (0.10 * delta) +
        (8 * C + 4) * (B₂ * t₀ ^ (0.10 * delta)) + (B₁ + 1) * t₀ ^ (0.10 * delta) := by rw [hB]; ring
    change c * B₁ * t₀ ^ (0.10 * delta) + _ ≤ _
    linarith
  have hcB : c * B₁ * t₀ ^ (0.10 * delta) ≤ B * t₀ ^ (0.10 * delta) := by
    have := herrB n₀ le_rfl hk
    simpa [err] using this
  have hX₀ : ∀ y, 0 ≤ inverseEnergy Finset.univ
      (endpointEnergy (initialEndpoint d m E t₀ ρ) (fun _ => ρ) t₀) y := fun y =>
    inverseEnergy_nonneg_zero _ _ (endpointEnergy_zero _ _ _) y
  have hS₀ : ∀ y : Torus d m → ℝ, 0 ≤ (∑ i, y i ^ 2) / ρ.im ^ 2 := fun y =>
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
  have key : ∀ n, n₀ ≤ n → n ≤ k → ∀ y, neutral (state n).active y →
      (1 - err n) * refForm d m E t₀ ρ (stageScale u n m / t₀) y ≤
          Xof (state n) (r n) (stageScale u n m) y ∧
        Xof (state n) (r n) (stageScale u n m) y ≤
          (1 + 2 * err n) * refForm d m E t₀ ρ (stageScale u n m / t₀) y := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _ y _
      have hXeq : Xof (state n₀) (r n₀) (stageScale u n₀ m) y =
          refForm d m E t₀ ρ (stageScale u n₀ m / t₀) y := by
        rw [← ht₀, div_self ht₀pos.ne', h0, hr0]
        unfold refForm Xof
        rw [one_mul, sub_self, zero_mul, add_zero]
        rfl
      have hpos : 0 ≤ refForm d m E t₀ ρ (stageScale u n₀ m / t₀) y := by
        rw [← hXeq]; exact Xof_nonneg _ _ _ _
      rw [hXeq]
      have := herr0 n₀
      constructor <;> nlinarith
    | succ n hn ih =>
      intro hnk y hy
      have hy' : neutral (state n).active y := neutral_mono (hnest n hn (by omega)) hy
      have hih := ih (by omega) y hy'
      have htn := stageScale_pos' hu n m
      have htn' := stageScale_pos' hu (n + 1) m
      have hθ0 : 0 ≤ stageScale u (n + 1) m / stageScale u n m := by positivity
      have hθ1 : stageScale u (n + 1) m / stageScale u n m ≤ 1 :=
        (div_le_one htn).mpr (stageScale_anti hu m (Nat.le_succ n))
      have hτ0 : 0 ≤ stageScale u n m / t₀ := by positivity
      have hτ1 : stageScale u n m / t₀ ≤ 1 := (div_le_one ht₀pos).mpr (stageScale_anti hu m hn)
      have hε0 : 0 ≤ (8 * C + 4) * stageScale u n m ^ (0.10 * delta) :=
        mul_nonneg (by linarith) (Real.rpow_nonneg htn.le _)
      have hsucc : err (n + 1) = err n + (8 * C + 4) * stageScale u n m ^ (0.10 * delta) := by
        simp only [err]
        rw [Finset.sum_Ico_succ_top hn]; ring
      have hhalf : err (n + 1) ≤ 1 / 2 := (herrB (n + 1) (by omega) hnk).trans hsmallB
      have hε1 : (8 * C + 4) * stageScale u n m ^ (0.10 * delta) ≤ 1 := by
        have := herr0 n; linarith
      have hahalf : err n ≤ 1 / 2 := by linarith
      have hcerr : c * B₁ * t₀ ^ (0.10 * delta) ≤ err n := by
        have : 0 ≤ ∑ j ∈ Finset.Ico n₀ n, stageScale u j m ^ (0.10 * delta) :=
          Finset.sum_nonneg fun j _ => Real.rpow_nonneg (stageScale_pos' hu _ _).le _
        have h8 : 0 ≤ (8 * C + 4) * ∑ j ∈ Finset.Ico n₀ n, stageScale u j m ^ (0.10 * delta) := by
          positivity
        change _ ≤ c * B₁ * t₀ ^ (0.10 * delta) + _
        linarith
      have hw := hweight n (state n) (r n) hn (by omega) (hpre n (by omega)) _
        (hnest n hn (by omega)) y hy.1
      have hS : (1 - err n) * ((∑ i, y i ^ 2) / ρ.im ^ 2) ≤
            ∑ i ∈ (state (n + 1)).active, y i ^ 2 / (r n i).im ^ 2 ∧
          ∑ i ∈ (state (n + 1)).active, y i ^ 2 / (r n i).im ^ 2 ≤
            (1 + 2 * err n) * ((∑ i, y i ^ 2) / ρ.im ^ 2) := by
        have hs := hS₀ y
        have := herr0 n
        exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hs).trans hw.1,
          hw.2.trans (mul_le_mul_of_nonneg_right (by linarith) hs)⟩
      have hfin := ref_step hθ0 hθ1 hτ0 (hX₀ y) (hS₀ y) hτ1 hε0 hε1 (herr0 n) hahalf hih hS
        (hstep n hn (by omega) y hy)
      have hτeq : stageScale u (n + 1) m / stageScale u n m * (stageScale u n m / t₀) =
          stageScale u (n + 1) m / t₀ := by field_simp
      rw [hτeq, ← hsucc] at hfin
      exact hfin
  refine ⟨hρ, fun i => ?_, fun y hy => ?_⟩
  · refine (hreset k s rk hk hkm hist' i).trans (mul_le_mul_of_nonneg_right ?_ hp1)
    have : 0 < c * B₁ + (8 * C + 4) * B₂ := by positivity
    rw [hB]; linarith
  · have hyk : neutral (state k).active y := by rw [hk1]; exact hy
    have hkey := key k hk le_rfl y hyk
    rw [hk1, hk2] at hkey
    have hτ0 : 0 ≤ stageScale u k m / t₀ := div_nonneg (stageScale_pos' hu _ _).le ht₀pos.le
    have hτ1 : stageScale u k m / t₀ ≤ 1 := (div_le_one ht₀pos).mpr (stageScale_anti hu m hk)
    have href : 0 ≤ refForm d m E t₀ ρ (stageScale u k m / t₀) y := by
      unfold refForm
      have := hX₀ y
      have := hS₀ y
      have : 0 ≤ 1 - stageScale u k m / t₀ := by linarith
      positivity
    have hek := herrB k hk le_rfl
    have hw := hweight k s rk hk hkm hist' s.active (Finset.Subset.refl _) y hy.1
    have hs := hS₀ y
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (by linarith) href).trans hkey.1
    · exact hkey.2.trans (mul_le_mul_of_nonneg_right (by linarith) href)
    · exact (mul_le_mul_of_nonneg_right (by linarith) hs).trans hw.1
    · have h0B : 0 ≤ B * t₀ ^ (0.10 * delta) := (herr0 k).trans hek
      exact hw.2.trans (mul_le_mul_of_nonneg_right (by linarith) hs)

end AndersonAC.AgentS78
