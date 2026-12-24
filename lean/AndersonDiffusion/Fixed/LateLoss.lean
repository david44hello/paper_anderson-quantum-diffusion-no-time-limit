-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumEscape.IVRisk_v001

/-!
# Sites that are lost after an early stage

A site that is active after the stage `J` and not active at the end was pending at the end of stage
`J`, or a pending site came close to it at a later stage. The probability is doubly exponentially
small in `J`, so it beats the number of sites within the recovery range of stage `J`. The paper
bounds the number of these sites in the proof of Lemma 5.1, here the probability takes its place.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Fixed

open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open IV.Trace (first)

variable {d m : ℕ} (R : IV.Trace d m)

/-- A site that is active after the stage `J` and not active at the end was pending at the end of
the stage `J`, or a pending site was close to it at a stage `j` with `J < j ≤ m/2`. -/
theorem late_loss (hd : 3 ≤ d) {J : ℕ} (h0 : R.P.n₀ < J) (hJ : J + 1 ≤ m / 2) (ω : R.Ω)
    (ht : R.time (first d m (m + 2)) ω ≠ ⊤) (i : Torus d m) (hi : i ∈ (R.boundary J ω).endpoint.active)
    (hi' : i ∉ (R.outcome ω).endpoint.active) :
    ω ∈ R.pendingEnd J i ∨ ∃ j ∈ Finset.Ioc J (m / 2), ω ∈ R.nearPending j i := by
  classical
  by_contra! h
  obtain ⟨hp, h⟩ := h
  have hr (k : ℕ) (hk : k ≤ m / 2 + 1) : R.time (first d m k) ω ≠ ⊤ := by
    apply R.prior _ ht
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have go (j : ℕ) (h1 : J + 1 ≤ j) (h2 : j ≤ m / 2 + 1) :
      i ∈ (R.pre (first d m j) ω).endpoint.active ∧ i ∉ (R.pre (first d m j) ω).pending := by
    induction j, h1 using Nat.le_induction with
    | base => exact ⟨hi, fun hbad => hp ⟨hr _ h2, hbad⟩⟩
    | succ j h1 ih =>
      have hcut : first d m j ≤ cutoffIndex d m := by
        unfold first stageStartIdx cutoffIndex opIndex
        have hj' : j ≤ m / 2 := by omega
        exact le_trans (Nat.mul_le_mul_right _ (show 4 * j ≤ 4 * (m / 2) + 3 by omega)) (Nat.le_add_right ..)
      have ha := not_aborted_before_cutoff R.P R.ts R.cs R.clear R.M R.init rfl
        R.ord R.aux R.disj R.orders R.auxes tileAbortStatement_proof
        (fun k z x s hs _ => clr_abort R.P.n₀ k R.P.u z x s hs) ω _ hcut (hr j (by omega))
      have hb : ω ∈ R.began j i := ⟨hr _ (by omega), ha, ih (by omega)⟩
      exact R.preserves hd (by omega) (by omega) hb (h j (Finset.mem_Ioc.mpr ⟨h1, by omega⟩))
        (afterSnapshotIdx_le j) le_rfl (hr _ h2)
  apply hi'
  unfold IV.Trace.outcome
  rw [R.cutoff (first d m (m + 2)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) ω ht]
  exact (go _ (by omega) le_rfl).1

/-- A run that reaches its last stage has neither stopped nor been aborted at the end of the
stage `J`. -/
theorem boundary_live {J : ℕ} (hJ : J + 1 ≤ m / 2) (ω : R.Ω) (ht : R.time (first d m (m + 2)) ω ≠ ⊤) :
    R.time (first d m (J + 1)) ω ≠ ⊤ ∧ (R.boundary J ω).aborted = false := by
  have hr : R.time (first d m (J + 1)) ω ≠ ⊤ := by
    apply R.prior _ ht
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  refine ⟨hr, ?_⟩
  have hcut : first d m (J + 1) ≤ cutoffIndex d m := by
    unfold first stageStartIdx cutoffIndex opIndex
    exact le_trans (Nat.mul_le_mul_right _ (show 4 * (J + 1) ≤ 4 * (m / 2) + 3 by omega)) (Nat.le_add_right ..)
  exact not_aborted_before_cutoff R.P R.ts R.cs R.clear R.M R.init rfl
    R.ord R.aux R.disj R.orders R.auxes tileAbortStatement_proof
    (fun k z x s hs _ => clr_abort R.P.n₀ k R.P.u z x s hs) ω _ hcut hr

/-- The event that some site within the distance `r` of `i` was pending at the end of the stage `J`,
or close to a pending site at a later stage. By `late_loss` it occurs if one of these sites is lost
after the stage `J`. -/
def lateEvent (J : ℕ) (r : ℝ) (i : Torus d m) : Set R.Ω :=
  ⋃ z ∈ Finset.univ.filter fun z : Torus d m => physicalDistance d m i z ≤ r,
    (R.pendingEnd J z ∪ ⋃ j ∈ Finset.Ioc J (m / 2), R.nearPending j z)

/-- The bound for the probability that one site was pending at the end of the stage `J` or close to
a pending site at a stage up to `k`. -/
noncomputable def lateBound (d : ℕ) (K c ch : ℝ) (J k : ℕ) : ℝ :=
  birthBound ch J + ∑ j ∈ Finset.Ioc J k, IV.Trace.risk d K c ch j

theorem lateEvent_mass (hd : 3 ≤ d) {K c ch : ℝ} (hK : 1 ≤ K) (hu : 1 / 4 < R.P.u)
    (hf : ∀ j, StageCoverFacts K ((4 : ℝ) ^ 6 * K) R.P.u R.P.n₀ j (R.P.cover j))
    (ht : R.Trials c) (hp : R.Pending ch) {J : ℕ} (h0 : R.P.n₀ < J) (hJ : J ≤ m / 2) {r : ℝ} (hr : 0 ≤ r)
    (i : Torus d m) :
    R.μ.real (lateEvent R J r i) ≤ 2 ^ d * (1 + r) ^ d * lateBound d K c ch J (m / 2) := by
  have hone : ∀ z : Torus d m, R.μ.real (R.pendingEnd J z ∪ ⋃ j ∈ Finset.Ioc J (m / 2), R.nearPending j z) ≤
      lateBound d K c ch J (m / 2) := fun z =>
    (measureReal_union_le _ _).trans (add_le_add (hp J h0 hJ z).2
      ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj =>
        R.near_mass hd hK hu hf ht hp z (h0.trans (Finset.mem_Ioc.1 hj).1) (Finset.mem_Ioc.1 hj).2)))
  have hb0 : 0 ≤ lateBound d K c ch J (m / 2) := measureReal_nonneg.trans (hone i)
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun z _ => hone z).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (AndersonAC.AgentS78Geo.ball_card i r hr) hb0

/-- The rank of the terminal sites of stage `J` is at most this number. -/
def rankBound (J : ℕ) : ℕ := 2 * 16 ^ (J + 1) + 1

/-- Double exponentials beat every power. -/
theorem birth_poly {c : ℝ} (hc : 0 < c) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, B ^ j * birthBound c j ≤ C := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 4)
  obtain ⟨N, hN⟩ := exists_nat_ge (k / c)
  refine ⟨N.factorial, by positivity, fun j => ?_⟩
  set x : ℝ := (4 : ℝ) ^ (c * (j : ℝ)) with hx
  have hx0 : 0 < x := by positivity
  have h1 : x ^ N / N.factorial ≤ Real.exp x := Real.pow_div_factorial_le_exp x hx0.le N
  have h2 : B ^ j ≤ x ^ N := by
    calc B ^ j ≤ ((4 : ℝ) ^ k) ^ j := pow_le_pow_left₀ hB hk.le j
      _ = (4 : ℝ) ^ ((k : ℝ) * j) := by rw [← pow_mul, ← Real.rpow_natCast]; push_cast; rfl
      _ ≤ (4 : ℝ) ^ (c * j * N) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : (k : ℝ) ≤ c * N := by rwa [div_le_iff₀' hc] at hN
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
      _ = x ^ N := by rw [hx, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  unfold birthBound
  rw [← hx, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
  rw [div_le_iff₀ (by positivity)] at h1
  linarith

theorem half_sum (J k : ℕ) : ∑ j ∈ Finset.Ioc J k, (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ J := by
  rcases le_or_gt J k with h | h
  · have key : ∑ j ∈ Finset.Ioc J k, (1 / 2 : ℝ) ^ j = (1 / 2) ^ J - (1 / 2) ^ k := by
      induction k, h using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ioc_succ_top (by omega), ih, pow_succ]
        ring
    rw [key]
    have : (0 : ℝ) < (1 / 2) ^ k := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- For a late stage `J` the bound for the loss of one site, multiplied with the number of the sites
in the recovery range, is small. -/
theorem late_small (d : ℕ) {K c ch : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hch : 0 < ch) (δ : ℝ) (hδ : 0 < δ) (j₀ : ℕ) :
    ∃ J ≥ j₀, ∀ k, 2 ^ d * (1 + 2 * ((rankBound J : ℝ) + 1)) ^ d * lateBound d K c ch J k ≤ δ := by
  set H : ℝ := 1 + IV.Trace.historySize d K with hH
  have hH0 : 0 ≤ H := by have := IV.Trace.one_le_historySize (d := d) hK; linarith
  set D : ℝ := (16 : ℝ) ^ d with hD
  have hD1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  set B : ℝ := D * 2 * (4 ^ 10) ^ d with hBdef
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := birth_poly hch B hB0
  obtain ⟨C₂, hC₂, h₂⟩ := birth_poly hc B hB0
  set C₃ : ℝ := (2 * (1 + H)) ^ d * (B * C₁ + C₂) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  have hbirth : ∀ e : ℝ, ∀ j : ℕ, 0 ≤ birthBound e j := fun e j => (Real.exp_pos _).le
  have aux : ∀ P D' T Q h b₁ b₂ : ℝ, h * T = 1 →
      D' * (P * Q * (b₁ + b₂)) = P * (D' * T * Q * b₁ + D' * T * Q * b₂) * h := by
    intro P D' T Q h b₁ b₂ e
    linear_combination (-(D' * P * Q * (b₁ + b₂))) * e
  have hsize : 0 ≤ IV.Trace.historySize d K := by have := IV.Trace.one_le_historySize (d := d) hK; linarith
  -- the summand of the late loss
  have hrisk : ∀ j : ℕ, 1 ≤ j → D ^ j * IV.Trace.risk d K c ch j ≤ C₃ * (1 / 2) ^ j := by
    intro j hj
    have e4 : (4 : ℝ) ^ (10 * j) = (4 ^ 10) ^ j := pow_mul _ _ _
    have g1 : (2 : ℝ) ^ d * (1 + (1 + IV.Trace.historySize d K) * 4 ^ (10 * j)) ^ d ≤
        (2 * (1 + H)) ^ d * ((4 ^ 10) ^ d) ^ j := by
      rw [pow_right_comm ((4 : ℝ) ^ 10) d j, ← mul_pow, ← mul_pow, e4]
      apply pow_le_pow_left₀ (by positivity)
      have : (1 : ℝ) ≤ (4 ^ 10) ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have g2 : B ^ j * birthBound ch (j - 1) ≤ B * C₁ := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ']
      calc B * B ^ i * birthBound ch i = B * (B ^ i * birthBound ch i) := by ring
        _ ≤ B * C₁ := mul_le_mul_of_nonneg_left (h₁ i) hB0
    have hs : 0 ≤ birthBound ch (j - 1) + birthBound c j := add_nonneg (hbirth _ _) (hbirth _ _)
    have hhalf : (1 / 2 : ℝ) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
    unfold IV.Trace.risk
    calc D ^ j * ((2 : ℝ) ^ d * (1 + (1 + IV.Trace.historySize d K) * 4 ^ (10 * j)) ^ d *
          (birthBound ch (j - 1) + birthBound c j))
        ≤ D ^ j * ((2 * (1 + H)) ^ d * ((4 ^ 10) ^ d) ^ j * (birthBound ch (j - 1) + birthBound c j)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g1 hs) (by positivity)
      _ = (2 * (1 + H)) ^ d * (B ^ j * birthBound ch (j - 1) + B ^ j * birthBound c j) * (1 / 2) ^ j := by
          rw [show B ^ j = D ^ j * 2 ^ j * ((4 ^ 10) ^ d) ^ j by rw [hBdef, mul_pow, mul_pow]]
          exact aux _ _ _ _ _ _ _ hhalf
      _ ≤ C₃ * (1 / 2) ^ j := by
          rw [hC₃]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add g2 (h₂ j)) (by positivity))
            (by positivity)
  have hpend : ∀ J : ℕ, D ^ J * birthBound ch J ≤ C₁ * (1 / 2) ^ J := by
    intro J
    have h4 : (1 : ℝ) ≤ ((4 ^ 10) ^ d) ^ J := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have hhalf : (2 : ℝ) ^ J * (1 / 2) ^ J = 1 := by rw [← mul_pow]; norm_num
    have hle : D ^ J * 2 ^ J * birthBound ch J ≤ C₁ := by
      refine le_trans ?_ (h₁ J)
      rw [hBdef, mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h4) (hbirth _ _)
    calc D ^ J * birthBound ch J = D ^ J * 2 ^ J * birthBound ch J * (1 / 2) ^ J := by
          linear_combination (D ^ J * birthBound ch J) * (-hhalf)
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (by positivity)
  have hlate : ∀ J k : ℕ, 2 ^ d * (1 + 2 * ((rankBound J : ℝ) + 1)) ^ d * lateBound d K c ch J k ≤
      288 ^ d * (C₁ + C₃) * (1 / 2) ^ J := by
    intro J k
    have g1 : (2 : ℝ) ^ d * (1 + 2 * ((rankBound J : ℝ) + 1)) ^ d ≤ 288 ^ d * D ^ J := by
      rw [hD, ← pow_mul, mul_comm d J, pow_mul, ← mul_pow, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      unfold rankBound
      push_cast
      have : (1 : ℝ) ≤ 16 ^ J := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      nlinarith
    have hrisk0 : ∀ j, 0 ≤ IV.Trace.risk d K c ch j := fun j => by
      unfold IV.Trace.risk
      have := hbirth ch (j - 1)
      have := hbirth c j
      positivity
    have hb0 : 0 ≤ lateBound d K c ch J k := add_nonneg (hbirth _ _) (Finset.sum_nonneg fun j _ => hrisk0 j)
    have g2 : D ^ J * lateBound d K c ch J k ≤ (C₁ + C₃) * (1 / 2) ^ J := by
      unfold lateBound
      rw [mul_add, Finset.mul_sum, add_mul]
      refine add_le_add (hpend J) ?_
      calc ∑ j ∈ Finset.Ioc J k, D ^ J * IV.Trace.risk d K c ch j
          ≤ ∑ j ∈ Finset.Ioc J k, C₃ * (1 / 2) ^ j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj := (Finset.mem_Ioc.1 hj).1
            exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD1 hj.le) (hrisk0 j)).trans
              (hrisk j (by omega))
        _ ≤ C₃ * (1 / 2) ^ J := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (half_sum J k) hC₃0
    calc _ ≤ 288 ^ d * D ^ J * lateBound d K c ch J k := mul_le_mul_of_nonneg_right g1 hb0
      _ = 288 ^ d * (D ^ J * lateBound d K c ch J k) := by ring
      _ ≤ 288 ^ d * ((C₁ + C₃) * (1 / 2) ^ J) := mul_le_mul_of_nonneg_left g2 (by positivity)
      _ = _ := by ring
  have hlim : Filter.Tendsto (fun J : ℕ => 288 ^ d * (C₁ + C₃) * (1 / 2 : ℝ) ^ J) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (288 ^ d * (C₁ + C₃))
  obtain ⟨J, hJ, hJ0⟩ := ((hlim.eventually (ge_mem_nhds hδ)).and (Filter.eventually_ge_atTop j₀)).exists
  exact ⟨J, hJ0, fun k => (hlate J k).trans hJ⟩

end AndersonDiffusion.Fixed
