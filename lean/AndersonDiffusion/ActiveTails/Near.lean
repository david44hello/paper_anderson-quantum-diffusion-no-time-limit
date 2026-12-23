-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import AndersonDiffusion.ActiveTails.Charge
public import AndersonAC.AgentS78.Comparators

/-!
# The near tail of the active matrix, for one matrix

For a set `Q` of sites the Ward identity writes the sum of `p_i p_j |n_ij|²` over `Q` as
`∑ p_i q_i` minus the energy of the indicator function of `Q`. The energy is bounded from below by
testing the inverse form with the neutral charge `p² (1_Q - mean)`. This proves the bound of
Lemma 5.3(2) with explicit constants.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
open AndersonAC.AgentS78 AndersonAC.S78
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace IV
section Abstract
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The indicator of a set of sites. -/
def ind (Q : Finset ι) (i : ι) : ℝ := if i ∈ Q then 1 else 0

omit [Fintype ι] in
theorem sum_ind (A Q : Finset ι) (f : ι → ℝ) : ∑ i ∈ A ∩ Q, f i = ∑ i ∈ A, ind Q i * f i := by
  rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold ind; split_ifs <;> simp

omit [Fintype ι] in
theorem ind_sq (Q : Finset ι) (i j : ι) :
    (ind Q i - ind Q j) ^ 2 = ind Q i + ind Q j - 2 * (ind Q i * ind Q j) := by
  unfold ind; split_ifs <;> norm_num

omit [Fintype ι] in
/-- If `|n_ij| = |n_ji|`, the Ward identity `q_i = Σ_j p_j |n_ij|²` on `A` splits the mass of `Q` exactly. -/
theorem ward_split (A Q : Finset ι) (p q : ι → ℝ) (n : Matrix ι ι ℂ)
    (hs : ∀ i j, ‖n i j‖ = ‖n j i‖) (hq : ∀ i ∈ A, ∑ j ∈ A, p j * ‖n i j‖ ^ 2 = q i) :
    ∑ i ∈ A ∩ Q, ∑ j ∈ A ∩ Q, p i * p j * ‖n i j‖ ^ 2 =
      ∑ i ∈ A ∩ Q, p i * q i - wardEnergy A p n (ind Q) := by
  have e0 : ∑ i ∈ A ∩ Q, ∑ j ∈ A ∩ Q, p i * p j * ‖n i j‖ ^ 2 =
      ∑ i ∈ A, ∑ j ∈ A, ind Q i * ind Q j * (p i * p j * ‖n i j‖ ^ 2) := by
    rw [sum_ind]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_ind, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e1 : ∑ i ∈ A ∩ Q, p i * q i =
      ∑ i ∈ A, ∑ j ∈ A, ind Q i * (p i * p j * ‖n i j‖ ^ 2) := by
    rw [sum_ind]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← hq i hi, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i ∈ A, ∑ j ∈ A, ind Q j * (p i * p j * ‖n i j‖ ^ 2) =
      ∑ i ∈ A, ∑ j ∈ A, ind Q i * (p i * p j * ‖n i j‖ ^ 2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]; ring
  have e3 : wardEnergy A p n (ind Q) =
      (1/2) * (∑ i ∈ A, ∑ j ∈ A, ind Q i * (p i * p j * ‖n i j‖ ^ 2) +
        ∑ i ∈ A, ∑ j ∈ A, ind Q j * (p i * p j * ‖n i j‖ ^ 2)) -
      ∑ i ∈ A, ∑ j ∈ A, ind Q i * ind Q j * (p i * p j * ‖n i j‖ ^ 2) := by
    unfold wardEnergy
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ind_sq]; ring
  rw [e0, e1, e3, e2]; ring

/-- The neutral charge `p² (1_Q - mean)` on `A`, where the mean has the weights `p²`. -/
def testCharge (A Q : Finset ι) (p : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ A then p i ^ 2 * (ind Q i - (∑ j ∈ A, p j ^ 2 * ind Q j) / ∑ j ∈ A, p j ^ 2) else 0

/-- The test charge is neutral, its pairing with `1_Q` equals its weighted square norm, and both
norms are bounded by the weight of `Q`. -/
theorem testCharge_facts (A Q : Finset ι) (p : ι → ℝ) (c P : ℝ) (hc : 0 < c)
    (hp : ∀ i ∈ A, c ≤ p i ∧ p i ≤ P) (hne : A.Nonempty) :
    let y := testCharge A Q p
    let W := ∑ j ∈ A, p j ^ 2 * ind Q j
    let V := ∑ j ∈ A, p j ^ 2
    let T := W - W ^ 2 / V
    neutral A y ∧ ∑ i ∈ A, y i * ind Q i = T ∧ ∑ i ∈ A, y i ^ 2 / p i ^ 2 = T ∧
    ∑ i, |y i| ≤ 2 * W ∧ ∑ i, y i ^ 2 ≤ P ^ 2 * T ∧ 0 ≤ T ∧ 0 ≤ W ∧ 0 < V := by
  intro y W V T
  have hp0 : ∀ i ∈ A, 0 < p i := fun i hi => hc.trans_le (hp i hi).1
  have hV : 0 < V := Finset.sum_pos (fun i hi => pow_pos (hp0 i hi) 2) hne
  have hi0 : ∀ i, 0 ≤ ind Q i := fun i => by unfold ind; split_ifs <;> norm_num
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hi0 i)
  have hy : ∀ i ∈ A, y i = p i ^ 2 * (ind Q i - W / V) := fun i hi => by
    simp only [y, testCharge, hi, ite_true]; rfl
  have hy' : ∀ i ∉ A, y i = 0 := fun i hi => by simp only [y, testCharge, hi, ite_false]
  have hall (f : ℝ → ℝ) (hf : f 0 = 0) : ∑ i, f (y i) = ∑ i ∈ A, f (y i) :=
    (Finset.sum_subset (Finset.subset_univ A) fun i _ hi => by rw [hy' i hi, hf]).symm
  have hsum : ∑ i ∈ A, y i = 0 := by
    rw [Finset.sum_congr rfl hy]
    have : ∑ i ∈ A, p i ^ 2 * (ind Q i - W / V) = W - V * (W / V) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
    rw [this]; field_simp; ring
  have hsqind : ∀ i, ind Q i * ind Q i = ind Q i := fun i => by unfold ind; split_ifs <;> norm_num
  have h1 : ∑ i ∈ A, y i * ind Q i = T := by
    have e : ∀ i ∈ A, y i * ind Q i = p i ^ 2 * ind Q i - (p i ^ 2 * ind Q i) * (W / V) := by
      intro i hi
      rw [hy i hi]
      linear_combination p i ^ 2 * hsqind i
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change W - W * (W / V) = W - W ^ 2 / V
    ring
  have h2 : ∑ i ∈ A, y i ^ 2 / p i ^ 2 = T := by
    have e : ∀ i ∈ A, y i ^ 2 / p i ^ 2 = y i * ind Q i - y i * (W / V) := by
      intro i hi
      have := (hp0 i hi).ne'
      rw [hy i hi]; field_simp
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, h1]; ring
  have h3 : ∑ i, |y i| ≤ 2 * W := by
    rw [hall (fun s => |s|) abs_zero]
    have e : ∀ i ∈ A, |y i| ≤ p i ^ 2 * ind Q i + p i ^ 2 * (W / V) := by
      intro i hi
      rw [hy i hi, abs_mul, abs_of_nonneg (sq_nonneg (p i)), ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have h0 : 0 ≤ W / V := by positivity
      rw [abs_le]
      constructor <;> linarith [hi0 i]
    refine (Finset.sum_le_sum e).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    change W + V * (W / V) = 2 * W
    field_simp; ring
  have h4 : ∑ i, y i ^ 2 ≤ P ^ 2 * T := by
    rw [hall (fun s => s ^ 2) (by norm_num), ← h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hpi := hp0 i hi
    have hle : p i ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hpi.le (hp i hi).2 2
    rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  exact ⟨⟨hy', hsum⟩, h1, h2, h3, h4,
    h2 ▸ Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (sq_nonneg _), hW, hV⟩
end Abstract

variable {d m : ℕ}

/-- Symmetry and Ward row identity of the normalised inverse of a damped endpoint. -/
theorem damped_rows (z : Endpoint (Torus d m)) (r : Torus d m → ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hD : IsDampedEndpoint z r t) :
    (∀ i j, ‖normalizedInverse z t i j‖ = ‖normalizedInverse z t j i‖) ∧
    ∀ i ∈ z.active, ∑ j ∈ z.active, (r j).im * ‖normalizedInverse z t i j‖ ^ 2 =
      (z.g i i).im := by
  classical
  set e : z.active ≃ z.active := Equiv.refl _ with he
  obtain ⟨hsym, hward⟩ := ward_of_damped z r t ht hD e
  have hzero := hD.2.1
  constructor
  · intro i j
    by_cases hi : i ∈ z.active
    · by_cases hj : j ∈ z.active
      · have hgs : z.g j i = z.g i j := congrFun (congrFun hsym ⟨i, hi⟩) ⟨j, hj⟩
        simp only [normalizedInverse, Matrix.smul_apply, smul_eq_mul, norm_mul]
        rw [hgs]
      · simp [normalizedInverse, hzero i j (Or.inr hj), hzero j i (Or.inl hj)]
    · simp [normalizedInverse, hzero i j (Or.inl hi), hzero j i (Or.inr hi)]
  · intro i hi
    have hw := S45_ward_row (toS45 z r e) t hward ⟨i, hi⟩
    rw [← Finset.sum_coe_sort z.active]
    refine Eq.trans ?_ (hw.symm.trans ?_)
    · rfl
    · simp only [AndersonAC.S45.State.q, toS45, he, Equiv.refl_apply]

/-- **Near tail for one matrix.** The state `x` before the last sweep has the bounds `StageBounds`
at the damping `2η`, `z` is the state after the last sweep, and `Q` is any set of at most `ρ^d`
sites. -/
theorem near_core {n₀ : ℕ} {u cP CP cL CL C₀ C₁ η err lag : ℝ}
    (hch : ∀ y : Torus d m → ℝ, ∑ i, y i = 0 → ∀ r M : ℝ, 1 ≤ r → 0 ≤ M →
      ∑ i, |y i| ≤ M * r ^ d → ∑ i, y i ^ 2 ≤ M * r ^ d →
        inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y ≤ C₁ * ((M ^ 2 + M) * r ^ (d+2)))
    (x z : Endpoint (Torus d m)) (r : Torus d m → ℂ)
    (hcP : 0 < cP) (hCL : 0 ≤ CL) (hη : 0 < η) (ht : stageScale u m m = 2 * η)
    (hSB : StageBounds d m n₀ m u cP CP cL CL C₀ x r)
    (hact : z.active = x.active) (hD : IsDampedEndpoint z r η)
    (hker : constantKernel z.active (endpointEnergy z r η))
    (he0 : 0 ≤ err) (he1 : err ≤ 1/2)
    (hup : ∀ y, neutral x.active y → Xof z r η y ≤ (1 + err) *
      ((1/2 : ℝ) * Xof x r (stageScale u m m) y +
        (1/2 : ℝ) * ∑ i ∈ x.active, y i ^ 2 / (r i).im ^ 2))
    (hlag0 : 0 ≤ lag) (hlag : ∀ i ∈ z.active, ‖z.g i i - r i‖ ≤ lag)
    (Q : Finset (Torus d m)) (ρ : ℝ) (hρ : 1 ≤ ρ) (hQ : (Q.card : ℝ) ≤ ρ ^ d) :
    cP ^ 2 * ∑ i ∈ z.active ∩ Q, ∑ j ∈ z.active ∩ Q, ‖normalizedInverse z η i j‖ ^ 2 ≤
      2 * CP ^ 4 / cP ^ 2 * ((ρ ^ d) ^ 2 / (Fintype.card (Torus d m) : ℝ)) +
      (CP * lag + (err + (2 * η) ^ (0.005 * delta)) * CP ^ 2) * ρ ^ d +
      2 * CL * η * (C₁ * (((2 * CP ^ 2 + CP ^ 4) ^ 2 + (2 * CP ^ 2 + CP ^ 4)) * ρ ^ (d+2))) := by
  classical
  unfold StageBounds at hSB
  dsimp only at hSB
  rw [ht] at hSB
  obtain ⟨hdiag, -, -, -, hcount, -, hcomp⟩ := hSB
  rw [← hact] at hdiag hcount hcomp hup
  set A := z.active with hA
  set p : Torus d m → ℝ := fun i => (r i).im with hpdef
  set N := (Fintype.card (Torus d m) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hne : A.Nonempty := by
    rw [← Finset.card_pos]
    have : 0 < Fintype.card (Torus d m) := Fintype.card_pos
    omega
  have hp : ∀ i ∈ A, cP ≤ p i ∧ p i ≤ CP := fun i hi => ⟨(hdiag i hi).2.1, (hdiag i hi).2.2.1⟩
  have hp0 : ∀ i ∈ A, 0 < p i := fun i hi => hcP.trans_le (hp i hi).1
  have hCP : 0 < CP := by
    obtain ⟨i, hi⟩ := hne
    exact hcP.trans_le ((hp i hi).1.trans (hp i hi).2)
  obtain ⟨hsymm, hrow⟩ := damped_rows z r η hη.le hD
  have hsplit := ward_split A Q p (fun i => (z.g i i).im) (normalizedInverse z η) hsymm hrow
  obtain ⟨hyn, hyh, hyp, hy1, hy2, hT0, hW0, hV0⟩ := testCharge_facts A Q p cP CP hcP hp hne
  set y := testCharge A Q p with hy
  set W := ∑ j ∈ A, p j ^ 2 * ind Q j with hW
  set V := ∑ j ∈ A, p j ^ 2 with hV
  set T := W - W ^ 2 / V with hT
  -- the size of the test charge
  have hρd : 0 < ρ ^ d := by positivity
  have hcardQ : ((A ∩ Q).card : ℝ) ≤ ρ ^ d := by
    refine le_trans ?_ hQ
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hWeq : W = ∑ i ∈ A ∩ Q, p i ^ 2 := by
    rw [sum_ind, hW]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hWle : W ≤ CP ^ 2 * ρ ^ d := by
    rw [hWeq]
    calc ∑ i ∈ A ∩ Q, p i ^ 2 ≤ ∑ _i ∈ A ∩ Q, CP ^ 2 := Finset.sum_le_sum fun i hi =>
          pow_le_pow_left₀ (hp0 i (Finset.mem_inter.1 hi).1).le (hp i (Finset.mem_inter.1 hi).1).2 2
      _ = CP ^ 2 * ((A ∩ Q).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcardQ (by positivity)
  have hVge : cP ^ 2 * (N / 2) ≤ V := by
    have hc : N / 2 ≤ (A.card : ℝ) := by
      have : (Fintype.card (Torus d m) : ℝ) ≤ 2 * (A.card : ℝ) := by exact_mod_cast hcount
      rw [hN]; linarith
    calc cP ^ 2 * (N / 2) ≤ cP ^ 2 * (A.card : ℝ) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = ∑ _i ∈ A, cP ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ V := Finset.sum_le_sum fun i hi => pow_le_pow_left₀ hcP.le (hp i hi).1 2
  have hTW : T ≤ W := by rw [hT]; linarith [div_nonneg (sq_nonneg W) hV0.le]
  have hquot : W ^ 2 / V ≤ 2 * CP ^ 4 / cP ^ 2 * ((ρ ^ d) ^ 2 / N) := by
    calc W ^ 2 / V ≤ (CP ^ 2 * ρ ^ d) ^ 2 / (cP ^ 2 * (N / 2)) :=
          div_le_div₀ (by positivity) (pow_le_pow_left₀ hW0 hWle 2) (by positivity) hVge
      _ = _ := by field_simp
  -- the charge estimate
  have hysum : ∑ i, y i = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ A) fun i _ hi => hyn.1 i hi]; exact hyn.2
  set M := 2 * CP ^ 2 + CP ^ 4 with hM
  have hM0 : 0 ≤ M := by positivity
  have hΛ := hch y hysum ρ M hρ hM0
    (hy1.trans (by
      have : 0 ≤ CP ^ 4 * ρ ^ d := by positivity
      rw [hM]; nlinarith))
    (hy2.trans (by
      have h1 : CP ^ 2 * T ≤ CP ^ 2 * (CP ^ 2 * ρ ^ d) :=
        mul_le_mul_of_nonneg_left (hTW.trans hWle) (by positivity)
      have : 0 ≤ 2 * CP ^ 2 * ρ ^ d := by positivity
      rw [hM]; nlinarith))
  set Λ := inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y with hΛdef
  have hΛ0 : 0 ≤ Λ := inverseEnergy_nonneg_zero _ _ (by simp [gradientEnergy]) y
  -- dual lower bound of the energy of the indicator
  have hnn : ∀ f, 0 ≤ endpointEnergy z r η f := fun f =>
    wardEnergy_nonneg _ _ (fun i hi => (hp0 i hi).le) _ f
  have hfr : AndersonAC.SolS78.FiniteRealForm A (endpointEnergy z r η) :=
    wardEnergy_finiteRealForm _ _ _
  have hb := (AndersonAC.SolS78.finiteFormInput_proof _ A _ hfr hnn hker).1 y hyn
  have hdual : 2 * T - endpointEnergy z r η (ind Q) ≤ Xof z r η y := by
    rw [← hyh]
    exact le_csSup hb ⟨ind Q, rfl⟩
  -- the upper bound of the inverse form
  obtain ⟨-, -, hsharp⟩ := hcomp y hyn
  have hup' := hup y hyn
  rw [ht] at hup'
  have hyp' : ∑ i ∈ A, y i ^ 2 / (r i).im ^ 2 = T := hyp
  rw [hyp'] at hsharp hup'
  set ε := (2 * η) ^ (0.005 * delta) with hε
  have hε0 : 0 ≤ ε := Real.rpow_nonneg (by positivity) _
  have hX : Xof z r η y ≤ T + (err + ε) * T + 2 * CL * η * Λ := by
    have h1 : Xof x r (2 * η) y ≤ (1 + ε) * T + CL * (2 * η) * Λ := by
      unfold Xof; rw [← hact]; exact hsharp
    have h2 : (1 + err) * ((1/2 : ℝ) * Xof x r (2 * η) y + (1/2 : ℝ) * T) ≤
        (1 + err) * ((1/2 : ℝ) * ((1 + ε) * T + CL * (2 * η) * Λ) + (1/2 : ℝ) * T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine hup'.trans (h2.trans ?_)
    have g1 : 0 ≤ ε * T := mul_nonneg hε0 hT0
    have g2 : 0 ≤ CL * η * Λ := mul_nonneg (mul_nonneg hCL hη.le) hΛ0
    nlinarith [mul_le_mul_of_nonneg_right he1 g1, mul_le_mul_of_nonneg_right he1 g2]
  -- the diagonal is close to the damping
  have hdiagsum : ∑ i ∈ A ∩ Q, p i * (z.g i i).im ≤ W + CP * lag * ρ ^ d := by
    have e : ∀ i ∈ A ∩ Q, p i * (z.g i i).im ≤ p i ^ 2 + CP * lag := by
      intro i hi
      have hiA := (Finset.mem_inter.1 hi).1
      have h1 : (z.g i i).im - p i ≤ lag := by
        have := (Complex.abs_im_le_norm (z.g i i - r i)).trans (hlag i hiA)
        rw [Complex.sub_im] at this
        exact (le_abs_self _).trans this
      have h2 : p i * ((z.g i i).im - p i) ≤ p i * lag :=
        mul_le_mul_of_nonneg_left h1 (hp0 i hiA).le
      have h3 : p i * lag ≤ CP * lag := mul_le_mul_of_nonneg_right (hp i hiA).2 hlag0
      nlinarith
    refine (Finset.sum_le_sum e).trans ?_
    rw [Finset.sum_add_distrib, ← hWeq, Finset.sum_const, nsmul_eq_mul]
    have : ((A ∩ Q).card : ℝ) * (CP * lag) ≤ ρ ^ d * (CP * lag) :=
      mul_le_mul_of_nonneg_right hcardQ (by positivity)
    linarith
  -- the weights are at least `cP`
  have hweights : cP ^ 2 * ∑ i ∈ A ∩ Q, ∑ j ∈ A ∩ Q, ‖normalizedInverse z η i j‖ ^ 2 ≤
      ∑ i ∈ A ∩ Q, ∑ j ∈ A ∩ Q, p i * p j * ‖normalizedInverse z η i j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [sq]
    exact mul_le_mul (hp i (Finset.mem_inter.1 hi).1).1 (hp j (Finset.mem_inter.1 hj).1).1 hcP.le
      (hp0 i (Finset.mem_inter.1 hi).1).le
  refine hweights.trans ?_
  rw [hsplit]
  have hE : wardEnergy A p (normalizedInverse z η) (ind Q) = endpointEnergy z r η (ind Q) := rfl
  rw [hE]
  have k1 : (err + ε) * T ≤ (err + ε) * (CP ^ 2 * ρ ^ d) :=
    mul_le_mul_of_nonneg_left (hTW.trans hWle) (by linarith)
  have k2 : 2 * CL * η * Λ ≤ 2 * CL * η * (C₁ * ((M ^ 2 + M) * ρ ^ (d+2))) :=
    mul_le_mul_of_nonneg_left hΛ (by positivity)
  have k3 : W - T = W ^ 2 / V := by rw [hT]; ring
  nlinarith
end IV
