-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import AndersonDiffusion.ActiveTails.Near
public import AndersonDiffusion.ActiveTails.Far

/-!
# Both tails of the active matrix in the form of Lemma 5.3

`far_shape` and `near_shape` bound the sums in (5.4) and (5.5) for one state of the construction,
with explicit constants and with the exponent `κ = 0.005 δ` of (2.4).
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
open AndersonAC.AgentS78 AndersonAC.S78
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace IV
variable {d m : ℕ}

/-- The entries of the matrix `S = t g` of a state. -/
def activeS (t : ℝ) (z : Endpoint (Torus d m)) (i j : Torus d m) : ℂ := (t : ℂ) * z.g i j

theorem activeS_sq {t : ℝ} (ht : 0 < t) (z : Endpoint (Torus d m)) (i j : Torus d m) :
    (1/t) * ‖activeS t z i j‖ ^ 2 = ‖normalizedInverse z t i j‖ ^ 2 := by
  unfold activeS normalizedInverse
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt ht.le]
  field_simp

theorem activeS_sum {t : ℝ} (ht : 0 < t) (z : Endpoint (Torus d m)) (A : Finset (Torus d m))
    (w : Torus d m → Torus d m → ℝ) :
    (1/t) * ∑ i ∈ A, ∑ j ∈ A, w i j * ‖activeS t z i j‖ ^ 2 =
      ∑ i ∈ A, ∑ j ∈ A, w i j * ‖normalizedInverse z t i j‖ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← activeS_sq ht]; ring

/-- The cube of side `r` with corner `a` on the torus. -/
def cubeAt (a : Torus d m) (r : ℕ) : Finset (Torus d m) :=
  Finset.univ.filter fun x => ∀ k, (x k - a k).val < r

theorem cubeAt_card (a : Torus d m) (r : ℕ) (hr : r ≤ OAI.Anderson.sideLength m) :
    (cubeAt a r).card = r ^ d := by
  classical
  have e : cubeAt a r = Fintype.piFinset
      (fun k : Fin d => Finset.univ.filter fun s : ZMod (OAI.Anderson.sideLength m) =>
        (s - a k).val < r) := by
    ext x; simp [cubeAt, Fintype.mem_piFinset]
  have h1 : ∀ k : Fin d, (Finset.univ.filter fun s : ZMod (OAI.Anderson.sideLength m) =>
      (s - a k).val < r).card = r := by
    intro k
    refine (Finset.card_bij (t := Finset.range r) (fun s _ => (s - a k).val) ?_ ?_ ?_).trans
      (Finset.card_range r)
    · intro s hs; simpa using hs
    · intro s _ s' _ h
      have := ZMod.val_injective _ h
      exact sub_left_injective this
    · intro v hv
      have hv' : v < r := Finset.mem_range.1 hv
      have hval : ((v : ZMod (OAI.Anderson.sideLength m))).val = v :=
        ZMod.val_cast_of_lt (hv'.trans_le hr)
      refine ⟨a k + (v : ZMod (OAI.Anderson.sideLength m)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_left]
        rw [hval]; exact hv'
      · simp only [add_sub_cancel_left]; exact hval
  rw [e, Fintype.card_piFinset, Finset.prod_congr rfl fun k _ => h1 k]
  simp

/-- The exponent `κ = 0.005 δ` of the near tail. -/
def nearRate : ℝ := 0.005 * delta
theorem nearRate_pos : 0 < nearRate := by norm_num [nearRate, delta]

/-- The constant of the near tail. Here `C₁` is the constant of `charge_cube`, which depends only
on the dimension. -/
def nearConst (p P L A CA C₁ : ℝ) : ℝ :=
  (2 * P ^ 4 / p ^ 2 + (P * CA + (2 * A + 2) * P ^ 2) +
    2 * L * (C₁ * ((2 * P ^ 2 + P ^ 4) ^ 2 + (2 * P ^ 2 + P ^ 4)))) / p ^ 2

theorem nearConst_pos {p P L A CA C₁ : ℝ} (hp : 0 < p) (hP : p ≤ P) (hL : 0 < L) (hA : 0 < A)
    (hCA : 0 < CA) (hC₁ : 0 < C₁) : 0 < nearConst p P L A CA C₁ := by
  have := hp.trans_le hP
  unfold nearConst; positivity

/-- **Near tail** in the form (5.5), for every set `Q` of at most `s^d` sites. -/
theorem near_shape {n₀ : ℕ} {u p P l L U A CA C₁ η : ℝ}
    (hch : ∀ y : Torus d m → ℝ, ∑ i, y i = 0 → ∀ r M : ℝ, 1 ≤ r → 0 ≤ M →
      ∑ i, |y i| ≤ M * r ^ d → ∑ i, y i ^ 2 ≤ M * r ^ d →
        inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y ≤ C₁ * ((M ^ 2 + M) * r ^ (d+2)))
    (x z : Endpoint (Torus d m)) (r : Torus d m → ℂ)
    (hp : 0 < p) (hP : p ≤ P) (hL : 0 < L) (hA : 0 < A) (hCA : 0 < CA) (hC₁ : 0 < C₁)
    (hη : 0 < η) (hη1 : 2 * η ≤ 1) (ht : stageScale u m m = 2 * η)
    (hSB : StageBounds d m n₀ m u p P l L U x r)
    (hact : z.active = x.active) (hD : IsDampedEndpoint z r η)
    (hker : constantKernel z.active (endpointEnergy z r η))
    (he1 : A * stageScale u m m ^ (0.10 * delta) ≤ 1/2)
    (hup : ∀ y, neutral x.active y → Xof z r η y ≤ (1 + A * stageScale u m m ^ (0.10 * delta)) *
      ((1/2 : ℝ) * Xof x r (stageScale u m m) y +
        (1/2 : ℝ) * ∑ i ∈ x.active, y i ^ 2 / (r i).im ^ 2))
    (hlag : ∀ i ∈ z.active, ‖z.g i i - r i‖ ≤ CA * η ^ (0.42 * delta))
    (Q : Finset (Torus d m)) (s : ℝ) (hs : 1 ≤ s) (hQ : (Q.card : ℝ) ≤ s ^ d) :
    (1/η) * ∑ i ∈ z.active ∩ Q, ∑ j ∈ z.active ∩ Q, ‖activeS η z i j‖ ^ 2 ≤
      nearConst p P L A CA C₁ * s ^ d *
        (η ^ nearRate + η * s ^ 2 + s ^ d / (Fintype.card (Torus d m) : ℝ)) := by
  have hPP := hp.trans_le hP
  have hN : (0:ℝ) < Fintype.card (Torus d m) := by exact_mod_cast Fintype.card_pos
  have h2 : 0 < 2 * η := by positivity
  have hη1' : η ≤ 1 := by linarith
  have hrate : 0 ≤ η ^ nearRate := Real.rpow_nonneg hη.le _
  have hdouble : (2 * η) ^ nearRate ≤ 2 * η ^ nearRate := by
    rw [Real.mul_rpow two_pos.le hη.le]
    apply mul_le_mul_of_nonneg_right _ hrate
    calc (2:ℝ) ^ nearRate ≤ 2 ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num [nearRate, delta])
      _ = 2 := Real.rpow_one 2
  have herr : A * stageScale u m m ^ (0.10 * delta) ≤ 2 * A * η ^ nearRate := by
    rw [ht]
    have : (2 * η) ^ (0.10 * delta) ≤ (2 * η) ^ nearRate :=
      Real.rpow_le_rpow_of_exponent_ge h2 hη1 (by norm_num [nearRate, delta])
    calc A * (2 * η) ^ (0.10 * delta) ≤ A * (2 * η ^ nearRate) :=
          mul_le_mul_of_nonneg_left (this.trans hdouble) hA.le
      _ = _ := by ring
  have hlag' : CA * η ^ (0.42 * delta) ≤ CA * η ^ nearRate :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hη hη1' (by norm_num [nearRate, delta])) hCA.le
  have hcore := near_core hch x z r hp hL.le hη ht hSB hact hD hker
    (mul_nonneg hA.le (Real.rpow_nonneg (by rw [ht]; exact h2.le) _)) he1 hup
    (mul_nonneg hCA.le (Real.rpow_nonneg hη.le _)) hlag Q s hs hQ
  have hsum := activeS_sum hη z (z.active ∩ Q) (fun _ _ => 1)
  simp only [one_mul] at hsum
  rw [hsum]
  set X := ∑ i ∈ z.active ∩ Q, ∑ j ∈ z.active ∩ Q, ‖normalizedInverse z η i j‖ ^ 2 with hX
  set N := (Fintype.card (Torus d m) : ℝ) with hNdef
  set a := s ^ d with ha
  have ha0 : 0 < a := by positivity
  set M := 2 * P ^ 2 + P ^ 4 with hM
  have hM0 : 0 < M := by positivity
  have hsd : s ^ (d+2) = a * s ^ 2 := by rw [pow_add]
  rw [hsd] at hcore
  set c1 := 2 * P ^ 4 / p ^ 2 with hc1
  set c2 := P * CA + (2 * A + 2) * P ^ 2 with hc2
  set c3 := 2 * L * (C₁ * (M ^ 2 + M)) with hc3
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have hc30 : 0 ≤ c3 := by positivity
  have b1 : c1 * (a ^ 2 / N) = c1 * a * (a / N) := by ring
  have b2 : (P * (CA * η ^ (0.42 * delta)) +
      (A * stageScale u m m ^ (0.10 * delta) + (2 * η) ^ (0.005 * delta)) * P ^ 2) * a ≤
      c2 * a * η ^ nearRate := by
    have k1 : P * (CA * η ^ (0.42 * delta)) ≤ P * (CA * η ^ nearRate) :=
      mul_le_mul_of_nonneg_left hlag' hPP.le
    have k2 : (A * stageScale u m m ^ (0.10 * delta) + (2 * η) ^ (0.005 * delta)) * P ^ 2 ≤
        (2 * A * η ^ nearRate + 2 * η ^ nearRate) * P ^ 2 :=
      mul_le_mul_of_nonneg_right (add_le_add herr hdouble) (by positivity)
    calc _ ≤ (P * (CA * η ^ nearRate) + (2 * A * η ^ nearRate + 2 * η ^ nearRate) * P ^ 2) * a :=
          mul_le_mul_of_nonneg_right (add_le_add k1 k2) ha0.le
      _ = _ := by rw [hc2]; ring
  have b3 : 2 * L * η * (C₁ * ((M ^ 2 + M) * (a * s ^ 2))) = c3 * a * (η * s ^ 2) := by
    rw [hc3]; ring
  rw [b1, b3] at hcore
  have t1 : 0 ≤ a / N := by positivity
  have t2 : 0 ≤ η * s ^ 2 := by positivity
  have htotal : p ^ 2 * X ≤ (c1 + c2 + c3) * a * (η ^ nearRate + η * s ^ 2 + a / N) := by
    have g : (c1 + c2 + c3) * a * (η ^ nearRate + η * s ^ 2 + a / N) =
        c1 * a * (a / N) + c2 * a * η ^ nearRate + c3 * a * (η * s ^ 2) +
        (c1 * a * (η ^ nearRate + η * s ^ 2) + c2 * a * (η * s ^ 2 + a / N) +
          c3 * a * (η ^ nearRate + a / N)) := by ring
    have g0 : 0 ≤ c1 * a * (η ^ nearRate + η * s ^ 2) + c2 * a * (η * s ^ 2 + a / N) +
          c3 * a * (η ^ nearRate + a / N) := by positivity
    rw [g]; linarith
  have hfin : X ≤ ((c1 + c2 + c3) * a * (η ^ nearRate + η * s ^ 2 + a / N)) / p ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine hfin.trans (le_of_eq ?_)
  have hconst : nearConst p P L A CA C₁ = (c1 + c2 + c3) / p ^ 2 := rfl
  rw [hconst]; ring

/-- **Far tail** in the form (5.4), from the bound of the energy of the slowest wave. Here
`b = l²/3 + η` is the first damping. -/
theorem far_shape (hm : 0 < m) (z : Endpoint (Torus d m)) (r : Torus d m → ℂ) {p lo l b η : ℝ}
    (hp : 0 < p) (hlo : 0 < lo) (hl : 0 < l) (hη : 0 < η) (hb : b = l^2/3 + η) (hηl : η ≤ l^2/3)
    (hr : ∀ i ∈ z.active, p ≤ (r i).im) (k : Fin d)
    (hD : endpointEnergy z r η (fun x => (AndersonAC.S3.character
          (L := OAI.Anderson.sideLength m) (lowest k) x).re) +
        endpointEnergy z r η (fun x => (AndersonAC.S3.character
          (L := OAI.Anderson.sideLength m) (lowest k) x).im) ≤
      lo⁻¹ * (3 * (Fintype.card (Torus d m) : ℝ) *
        (AndersonAC.S3.laplacianSymbol (AndersonAC.S3.gridAngle
            (L := OAI.Anderson.sideLength m) (lowest k)) /
          (AndersonAC.S3.laplacianSymbol (AndersonAC.S3.gridAngle
            (L := OAI.Anderson.sideLength m) (lowest k)) + l ^ 2 * η)))) :
    (1/η) * ∑ i ∈ z.active, ∑ j ∈ z.active,
        ((i k - j k).valMinAbs : ℝ) ^ 2 * ‖activeS η z i j‖ ^ 2 ≤
      Real.pi ^ 2 / (p ^ 2 * lo) * (Fintype.card (Torus d m) : ℝ) / (b * η) := by
  have hL4 := sideLength_ge_four hm
  set N := (Fintype.card (Torus d m) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set W := (OAI.Anderson.sideLength m : ℝ) with hW
  have hW0 : 0 < W := by rw [hW]; exact_mod_cast (by omega : 0 < OAI.Anderson.sideLength m)
  set e := AndersonAC.S3.laplacianSymbol (AndersonAC.S3.gridAngle
      (L := OAI.Anderson.sideLength m) (lowest k)) with he
  have he0 : 0 ≤ e := by rw [he]; unfold AndersonAC.S3.laplacianSymbol; positivity
  have he1 : e ≤ 4 * Real.pi ^ 2 / W ^ 2 := lowest_symbol hL4 k
  have hpi := Real.pi_pos
  have hq : e / (e + l ^ 2 * η) ≤ 4 * Real.pi ^ 2 / W ^ 2 / (l ^ 2 * η) := by
    calc e / (e + l ^ 2 * η) ≤ e / (l ^ 2 * η) :=
          div_le_div_of_nonneg_left he0 (by positivity) (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_right he1 (by positivity)
  have hB := hD.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 3 * N)) (by positivity : 0 ≤ lo⁻¹))
  have h := far_core hm z.active (fun i => (r i).im) (normalizedInverse z η) p _ hp hr k hB
  rw [activeS_sum hη z z.active (fun i j => ((i k - j k).valMinAbs : ℝ) ^ 2)]
  set X := ∑ i ∈ z.active, ∑ j ∈ z.active,
    ((i k - j k).valMinAbs : ℝ) ^ 2 * ‖normalizedInverse z η i j‖ ^ 2 with hX
  have hbl : b ≤ 2 * l ^ 2 / 3 := by rw [hb]; linarith
  have hb0 : 0 < b := by rw [hb]; positivity
  have h1 : X ≤ 3 * Real.pi ^ 2 / (2 * p ^ 2 * lo) * N / (l ^ 2 * η) := by
    have e1 : lo⁻¹ * (3 * N * (4 * Real.pi ^ 2 / W ^ 2 / (l ^ 2 * η))) =
        8 * p ^ 2 / W ^ 2 * (3 * Real.pi ^ 2 / (2 * p ^ 2 * lo) * N / (l ^ 2 * η)) := by
      field_simp; ring
    rw [e1] at h
    exact le_of_mul_le_mul_left h (by positivity)
  refine h1.trans ?_
  have e2 : 3 * Real.pi ^ 2 / (2 * p ^ 2 * lo) * N / (l ^ 2 * η) =
      Real.pi ^ 2 / (p ^ 2 * lo) * N / ((2 * l ^ 2 / 3) * η) := by field_simp
  rw [e2]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right hbl hη.le)
end IV
