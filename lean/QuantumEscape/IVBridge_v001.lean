-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVEnergy_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
/- Adapted from Yao Xu, S78/PhysicalCertificate, S9Schur/Schur, S78Comm/Commutator and S78Var/FrobeniusBounds. Apache-2.0, 27247591f6ccabad193e530c2babcffe4fc7fd96. -/
open AndersonAC.S78 AndersonAC.S9 AndersonAC.SolS9
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace IV.Compression
variable {n : Type} [Fintype n] [DecidableEq n]

def amp (b : Factors) := factor (min b.p 1) (max b.P 1) ^ 4
def upperD (b : Factors) := b.P^2 * amp b
def lowerD (b : Factors) := amp b / b.p^2

theorem posD (b : Factors) : 0 < upperD b ∧ 0 < lowerD b := by
  have hp := b.hp
  have hP := hp.trans_le b.hP
  unfold upperD lowerD amp factor
  constructor <;> positivity

theorem bridge [Nonempty n] (b : Factors) (s : Endpoint n) (r f : n → ℂ)
    (B : Matrix n n ℂ) {t : ℝ} (ht : 0 < t)
    (hb : B.IsHermitian) (hB : IsUnit B) (hT : IsUnit (compress s.activeᶜ B))
    (hm : compress s.active s.M = AndersonAC.SolS78.activeSchur B s.active)
    (hd : IsDampedEndpoint s r t)
    (hr : ∀ i ∈ s.active, b.p ≤ (r i).im ∧ (r i).im ≤ b.P ∧ ‖r i‖ ≤ b.P) :
    let G := F t (mask s.active * B⁻¹ * mask s.active)
    let D := complexify (endpointEnergy s r t) f
    let u := (Fintype.card n:ℝ) * J t f G
    D ≤ upperD b * u ∧ u ≤ lowerD b * D := by
  classical
  intro G D u
  let A := s.active
  let S := compress A s.M
  let X := compress A s.g
  let Y := compress A G
  let a := fun i : A => r i
  let z := fun _ : A => Complex.I
  let v := fun i : A => f i
  have hher : S.IsHermitian := by
    apply Matrix.IsHermitian.submatrix
    ext i j
    obtain ⟨he,hi⟩ := hd.1 j i
    simp [Matrix.conjTranspose_apply,← he,Complex.conj_eq_iff_im,hi]
  obtain ⟨hg,hy⟩ := identify B s.active t hb hB hT
  have he : damp S t z = S - (t*Complex.I) • 1 := by
    unfold damp
    congr 1
    ext i j
    by_cases h : i = j <;> simp [z,h,Matrix.one_apply]
  have hY : damp S t z * Y = 1 ∧ Y * damp S t z = 1 := by
    have hi : Y = (damp S t z)⁻¹ := by rw [he];unfold S A;rw [hm];exact hy
    have hu : IsUnit (damp S t z) := damped_isUnit S hher t 1 ht zero_lt_one z (by simp [z])
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [hi]
    exact ⟨Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩
  have hX : damp S t a * X = 1 ∧ X * damp S t a = 1 := hd.2.2
  have ha : ∀ i, min b.p 1 ≤ (a i).im := fun i =>
    (min_le_left _ _).trans (hr i i.prop).1
  have haz : ∀ i, min b.p 1 ≤ (z i).im := fun i => by simpa [z] using min_le_right b.p 1
  have hA : ∀ i, ‖a i‖ ≤ max b.P 1 := fun i => (hr i i.prop).2.2.trans (le_max_left _ _)
  have hZ : ∀ i, ‖z i‖ ≤ max b.P 1 := fun i => by simpa [z] using le_max_right b.P 1
  have hp := lt_min b.hp zero_lt_one
  have hP : 0 < max b.P 1 := lt_max_of_lt_right zero_lt_one
  have hxy : hs (comm v X) ≤ amp b * hs (comm v Y) :=
    compare S X Y hher v a z ht hp hP ha hA hZ hX hY
  have hyx : hs (comm v Y) ≤ amp b * hs (comm v X) :=
    compare S Y X hher v z a ht hp hP haz hZ hA hY hX
  have hu : u = t/2 * hs (comm v Y) := by
    have hn : 0 < (Fintype.card n:ℝ) := by exact_mod_cast Fintype.card_pos
    rw [show u = (Fintype.card n:ℝ) * (t / (2 * Fintype.card n) * hs (comm f G)) from rfl,
      restrict_comm A f G hg]
    unfold v Y
    field_simp
  rw [hu]
  obtain ⟨h1,h2⟩ := energy_bounds s r f ht b.hp
    (fun i hi => ⟨(hr i hi).1,(hr i hi).2.1⟩)
  constructor
  · refine h2.trans ?_
    unfold upperD
    rw [mul_assoc, mul_left_comm (amp b)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxy (by positivity)) (sq_nonneg _)
  · have hk := (posD b).2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hk.le)
    unfold lowerD
    rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ b.hp.ne'),mul_left_comm]
    exact mul_le_mul_of_nonneg_left hyx (by positivity)
end IV.Compression
