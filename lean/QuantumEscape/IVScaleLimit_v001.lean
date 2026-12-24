-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVRefMean_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter OAI.Anderson
open scoped ENNReal Topology Matrix.Norms.L2Operator Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace IV.Time.Limit
open Pairs
variable {d m : ℕ}
theorem space_room {r : ℝ} (hr : 0 < r) :
    ∀ᶠ m in atTop, ∀ p : Polynomial ℂ, p.natDegree ≤ reach m →
      2*p.natDegree ≤ sideLength m/4 ∧ gapBound m p r ≤ 7*r := by
  have ht : Tendsto (fun m : ℕ => (4:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop (24*Real.pi/r)),eventually_ge_atTop 1]
    with m hm h1
  intro p hp
  let K := (4:ℕ)^m
  have he : sideLength m = K^20 := by unfold sideLength K;rw [mul_comm,pow_mul]
  have hK : 4 ≤ K := le_self_pow₀ (by norm_num) (by omega)
  have hdeg : p.natDegree ≤ 3*K^4 := hp
  rw [he]
  constructor
  · apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
    have hk : 24 ≤ K^3 := by nlinarith [Nat.pow_le_pow_left hK 3]
    have hh : K^7 ≤ K^20 := Nat.pow_le_pow_right (by omega) (by decide)
    apply le_trans _ hh
    rw [show (7:ℕ) = 3+4 by decide,pow_add]
    nlinarith [Nat.mul_le_mul_right (K^4) hk]
  · unfold gapBound
    rw [he]
    push_cast
    have hK0 : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hc : 24*Real.pi ≤ (K:ℝ)*r := by
      apply (div_le_iff₀ hr).mp
      simpa [K] using hm
    have hq : (p.natDegree:ℝ) ≤ 3*(K:ℝ)^4 := by exact_mod_cast hdeg
    suffices 2*Real.pi / (K:ℝ)^20*p.natDegree*4 ≤ r by linarith
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK0 (by decide : 5 ≤ 20)) hr.le)
    nlinarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (K:ℝ)^4),
      mul_le_mul_of_nonneg_left hq Real.pi_pos.le]

theorem scaled (d : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ l, 0 < l → l ≤ 1 → ∀ (i : Fin d) (v : ℝ),
    |mean g l (axis i v m) (clock l m*s) - D (packet d g) l i v (clock l m*s)| < ε := by
  let r := min (ε/16) 1
  have hr : 0 < r := by unfold r;positivity
  have hr' : r ≤ 1 := min_le_right _ _
  filter_upwards [short d hg hb s hr,space_room hr] with m hm hs
  intro l hl h1 i v
  obtain ⟨p,hp,hfit⟩ := hm l hl h1
  let a := ∫ ω, refScore p l i v ω ∂disorderLaw d
  have hle (n) (hn : 2*p.natDegree ≤ sideLength n/4) (hb' : gapBound n p r ≤ 7*r) :
      |mean g l (axis i v n) (clock l m*s) - a| ≤ 7*r :=
    (ref_mean hg hb hl h1 hr.le hr' hfit hn i v).trans hb'
  have hlim : |D (packet d g) l i v (clock l m*s) - a| ≤ 7*r := by
    apply le_of_tendsto ((fixed hg hb hl h1 i v (clock l m*s)).sub_const a).abs
    filter_upwards [eventually_ge_atTop m,space_room hr] with n hn hroom
    have hpn : p.natDegree ≤ reach n := hp.trans (by
      unfold reach steps
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hn) _))
    exact hle n (hroom p hpn).1 (hroom p hpn).2
  rw [abs_sub_comm] at hlim
  exact (abs_sub_le _ a _).trans_lt ((add_le_add (hle m (hs p hp).1 (hs p hp).2) hlim).trans_lt
    (by linarith [show r ≤ ε/16 from min_le_left _ _]))
end IV.Time.Limit
