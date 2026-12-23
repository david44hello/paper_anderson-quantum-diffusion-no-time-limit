-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVCosine_v001
public import QuantumEscape.IVClock_v001
public import QuantumEscape.UnitRatio_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time

theorem sym_range (v : ℝ) : 0 ≤ symbol v ∧ symbol v ≤ v^2 := by
  unfold symbol
  constructor <;> linarith [Real.cos_le_one v,Real.one_sub_sq_div_two_le_cos (x:=v)]

theorem ratios {l : ℝ} (hl : 0 < l) (hs : l ≤ 1) (m j : ℕ) :
    1/3 ≤ ratio l (m+j) (seed l (m+j)) ∧ ratio l m (seed l (m+j)) ≤ 1/4^j := by
  let k := seed l (m+j)
  have ht := eta_pos hl (m+j)
  have ht' := eta_pos hl m
  have hk : k^2 = l^2 * eta l (m+j) := by
    unfold k seed
    rw [mul_pow,Real.sq_sqrt ht.le]
  have hk1 : k^2 ≤ 1 := by
    rw [hk]
    have he : eta l (m+j) ≤ 1 := by
      rw [eta_unit]
      exact (div_le_self ((show (0:ℝ)<1/4 by norm_num).trans
      (u_range hl hs).1).le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=m+j))).trans (u_range hl hs).2
    exact (mul_le_of_le_one_left ht.le (pow_le_one₀ hl.le hs)).trans he
  obtain ⟨hp,hq⟩ := sym_range k
  have hlow : k^2/2 ≤ symbol k := by
    unfold symbol
    nlinarith only [Real.cos_le_one_sub_sq_div_two_add_pow_four k,
      mul_le_mul_of_nonneg_left hk1 (sq_nonneg k),sq_nonneg k]
  change 1/3 ≤ ratio l (m+j) k ∧ ratio l m k ≤ 1/4^j
  unfold ratio
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have he : k^2 * 4^j = l^2 * eta l m := by
      rw [hk,eta_unit,eta_unit,pow_add]
      field_simp
    linarith only [he,hp,mul_le_mul_of_nonneg_right hq (by positivity : (0:ℝ) ≤ 4^j)]

theorem seed_bound {l t : ℝ} (hl : 0 < l) (ht : 0 < t) {m : ℕ} (hc : t ≤ clock l m)
    (j : ℕ) : (seed l (m+j) * scale l t)^2 ≤ 1 := by
  have hη := eta_pos hl (m+j)
  have htm : t ≤ clock l (m+j) := by
    rw [shift hl]
    exact hc.trans (le_mul_of_one_le_left (ht.le.trans hc) (one_le_pow₀ (by norm_num)))
  have he := (le_div_iff₀ (by positivity : 0 < 2 * eta l (m+j))).mp htm
  unfold seed scale
  rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt hη.le,Real.sq_sqrt ht.le]
  field_simp
  nlinarith only [he,mul_nonneg hη.le ht.le]

theorem small_ratio {l t B : ℝ} (hl : 0 < l) (ht : 0 < t) (hB : 0 < B) {m : ℕ}
    (hc : clock l m < 4*t) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/(B*scale l t)) :
    ratio l m v ≤ 8/B^2 := by
  have hη := eta_pos hl m
  obtain ⟨hp,hq⟩ := sym_range v
  have hs : 0 < scale l t := by unfold scale; positivity
  have hh := (div_lt_iff₀ (by positivity : 0 < 2 * eta l m)).mp hc
  have he : v^2 * B^2 ≤ 8 * (l^2 * eta l m) := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hv' 2) (sq_nonneg B))
    unfold scale
    rw [div_pow,mul_pow,div_pow,Real.sq_sqrt ht.le]
    field_simp
    nlinarith only [hh]
  apply (div_le_div_iff₀ (by positivity : 0 < symbol v + l^2 * eta l m) (by positivity)).mpr
  linarith only [he,hp,mul_le_mul_of_nonneg_right hq (sq_nonneg B)]

end IV.Time

