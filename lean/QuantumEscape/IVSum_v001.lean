-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVDecay_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
/- Adapted from Yao Xu's AndersonAC.AgentS78.Construction at 27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace IV.Trace
variable {d m : ℕ} (R : Trace d m)

def cost (d : ℕ) (K c ch : ℝ) (j : ℕ) := (1+Real.pi*2^j)*risk d K c ch j

omit [AndersonAC.S78.Ratio] in
theorem sum_small (d r : ℕ) {K c ch ε : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hh : 0 < ch)
    (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ l : ℝ, 0 < l → l < b → ∀ J : ℕ,
      ∑ j ∈ Finset.Ioc (n0 l) J, cost d K c ch j ≤ ε*l^r := by
  obtain ⟨N,hN⟩ := decay d r hK hc hh (show 0 < ε / 2^r by positivity)
  refine ⟨1/4^N,by positivity,?_⟩
  intro l hl hs J
  obtain ⟨hn,h1⟩ := small hl hs
  have hu := (u_range hl h1).1
  have hk : 1 ≤ 2 * (l * 2 ^ n0 l) := by
    rw [← (div_eq_iff (by positivity : (2:ℝ) ^ n0 l ≠ 0)).mp (coupling hl)]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 3 * u l),Real.sqrt_nonneg (3 * u l)]
  let g := fun j : ℕ => (1/2:ℝ)^j
  calc
    _ ≤ ∑ j ∈ Finset.Ioc (n0 l) J, (ε*l^r/2)*g j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := (Finset.mem_Ioc.mp hj).1
      have hb := hN j (by omega)
      have hm : 1 ≤ 2 * (l * 2 ^ j) := hk.trans (by gcongr; norm_num)
      have hh' := pow_le_pow_left₀ zero_le_one hm r
      rw [one_pow,mul_pow,mul_pow] at hh'
      rw [add_mul,one_mul,pow_add,pow_mul,← pow_mul,mul_comm r j,pow_mul] at hb
      unfold cost g
      rw [div_pow,one_pow,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
      have ha : 0 < (2:ℝ)^j := by positivity
      have hz : 0 < (2:ℝ)^r := by positivity
      apply le_of_mul_le_mul_left _ (show 0 < ((2:ℝ)^j)^r by positivity)
      calc
        _ ≤ ε / 2^r / 2 := by convert hb using 1; ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hh' he.le
          field_simp
          nlinarith
    _ = (ε*l^r/2) * ∑ j ∈ Finset.Ioc (n0 l) J, g j := by rw [Finset.mul_sum]
    _ ≤ (ε*l^r/2) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hg : Summable g := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine (hg.sum_le_tsum _ (fun j _ => by unfold g; positivity)).trans ?_
      unfold g
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    _ = _ := by ring

end IV.Trace

