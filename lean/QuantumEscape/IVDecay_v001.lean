-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVRisk_v001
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

open Filter
open scoped Topology
omit [AndersonAC.S78.Ratio] in
/-- A scalar consequence of Xu's asymptotic bound at an auxiliary dimension.
No change is made to the random system. -/
theorem pay_power (D : ℕ) {q : ℝ} (hq : 0 < q) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ j : ℕ in atTop, (4:ℝ)^(D*j) * birthBound q (j-1) < b := by
  filter_upwards [(AndersonAC.SolS78.abort_bound_tendsto_proof D q 0 hq le_rfl).eventually
    (gt_mem_nhds hb),eventually_ge_atTop 1] with j h hj
  refine lt_of_le_of_lt ?_ h
  unfold AndersonAC.SolS78abort.abortBound birthBound
  rw [zero_mul,add_zero,one_mul,
    show (4:ℝ)^(D*j) = Real.exp (((D*j:ℕ):ℝ)*Real.log 4) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num)], ← Real.exp_add,Real.exp_le_exp]
  rw [Nat.cast_sub hj]
  push_cast
  rw [← sub_eq_add_neg]
  apply sub_le_sub
  · have hp := Real.log_pos (by norm_num : (1:ℝ)<4)
    nlinarith [show 0 ≤ (D:ℝ)*j*Real.log 4 by positivity]
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg (α:=ℝ) j)]) hq.le)

omit [AndersonAC.S78.Ratio] in
theorem decay (d r : ℕ) {K c ch ε : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (hh : 0 < ch)
    (he : 0 < ε) :
    ∃ N : ℕ, ∀ j ≥ N, (2:ℝ)^((r+1)*j) * ((1+Real.pi*2^j)*risk d K c ch j) ≤ ε / 2 := by
  let D := r+1+1+10*d
  let C := (1+Real.pi)*2^d*(2+historySize d K)^d
  have hC := one_le_historySize (d:=d) hK
  have hcp : 0 < C := by unfold C; positivity
  have h1 := pay_power D hc (ε/(4*C)) (by positivity)
  have h2 := pay_power D hh (ε/(4*C)) (by positivity)
  apply eventually_atTop.mp
  filter_upwards [h1,h2] with j hj hk
  have hs : birthBound c j ≤ birthBound c (j-1) := birthBound_anti_scale hc.le (by omega)
  have hpos : 0 < birthBound ch (j-1) := Real.exp_pos _
  have hp : 0 < birthBound c j := Real.exp_pos _
  have hbase : 1 ≤ (4:ℝ)^j := one_le_pow₀ (by norm_num)
  have ha : 1 + Real.pi * 2^j ≤ (1+Real.pi) * 4^j := by
    rw [add_mul,one_mul]
    exact add_le_add hbase (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) Real.pi_pos.le)
  have hvol : 1 + (1+historySize d K) * 4^(10*j) ≤
      (2+historySize d K) * 4^(10*j) := by
    linarith [one_le_pow₀ (n:=10*j) (by norm_num : (1:ℝ)≤4)]
  calc
    _ ≤ (4:ℝ)^((r+1)*j) * (((1+Real.pi)*4^j) *
        (2^d*((2+historySize d K)*4^(10*j))^d *
        (birthBound ch (j-1) + birthBound c (j-1)))) := by
      unfold risk
      have hp' := hp.trans_le hs
      gcongr <;> norm_num
    _ = C * (4^(D*j)*birthBound ch (j-1) + 4^(D*j)*birthBound c (j-1)) := by
      unfold C D
      rw [mul_pow,← pow_mul,show (r+1+1+10*d)*j = (r+1)*j + j + 10*j*d by ring,
        pow_add,pow_add]
      ring
    _ ≤ C * (ε/(4*C) + ε/(4*C)) := mul_le_mul_of_nonneg_left
      (add_le_add hk.le hj.le) hcp.le
    _ = _ := by field_simp; ring
end IV.Trace

