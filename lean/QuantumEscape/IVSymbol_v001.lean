-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVMoving_v001
public import QuantumEscape.UnitRatio_v001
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
theorem ell_axis (i : Fin d) (v : ℝ) (m : ℕ) :
    ell (axis i v m) = symbol (freq m v) := by
  let k := axis i v m
  have hs (j : Fin d) : (wave k (red m (basisVector j))).re =
      Real.cos (AndersonAC.S3.gridAngle (L:=sideLength m) k j) := by
    have he : red m (basisVector j) = torusBasisVector (m:=m) j := by
      funext r;by_cases h : r = j <;> simp [red,basisVector,torusBasisVector,h]
    rw [he,wave]
    change (AndersonAC.S3.character (L:=sideLength m) k (AndersonAC.S3.basisStep j)).re = _
    rw [AndersonAC.S3.character_basisStep,AndersonAC.S3.stdAddChar_eq_exp_angle,
      AndersonAC.S3.gridAngle_apply,mul_comm,Complex.exp_ofReal_mul_I_re]
  have ht (j : Fin d) : 4 * Real.sin (AndersonAC.S3.gridAngle (L:=sideLength m) k j / 2)^2 =
      2 * (1 - Real.cos (freq m v * coord i (basisVector j))) := by
    have h := hs j
    unfold k at h
    rw [wave_axis,Complex.exp_ofReal_mul_I_re] at h
    have he := Real.cos_two_mul_eq_one_sub (AndersonAC.S3.gridAngle (L:=sideLength m) k j / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    unfold k at *
    linarith
  rw [ell,AndersonAC.S3.laplacianSymbol,Finset.mul_sum]
  change ∑ j, 4 * Real.sin (AndersonAC.S3.gridAngle (L:=sideLength m) k j / 2)^2 = _
  simp_rw [ht]
  rw [Finset.sum_eq_single i]
  · simp [coord,basisVector,symbol]
  · intro j _ h
    simp [coord,basisVector,Ne.symm h]
  · simp

theorem fraction {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    |a/(a+c) - b/(b+c)| ≤ |a-b|/c := by
  rw [div_sub_div _ _ (by positivity : a+c ≠ 0) (by positivity : b+c ≠ 0),
    show a*(b+c)-(a+c)*b=(a-b)*c by ring,abs_div,abs_mul,abs_of_pos hc,
    abs_of_pos (by positivity : 0 < (a+c)*(b+c))]
  rw [div_le_div_iff₀ (by positivity) hc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) hc.le
    (by positivity)) (abs_nonneg _)

theorem grid (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ l, 0 < l → l ≤ 1 → 4*n0 l ≤ m →
      ∀ (i : Fin d) (v : ℝ), |response l (axis i v m) - ratio l m v| ≤ ε := by
  have ht : Tendsto (fun m : ℕ => (4:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop (64*Real.pi/ε))] with m h
  intro l hl hs hm i v
  let K := (4:ℝ)^m
  have hk : 1 ≤ K := one_le_pow₀ (by norm_num)
  have hk' : 0 < K := by positivity
  have he : (sideLength m:ℝ) = K^20 := by unfold sideLength K;push_cast;rw [mul_comm,pow_mul]
  have hp := (u_range hl hs).1
  have hK : 1/4 ≤ l^2*K := by
    unfold u at hp
    have hlt : (4:ℝ)^n0 l ≤ K := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [mul_le_mul_of_nonneg_left hlt (sq_nonneg l)]
  have hden : 1/16 ≤ l^2*eta l m*K^2 := by
    rw [eta_unit]
    change 1/16 ≤ l^2*(u l / K)*K^2
    rw [show l^2*(u l / K)*K^2 = l^2*K*u l by field_simp]
    nlinarith [mul_le_mul hK hp.le (by norm_num) (by positivity)]
  have hh := eta_pos hl m
  rw [response,ell_axis,ratio]
  refine (fraction (sym_range _).1 (sym_range _).1 (by positivity)).trans ?_
  rw [div_le_iff₀ (by positivity),symbol,symbol,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    sub_sub_sub_cancel_left,abs_sub_comm]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((Real.abs_cos_sub_cos_le _ _).trans (freq_error m v)) (by norm_num : (0:ℝ) ≤ 2))
  rw [he,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hk2 : K ≤ K^18 := le_self_pow₀ hk (by decide)
  have hf : 64*Real.pi ≤ K^18 * ε := (div_le_iff₀ hε).mp (h.trans hk2)
  rw [show K^20 = K^2*K^18 by ring]
  nlinarith only [hf,mul_le_mul_of_nonneg_right hden (by positivity : 0 ≤ K^18*ε)]
end IV.Time.Limit
