-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVScaleLimit_v001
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
abbrev posTime := volume.restrict (Set.Ioi (0:ℝ))
theorem integrable_avg {f : ℝ → ℝ} (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ 2) (T : ℝ) :
    Integrable (fun s => Real.exp (-s)*f (T*s)) posTime := by
  refine ((integrableOn_exp_neg_Ioi 0).mul_const 2).mono' (by fun_prop) ?_
  filter_upwards with s
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (hb _) (Real.exp_pos _).le

theorem moving (d : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ l, 0 < l → l ≤ 1 → ∀ (i : Fin d) (v : ℝ),
      |average (mean g l (axis i v m)) (clock l m) - A (packet d g) l i v m| < ε := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose m hm l hl hs i v he using hn
  have ht : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  let F (n : ℕ) := mean g (l n) (axis (i n) (v n) (m n))
  let G (n : ℕ) := D (packet d g) (l n) (i n) (v n)
  let T (n : ℕ) := clock (l n) (m n)
  have mm (n j) : Measurable (mean g (l n) (axis (i n) (v n) j)) :=
    (obs_cont hg (hl n) (hs n) _).stronglyMeasurable.integral_prod_right.measurable
  have mg (n) : Measurable (G n) := measurable_of_tendsto_metrizable (mm n)
    (tendsto_pi_nhds.mpr (fixed hg hb (hl n) (hs n) (i n) (v n)))
  have bf (n t) : ‖F n t‖ ≤ 2 := mean_bound hb _ _ t
  have bg (n t) : ‖G n t‖ ≤ 2 :=
    le_of_tendsto (fixed hg hb (hl n) (hs n) (i n) (v n) t).norm
      (Eventually.of_forall fun _ => mean_bound hb _ _ _)
  let f (n : ℕ) (s : ℝ) := Real.exp (-s)*F n (T n*s) - Real.exp (-s)*G n (T n*s)
  have hi (n : ℕ) : Integrable (f n) posTime :=
    (integrable_avg (mm n (m n)) (bf n) (T n)).sub (integrable_avg (mg n) (bg n) (T n))
  have h : Tendsto (fun n => ∫ s, f n s ∂posTime) atTop
      (𝓝 (∫ _s, (0:ℝ) ∂posTime)) := by
    apply tendsto_integral_of_dominated_convergence (fun s => Real.exp (-s)*4)
    · exact fun n => (hi n).aestronglyMeasurable
    · exact (integrableOn_exp_neg_Ioi 0).mul_const _
    · intro n
      filter_upwards with s
      unfold f
      rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ((add_le_add (bf _ _) (bg _ _)).trans
        (by norm_num))) (Real.exp_pos _).le
    · filter_upwards with s
      have hc : Tendsto (fun n => F n (T n*s)-G n (T n*s)) atTop (𝓝 0) := by
        apply Metric.tendsto_nhds.mpr
        intro r hr
        filter_upwards [ht.eventually (scaled d hg hb s hr)] with n hh
        rw [Real.dist_eq,sub_zero]
        exact hh _ (hl n) (hs n) _ _
      simpa only [f,mul_sub,mul_zero] using hc.const_mul (Real.exp (-s))
  rw [integral_zero] at h
  obtain ⟨n,hn⟩ := (h.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε by simpa using hε))).exists
  unfold f at hn
  rw [integral_sub (integrable_avg (mm n (m n)) (bf n) (T n))
    (integrable_avg (mg n) (bg n) (T n))] at hn
  exact (not_lt_of_ge (he n)) hn
end IV.Time.Limit
