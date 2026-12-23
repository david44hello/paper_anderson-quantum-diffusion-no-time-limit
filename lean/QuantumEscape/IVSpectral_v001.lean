-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVBarycenter_v001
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
variable {g : ℝ → ℝ} {l : ℝ}
theorem mean_bound (hb : ∀ x, |g x| ≤ 1) (l : ℝ) (k : Torus d m) (t : ℝ) :
    ‖mean g l k t‖ ≤ 2 :=
  (norm_integral_le_of_norm_le_const (μ:=torusLaw d m) (f:=obs g l k t)
    (Eventually.of_forall (obs_le hb l k t))).trans (by simp)

theorem fixed_average (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) (hl : 0 < l) (hs : l ≤ 1)
    (i : Fin d) (v T : ℝ) :
    Tendsto (fun m => average (mean g l (axis i v m)) T) atTop
      (𝓝 (average (D (packet d g) l i v) T)) := by
  apply tendsto_integral_of_dominated_convergence (fun s => Real.exp (-s)*2)
  · intro m
    have hm : Measurable (mean g l (axis i v m)) :=
      (obs_cont hg hl hs _).stronglyMeasurable.integral_prod_right.measurable
    apply Measurable.aestronglyMeasurable
    fun_prop
  · exact (integrableOn_exp_neg_Ioi 0).mul_const _
  · intro m
    filter_upwards with s
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (mean_bound hb l _ _) (Real.exp_pos _).le
  · exact Eventually.of_forall fun s => (fixed hg hb hl hs i v (T*s)).const_mul _

/-- Common positive spectral approximants for the actual infinite-volume packet. -/
theorem spectral_limit (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) (hb : ∀ x, |g x| ≤ 1)
    (hl : 0 < l) (hs : l ≤ 1) : SpectralLimit (packet d g) l := by
  apply limits
  intro i v t T L _ _ _
  have hh (m : ℕ) : read3 t T (L*T) (mean g l (axis i v m)) ∈ closure (attainable t T (L*T)) :=
    triple_integral (μ:=torusLaw d m) (obs_cont hg hl hs (axis i v m)).stronglyMeasurable
      (obs_le hb l _) (fun ω => matrix_rep _ _ hn _) _ _ _
  exact isClosed_closure.mem_of_tendsto
    ((fixed hg hb hl hs i v t).prodMk_nhds
      ((fixed_average hg hb hl hs i v T).prodMk_nhds (fixed_average hg hb hl hs i v (L*T))))
    (Eventually.of_forall hh)

theorem of_energy (hd : 3 ≤ d) {e : ℝ} (he : e ∈ Set.Ioo (0:ℝ) (1/100))
    (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) (hb : ∀ x, |g x| ≤ 1)
    (hE : EnergyLink (packet d g) e) : TheoremIV d :=
  of_dynamics hd he ⟨g,hg,hb,hE,1,zero_lt_one,fun _ hl hs => spectral_limit hg hn hb hl hs.le⟩

end IV.Time.Limit
