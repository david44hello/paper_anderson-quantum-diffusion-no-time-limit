-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVObservable_v001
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
theorem avg_limit (f : ∀ m, Torus d m → ℝ) {a : ℝ}
    (h : ∀ b : ∀ m, Torus d m, Tendsto (fun m => f m (b m)) atTop (𝓝 a)) :
    Tendsto (fun m => (∑ y, f m y) / Fintype.card (Torus d m)) atTop (𝓝 a) := by
  choose b _ hb using fun m => Finset.exists_max_image Finset.univ
    (fun y => |f m y-a|) Finset.univ_nonempty
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (h b) ε hε] with m hm
  rw [Real.dist_eq] at hm ⊢
  have hn : 0 < (Fintype.card (Torus d m):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_sub' hn.ne',abs_div,abs_of_pos hn,div_lt_iff₀ hn]
  have he := Finset.sum_le_sum (hb m)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  rw [show (Fintype.card (Torus d m):ℝ)*a = ∑ _ : Torus d m, a by simp,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (he.trans_lt ?_)
  rw [mul_comm ε]
  exact mul_lt_mul_of_pos_left hm hn

variable {g : ℝ → ℝ} {l : ℝ}
theorem obs_cont (hg : Continuous g) (hl : 0 < l) (hs : l ≤ 1) (k : Torus d m) :
    Continuous (Function.uncurry (obs g l k)) := by
  change Continuous (fun p : ℝ × TorusConfiguration d m => obs g l k p.1 p.2)
  simp_rw [columns]
  exact (continuous_finsetSum _ (fun b _ => col_cont hg hl hs k b)).div_const _

theorem obs_le (hb : ∀ x, |g x| ≤ 1) (l : ℝ) (k : Torus d m) (t : ℝ)
    (ω : TorusConfiguration d m) : ‖obs g l k t ω‖ ≤ 2 := by
  rw [Real.norm_eq_abs]
  exact matrix_bound _ _ hb _ (fun _ => (wave_norm _ _).le) t

theorem fixed (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) (hl : 0 < l) (hs : l ≤ 1)
    (i : Fin d) (v t : ℝ) :
    Tendsto (fun m => mean g l (axis i v m) t) atTop (𝓝 (D (packet d g) l i v t)) := by
  let F (m : ℕ) (b : Torus d m) := col g l t (axis i v m) b
  have hme (m) (b) : Measurable (F m b) :=
    ((col_cont hg hl hs (axis i v m) b).comp (continuous_const.prodMk continuous_id)).measurable
  have hi (m) (b) : Integrable (F m b) (torusLaw d m) :=
    ⟨(hme m b).aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=2)
      (Eventually.of_forall (col_bound hg hb _ _ _ _))⟩
  have he (m) : mean g l (axis i v m) t =
      (∑ b, ∫ ω, F m b (draw b ω) ∂disorderLaw d) / Fintype.card (Torus d m) := by
    unfold mean
    simp_rw [columns]
    rw [integral_div, integral_finsetSum _ (fun b _ => hi m b)]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    exact ((congrArg (fun μ => ∫ ω, F m b ω ∂μ) (draw_law b)).symm.trans
      (integral_map (draw_meas b).aemeasurable (hme m b).aestronglyMeasurable))
  simp_rw [he,packet_read hg hb hl hs]
  apply avg_limit
  intro b
  apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
  · exact fun m => ((hme _ _).comp (draw_meas _)).aestronglyMeasurable
  · exact integrable_const _
  · exact fun m => Eventually.of_forall (fun ω => col_bound hg hb _ _ _ _ _)
  · exact Eventually.of_forall (fun ω => col_limit hg hl hs i v t ω b)
end IV.Time.Limit
