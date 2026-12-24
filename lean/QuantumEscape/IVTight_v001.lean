-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVGrid_v001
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
theorem lower_sum (b : ∀ m, Torus d m) (w : ∀ m, Torus d m → ℝ) {r : ℝ}
    {f : Site d → ℝ} (hf : HasSum f r)
    (h : ∀ x, Tendsto (fun m => w m (red m x + b m)) atTop (𝓝 (f x)))
    (hp : ∀ m y, 0 ≤ w m y) {a : ℝ} (ha : a < r) :
    ∀ᶠ m in atTop, a < ∑ y, w m y := by
  obtain ⟨s,hs⟩ := (hf.eventually (lt_mem_nhds ha)).exists
  have he : ∀ᶠ m in atTop, ∀ x ∈ s, liftT (red m x) = x := by
    apply s.eventually_all.mpr
    intro x _
    filter_upwards [far x 0] with m hm
    exact lift_red x (by simpa using hm)
  have ht := tendsto_finsetSum s (fun x _ => h x)
  filter_upwards [he,ht.eventually (lt_mem_nhds hs)] with m hm hlt
  apply lt_of_lt_of_le hlt
  have hi : Set.InjOn (fun x => red m x + b m) ↑s := by
    intro x hx y hy e
    rw [← hm x hx,← hm y hy,add_right_cancel e]
  rw [← Finset.sum_image hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hp m i)

def point (i : Fin d) (v : ℝ) (u : StateSpace d) :=
  ∑' x, loss v (coord i x) * ‖u x‖^2

theorem mass_sum (u : StateSpace d) : HasSum (fun x => ‖u x‖^2) (‖u‖^2) := by
  have h := lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) u
  norm_num at h
  exact h

theorem point_sum (i : Fin d) (v : ℝ) (u : StateSpace d) :
    HasSum (fun x => loss v (coord i x) * ‖u x‖^2) (point i v u) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le (fun x =>
    mul_nonneg (loss_range _ _).1 (sq_nonneg _)) ?_ ((mass_sum u).summable.mul_left 2))
  intro x
  exact mul_le_mul_of_nonneg_right (loss_range _ _).2 (sq_nonneg _)

def col (g : ℝ → ℝ) (l t : ℝ) (k b : Torus d m) (ω : TorusConfiguration d m) :=
  ∑ y, score k b y * ‖mat g l t ω y b‖^2

theorem col_limit {g : ℝ → ℝ} (hg : Continuous g) {l : ℝ} (hl : 0 < l) (hs : l ≤ 1)
    (i : Fin d) (v t : ℝ) (ω : Configuration d) (b : ∀ m, Torus d m) :
    Tendsto (fun m => col g l t (axis i v m) (b m) (draw (b m) ω)) atTop
      (𝓝 (point i v (wavepacket g l t ω))) := by
  let w (m) (y : Torus d m) := ‖mat g l t (draw (b m) ω) y (b m)‖^2
  let u := wavepacket g l t ω
  let a (m) := score (axis i v m) (b m)
  have hw (x) : Tendsto (fun m => w m (red m x + b m)) atTop (𝓝 (‖u x‖^2)) :=
    (at_site hg hl hs ω t x b).norm.pow 2
  apply tendsto_order.2
  constructor
  · intro r hr
    exact lower_sum b (fun m y => a m y * w m y) (point_sum i v u)
      (fun x => (score_limit i v x b).mul (hw x))
      (fun m y => mul_nonneg (score_bounds _ _ _).1 (sq_nonneg _)) hr
  · intro r hr
    have h1 := ((mass_sum u).mul_left 2).sub (point_sum i v u)
    have h2 := lower_sum b (fun m y => 2*w m y - a m y*w m y) h1
      (fun x => ((hw x).const_mul 2).sub ((score_limit i v x b).mul (hw x)))
      (fun m y => sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (score_bounds _ _ _).2 (sq_nonneg _)))
      (a:=2*‖u‖^2 - (point i v u + r)/2) (by change point i v u < r at hr;linarith)
    have ht : Tendsto (fun m => ∑ y, w m y) atTop (𝓝 (‖u‖^2)) := mass_limit hg hl hs ω t b
    change point i v u < r at hr
    filter_upwards [h2,ht.eventually (gt_mem_nhds (show ‖u‖^2 < ‖u‖^2+(r-point i v u)/4 by linarith))]
      with m hm hlt
    rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hm
    change ∑ y, a m y*w m y < r
    linarith
end IV.Time.Limit
