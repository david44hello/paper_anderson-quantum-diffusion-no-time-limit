-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVInstances_v001
public import QuantumEscape.IVBand_v001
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
theorem polynomial (l : ℝ) (ω : Configuration d) (b : Torus d m)
    (q : Polynomial ℝ) (x : Site d)
    (hx : ∀ j, |x j| + q.natDegree ≤ ((sideLength m / 4 : ℕ) : ℤ)) :
    Polynomial.aeval (periodicHamiltonian l (draw b ω)) q (red m x + b) b =
    (Polynomial.aeval (hamiltonian l ω) q) (source d) x := by
  rw [Polynomial.aeval_eq_sum_range,Polynomial.aeval_eq_sum_range]
  let ev := (lp.evalCLM ℂ (fun _ : Site d => ℂ) 2 x).comp
    (ContinuousLinearMap.apply ℂ (StateSpace d) (source d))
  change _ = ev _
  rw [map_sum,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  change q.coeff i • ((periodicHamiltonian l (draw b ω))^i) (red m x+b) b =
    q.coeff i • ((hamiltonian l ω ^ i) (source d) x)
  rw [powers l ω b i x (fun j => by have := hx j;omega)]

theorem far (x : Site d) (n : ℕ) :
    ∀ᶠ m in atTop, ∀ j, |x j| + n ≤ ((sideLength m / 4 : ℕ) : ℤ) := by
  rw [Filter.eventually_all]
  intro j
  filter_upwards [side_top.eventually (eventually_ge_atTop (4*((x j).natAbs+n)))] with m hm
  rw [← Int.natCast_natAbs]
  omega

theorem entry {l : ℝ} (hl : 0 < l) (hs : l ≤ 1) (ω : Configuration d) (x : Site d)
    (b : ∀ m, Torus d m) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun m => cfc f (periodicHamiltonian l (draw (b m) ω)) (red m x + b m) (b m))
    atTop (𝓝 (cfc f (hamiltonian l ω) (source d) x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-(2*(d:ℝ)+1)) (2*d+1)
    f hf.continuousOn (ε/3) hp
  filter_upwards [far x q.natDegree] with m hx
  let A := periodicHamiltonian l (draw (b m) ω)
  let H := hamiltonian l ω
  have hA : ‖cfc f A - Polynomial.aeval A q‖ ≤ ε/3 := by
    rw [← cfc_polynomial q _ (periodicHamiltonian_isHermitian_proof d m l _).isSelfAdjoint,
      ← cfc_sub f q.eval _ hf.continuousOn q.continuous.continuousOn]
    apply norm_cfc_le hp.le
    intro z hz
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact (hq z (torus_band hl hs _ hz)).le
  have hH : ‖cfc f H - Polynomial.aeval H q‖ ≤ ε/3 := by
    rw [← cfc_polynomial q _ (hamiltonian_isSelfAdjoint l ω),
      ← cfc_sub f q.eval _ hf.continuousOn q.continuous.continuousOn]
    apply norm_cfc_le hp.le
    intro z hz
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact (hq z (spec_mem hl hs ω hz)).le
  apply lt_of_le_of_lt (dist_triangle _ (Polynomial.aeval A q (red m x+b m) (b m)) _)
  refine lt_of_le_of_lt (add_le_add ?_ ?_ : _ ≤ ε/3 + ε/3) (by linarith)
  · rw [dist_eq_norm]
    exact (Matrix.norm_apply_le_l2_opNorm (cfc f A - Polynomial.aeval A q) (red m x+b m) (b m)).trans hA
  · unfold A
    rw [polynomial l ω (b m) q x hx,dist_comm,dist_eq_norm]
    let B := cfc f H - Polynomial.aeval H q
    have he : ‖source d‖ = 1 := by simp [source,lp.norm_single]
    exact (lp.norm_apply_le_norm (by norm_num) (B (source d)) x).trans
      ((B.le_opNorm _).trans (by rw [he,mul_one]; exact hH))
end IV.Time.Limit
