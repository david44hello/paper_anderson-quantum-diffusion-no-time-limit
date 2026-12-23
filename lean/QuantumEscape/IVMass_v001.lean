-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVInstances_v001
public import QuantumEscape.IVEvolve_v001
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
def mat (g : ℝ → ℝ) (l t : ℝ) (ω : TorusConfiguration d m) :=
  flow g t (periodicHamiltonian l ω)
theorem at_site {g : ℝ → ℝ} (hg : Continuous g) {l : ℝ} (hl : 0 < l) (hs : l ≤ 1)
    (ω : Configuration d) (t : ℝ) (x : Site d) (b : ∀ m, Torus d m) :
    Tendsto (fun m => mat g l t (draw (b m) ω) (red m x + b m) (b m))
      atTop (𝓝 (wavepacket g l t ω x)) := by
  have h := (entry hl hs ω x b (Complex.continuous_re.comp (pc hg t))).add
    (tendsto_const_nhds (x:=Complex.I) |>.mul (entry hl hs ω x b (Complex.continuous_im.comp (pc hg t))))
  have he : wavepacket g l t ω = flow g t (hamiltonian l ω) (source d) := by
    rw [as_exp hg t (hamiltonian_isSelfAdjoint l ω)]
    rfl
  rw [he]
  exact h

theorem diagonal {g : ℝ → ℝ} (hg : Continuous g) (l t : ℝ)
    (ω : TorusConfiguration d m) (b : Torus d m) :
    ∑ y, ‖mat g l t ω y b‖^2 =
      (cfc (fun x => g x ^ 2) (periodicHamiltonian l ω) b b).re := by
  rw [← squared hg t (periodicHamiltonian_isHermitian_proof d m l ω).isSelfAdjoint]
  change _ = (((mat g l t ω)ᴴ * mat g l t ω : Matrix _ _ ℂ) b b).re
  rw [Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.conjTranspose_apply,← starRingEnd_apply,RCLike.conj_mul,← RCLike.ofReal_pow]
  exact (Complex.ofReal_re _).symm

open scoped InnerProductSpace
theorem norm_sq {g : ℝ → ℝ} (hg : Continuous g) (l t : ℝ) (ω : Configuration d) :
    ‖wavepacket g l t ω‖^2 = (cfc (fun x => g x ^ 2) (hamiltonian l ω) (source d) 0).re := by
  let B := flow g t (hamiltonian l ω)
  have he : wavepacket g l t ω = B (source d) := by
    unfold B;rw [as_exp hg t (hamiltonian_isSelfAdjoint l ω)];rfl
  have hh : ⟪source d, (star B * B) (source d)⟫_ℂ = ((‖wavepacket g l t ω‖^2:ℝ):ℂ) := by
    rw [he,ContinuousLinearMap.star_eq_adjoint]
    change ⟪source d, ContinuousLinearMap.adjoint B (B (source d))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [show star B * B = _ from squared hg t (hamiltonian_isSelfAdjoint l ω)] at hh
  have hr := congrArg Complex.re hh
  rw [Complex.ofReal_re] at hr
  refine hr.symm.trans ?_
  unfold source
  rw [lp.inner_single_left]
  simp
  rfl

theorem mass_limit {g : ℝ → ℝ} (hg : Continuous g) {l : ℝ} (hl : 0 < l) (hs : l ≤ 1)
    (ω : Configuration d) (t : ℝ) (b : ∀ m, Torus d m) :
    Tendsto (fun m => ∑ y, ‖mat g l t (draw (b m) ω) y (b m)‖^2)
      atTop (𝓝 (‖wavepacket g l t ω‖^2)) := by
  have hz (m : ℕ) : red m (0:Site d) = 0 := by funext j;simp [red]
  simp_rw [diagonal hg,norm_sq hg]
  have h := (Complex.continuous_re.tendsto _).comp (entry hl hs ω 0 b (f:=fun x => g x ^ 2) (by fun_prop))
  simp only [Function.comp_def] at h
  simp only [hz,zero_add] at h
  exact h

theorem mass_bound {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) (l t : ℝ)
    (ω : TorusConfiguration d m) (b : Torus d m) :
    ∑ y, ‖mat g l t ω y b‖^2 ≤ 1 := by
  rw [diagonal hg]
  apply le_trans (Complex.re_le_norm _)
  refine (Matrix.norm_apply_le_l2_opNorm _ b b).trans (norm_cfc_le (by norm_num) ?_)
  intro x _
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hb _)
end IV.Time.Limit
