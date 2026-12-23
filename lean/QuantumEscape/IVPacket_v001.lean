-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVInstances_v001
public import QuantumEscape.IVMeasure_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time
open OAI.Anderson
variable {d : ℕ}

open scoped Topology

def wavepacket (g : ℝ → ℝ) (l t : ℝ) (ω : Configuration d) :=
  cfc g (hamiltonian l ω) (psi l t ω)
def packet (d : ℕ) (g : ℝ → ℝ) : Packet d :=
  fun l t => hold (cloud (wavepacket g l t))

theorem pow_psi (l t : ℝ) (n : ℕ) (x : Site d) :
    Measurable (fun ω : Configuration d => ((hamiltonian l ω)^n) (psi l t ω) x) := by
  induction n generalizing x with
  | zero => simp_rw [pow_zero]; exact psi_meas l t x
  | succ n ih =>
    simp_rw [pow_succ']
    change Measurable (fun ω : Configuration d => hamiltonian l ω
      (((hamiltonian l ω)^n) (psi l t ω)) x)
    simp_rw [hamiltonian_apply]
    apply Measurable.add
    · apply Measurable.neg
      apply Finset.measurable_fun_sum
      intro j _
      exact (ih _).add (ih _)
    · exact (measurable_const.mul ((measurable_subtype_coe.comp
        (measurable_pi_apply x)).complex_ofReal)).mul (ih _)

theorem poly_psi (l t : ℝ) (p : Polynomial ℝ) (x : Site d) :
    Measurable (fun ω : Configuration d =>
      (Polynomial.aeval (hamiltonian l ω) p) (psi l t ω) x) := by
  let ev (ω : Configuration d) := (lp.evalCLM ℂ (fun _ : Site d => ℂ) 2 x).comp
    (ContinuousLinearMap.apply ℂ (StateSpace d) (psi l t ω))
  change Measurable (fun ω => ev ω (Polynomial.aeval (hamiltonian l ω) p))
  simp_rw [Polynomial.aeval_eq_sum_range,map_sum]
  apply Finset.measurable_fun_sum
  intro i _
  exact (pow_psi l t i x).const_smul (p.coeff i)

theorem packet_meas {g : ℝ → ℝ} (hg : Continuous g) {l : ℝ} (hl : 0 < l)
    (hs : l ≤ 1) (t : ℝ) (x : Site d) :
    Measurable (fun ω : Configuration d => wavepacket g l t ω x) := by
  choose q hq using fun n : ℕ => approx d hg (show 0 < (1/2:ℝ)^n by positivity)
  refine measurable_of_tendsto_metrizable (fun n => poly_psi l t (q n) x) (tendsto_pi_nhds.mpr ?_)
  intro ω
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  intro n
  rw [dist_comm,dist_eq_norm]
  let Q := cfc g (hamiltonian l ω) - Polynomial.aeval (hamiltonian l ω) (q n)
  exact (lp.norm_apply_le_norm (by norm_num) (Q (psi l t ω)) x).trans
    ((Q.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) (psi_bound _ _ _)).trans
      (hq n l hl hs ω)))

theorem cfc_bound {g : ℝ → ℝ} (hb : ∀ x, |g x| ≤ 1) (l : ℝ) (ω : Configuration d) :
    ‖cfc g (hamiltonian l ω)‖ ≤ 1 := norm_cfc_le (by norm_num) fun x _ => by
      rw [Real.norm_eq_abs];exact hb _

theorem packet_probability {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    {l : ℝ} (hl : 0 < l) (hs : l ≤ 1) (t : ℝ) :
    IsProbabilityMeasure (packet d g l t) := by
  apply hold_prob
  rw [cloud_mass _ (packet_meas hg hl hs t)]
  refine le_trans (b:=∫⁻ _ : Configuration d, (1:ℝ≥0∞) ∂disorderLaw d) ?_ (by simp)
  apply lintegral_mono
  intro ω
  have h : ‖wavepacket g l t ω‖ ≤ 1 :=
    ((cfc g (hamiltonian l ω)).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (psi_bound _ _ _)).trans (cfc_bound hb _ _))
  exact ENNReal.ofReal_le_one.mpr (pow_le_one₀ (norm_nonneg _) ((cut_bound _ _).trans h))

end IV.Time

