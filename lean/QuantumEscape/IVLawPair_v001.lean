-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVFinitePair_v001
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
open AndersonAC.S9 AndersonAC.SolS9
def energy (l : ℝ) (k : Torus d m) (a r : ℝ) :=
  ∫ E in seg a r, JG l E k

theorem joint_meas (l η : ℝ) (k : Torus d m) :
    Measurable (fun p : ℝ × TorusConfiguration d m => readout l p.1 η k p.2) := by
  have hg : Measurable (fun p : ℝ × TorusConfiguration d m =>
      matrixResolvent (periodicHamiltonian l p.2) p.1 η) := by
    unfold matrixResolvent
    apply measurable_matrix_inverse.comp
    exact ((continuous_periodicHamiltonian d m l).measurable.comp measurable_snd).sub (by fun_prop)
  unfold readout Compression.J Compression.hs
  fun_prop

theorem energy_int {l : ℝ} (hl : 0 < l) (k : Torus d m) (a r : ℝ) :
    IntegrableOn (fun E => JG l E k) (seg a r) ∧
    Integrable (fun ω => ∫ E in seg a r, readout l E (eta l m) k ω) (torusLaw d m) ∧
    energy l k a r = ∫ ω, (∫ E in seg a r, readout l E (eta l m) k ω) ∂torusLaw d m := by
  let μ := volume.restrict (seg a r)
  have : IsFiniteMeasure μ := by unfold μ seg;infer_instance
  let F (E : ℝ) (ω : TorusConfiguration d m) := readout l E (eta l m) k ω
  have hi : Integrable (Function.uncurry F) (μ.prod (torusLaw d m)) := by
    refine ⟨(joint_meas _ _ _).aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=2/eta l m) ?_⟩
    filter_upwards with p
    obtain ⟨h1,h2⟩ := readout_limits l p.1 _ k (eta_pos hl m) p.2
    change ‖readout l p.1 (eta l m) k p.2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg h1]
    exact h2
  exact ⟨hi.integral_prod_left,hi.integral_prod_right,integral_integral_swap hi⟩

theorem law_pair {l r : ℝ} (hl : 0 < l) (hs : l ≤ 1) (k : Torus d m)
    (he : eta l m ≤ r) (a : ℝ) :
    let Z := average (mean (tent a r) l k) (clock l m)
    energy l k a r ≤ 4*Real.pi*Z + 4*eta l m/r ∧
    Z ≤ 28 * energy l k a (4*r) := by
  let F (ω : TorusConfiguration d m) := average (fun s => obs (tent a r) l k s ω) (clock l m)
  obtain ⟨hi,hf⟩ := av_swap (μ:=torusLaw d m) (obs_cont (tent_cont a r) hl hs k).stronglyMeasurable
    (obs_le (tent_abs a r) l k) (clock l m)
  change Integrable F (torusLaw d m) at hi
  change (∫ ω, F ω ∂torusLaw d m) = average (mean (tent a r) l k) (clock l m) at hf
  let R (b : ℝ) (ω : TorusConfiguration d m) := ∫ E in seg a b, readout l E (eta l m) k ω
  have h (ω : TorusConfiguration d m) : R r ω ≤ 4*Real.pi * F ω + 4*eta l m/r ∧
      F ω ≤ 28 * R (4*r) ω :=
    finite_pair (periodicHamiltonian_isHermitian_proof d m l ω) (wave_norm k) (eta_pos hl m) he a
  have hu := integral_mono (energy_int hl k a r).2.1
    ((hi.const_mul (4*Real.pi)).add (integrable_const (4*eta l m/r))) (fun ω => (h ω).1)
  have hv := integral_mono hi ((energy_int hl k a (4*r)).2.1.const_mul 28) (fun ω => (h ω).2)
  simp only [Pi.add_apply] at hu
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul,hf] at hu
  rw [integral_const_mul,hf] at hv
  rw [(energy_int hl k a r).2.2,(energy_int hl k a (4*r)).2.2]
  exact ⟨hu,hv⟩
end IV.Time.Limit
