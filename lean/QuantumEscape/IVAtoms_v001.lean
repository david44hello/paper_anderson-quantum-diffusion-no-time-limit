-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVReduction_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time
open scoped Matrix ComplexConjugate Topology NNReal
open IV.Compression
namespace Pairs

/-- Positive frequency representation, including its constant. -/
def Rep (f : ℝ → ℝ) : Prop :=
  ∃ c : ℝ, ∃ ν : Measure ℝ, 0 ≤ c ∧ IsFiniteMeasure ν ∧ f = deficit ν c

theorem atom (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (w : ℝ) :
    Rep (fun s => u + v * loss s w) := by
  let r : ℝ≥0 := ⟨v,hv⟩
  refine ⟨u,r • Measure.dirac w,hu,inferInstance,?_⟩
  funext s
  rw [deficit,integral_smul_nnreal_measure,integral_dirac]
  rfl

theorem add {f g : ℝ → ℝ} (hf : Rep f) (hg : Rep g) : Rep (fun s => f s + g s) := by
  obtain ⟨c,ν,hc,hν,rfl⟩ := hf
  obtain ⟨b,μ,hb,hμ,rfl⟩ := hg
  refine ⟨c+b,ν+μ,by positivity,inferInstance,?_⟩
  funext s
  unfold deficit
  rw [integral_add_measure (int_loss ν s) (int_loss μ s)]
  ring

theorem mul {f : ℝ → ℝ} (hf : Rep f) {a : ℝ} (ha : 0 ≤ a) :
    Rep (fun s => a*f s) := by
  obtain ⟨c,ν,hc,hν,rfl⟩ := hf
  let r : ℝ≥0 := ⟨a,ha⟩
  refine ⟨a*c,r • ν,by positivity,inferInstance,?_⟩
  funext s
  unfold deficit
  rw [mul_add,integral_smul_nnreal_measure]
  rfl

theorem sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, Rep (f i)) : Rep (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,0,le_rfl,inferInstance,?_⟩
    funext t
    simp [deficit]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact add (hf i) ih

def amp (a x t : ℝ) : ℂ := (a : ℂ) * Complex.exp (((-t*x:ℝ):ℂ)*Complex.I)

theorem amp_diff (a b x y t : ℝ) :
    ‖amp a x t - amp b y t‖^2 = (a-b)^2 + 2*a*b*loss t (x-y) := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
  simp only [amp,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,neg_mul,
    Real.cos_neg,Real.sin_neg,loss,mul_sub,Real.cos_sub]
  ring

end Pairs
end IV.Time
