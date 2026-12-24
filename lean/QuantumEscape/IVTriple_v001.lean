-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVTraceMean_v001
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
abbrev Triple := ℝ × ℝ × ℝ
def read3 (t T U : ℝ) (f : ℝ → ℝ) : Triple := (f t, average f T, average f U)
def attainable (t T U : ℝ) : Set Triple :=
  {z | ∃ f : ℝ → ℝ, Rep f ∧ read3 t T U f = z}

theorem read3_add {f g : ℝ → ℝ} (hf : Rep f) (hg : Rep g) (t T U : ℝ) :
    read3 t T U (fun s => f s + g s) = read3 t T U f + read3 t T U g := by
  obtain ⟨a,ν,_,hν,rfl⟩ := hf
  obtain ⟨b,μ,_,hμ,rfl⟩ := hg
  have hv (s) : deficit ν a s + deficit μ b s = deficit (ν+μ) (a+b) s := by
    unfold deficit
    rw [integral_add_measure (int_loss ν s) (int_loss μ s)]
    ring
  have hi (L : ℝ) : average (deficit (ν+μ) (a+b)) L =
      average (deficit ν a) L + average (deficit μ b) L := by
    rw [spectral,spectral,spectral,integral_add_measure (int_h ν L) (int_h μ L)]
    ring
  simp only [read3,hv,hi,Prod.mk_add_mk]

theorem read3_mul (f : ℝ → ℝ) (a t T U : ℝ) :
    read3 t T U (fun s => a*f s) = a • read3 t T U f := by
  have he (L : ℝ) : average (fun s => a*f s) L = a * average f L := by
    unfold average
    simp_rw [mul_left_comm _ a (f _), integral_const_mul]
  simp only [read3,he,Prod.smul_mk,smul_eq_mul]

theorem convex (t T U : ℝ) : Convex ℝ (attainable t T U) := by
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩ a b ha hb _
  have h1 := Pairs.mul hf ha
  have h2 := Pairs.mul hg hb
  exact ⟨_,Pairs.add h1 h2,by rw [read3_add h1 h2,read3_mul,read3_mul]⟩

theorem limits {P : Packet d} {l : ℝ}
    (h : ∀ i v t T L, 0 < t → t ≤ T → 1 ≤ L →
      read3 t T (L*T) (D P l i v) ∈ closure (attainable t T (L*T))) : SpectralLimit P l := by
  intro i v t T L ht hT hL
  obtain ⟨z,hz,hlim⟩ := mem_closure_iff_seq_limit.mp (h i v t T L ht hT hL)
  choose f hf he using hz
  choose c ν hc hν hf' using hf
  have heq : z = fun n => read3 t T (L*T) (deficit (ν n) (c n)) := by
    funext n
    rw [← he n,hf' n]
  rw [heq] at hlim
  have a := continuous_fst.continuousAt.tendsto.comp hlim
  have b := continuous_snd.continuousAt.tendsto.comp hlim
  have u := continuous_fst.continuousAt.tendsto.comp b
  have v2 := continuous_snd.continuousAt.tendsto.comp b
  exact ⟨c,ν,hν,hc,a,u,v2⟩
end IV.Time.Limit
