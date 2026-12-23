-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVWeightTarget_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
open MeasureTheory AndersonAC.AgentS78
open AndersonAC.S2 (binaryValue binaryValue_measurable binary_prefix_suffix binarySuffix_eq_scaled binaryPrefix uniformInterval AuxiliaryLaw SignIndex)
open AndersonAC.SolS2
open AndersonAC.S9 AndersonAC.SolS9 OAI.Anderson
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace IV
variable {d m : ℕ}

def decode (a : ℕ → Bool) : SingleSite := ⟨binaryValue 1 a,binaryValue_one_mem a⟩
theorem mdecode : Measurable decode := (binaryValue_measurable _).subtype_mk
theorem decode_law : AuxiliaryLaw.map decode = uniformSite := by
  have he : MeasurableEmbedding (fun s : SingleSite => (s : ℝ)) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [← he.comap_map (AuxiliaryLaw.map decode), Measure.map_map he.measurable mdecode]
  change Measure.comap _ (AuxiliaryLaw.map (binaryValue 1)) = _
  rw [AndersonAC.S2.binary_uniform (by norm_num : (0:ℝ)<1)]
  have hh : uniformInterval 1 = uniformSite.map (fun s : SingleSite => (s : ℝ)) := by
    rw [uniformSite_map_val]
    norm_num [uniformInterval]
  rw [hh,he.comap_map]

namespace Trace
variable (R : Trace d m)

def draw (i : Torus d m) (j : ℕ) (ω : R.Ω) : SingleSite :=
  decode (fun k => ω.1 (R.tailAt i j k))

theorem mdraw (i : Torus d m) (j : ℕ) : Measurable (R.draw i j) :=
  mdecode.comp (Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_fst)

/-- The second coordinate is independent of any invariant measurable data,
even under the unnormalised measure restricted to the snapshot event. -/
theorem disintegrate {X : Type} [MeasurableSpace X] (i : Torus d m) (j : ℕ)
    {D : Set R.Ω} (hD : R.ProductOn D (R.tailAt i j))
    (K : R.Ω → X) (hK : Measurable K)
    (hinv : ∀ mask ⊆ Set.range (R.tailAt i j), ∀ ω,
      K (signFlip (Torus d m) mask ω) = K ω) :
    (R.μ.restrict D).map (fun ω => (K ω,R.draw i j ω)) =
      ((R.μ.restrict D).map K).prod uniformSite := by
  classical
  symm
  apply Measure.prod_eq
  intro s t hs ht
  let A := K ⁻¹' s
  have ha : MeasurableSet A := hK hs
  have hfix : ∀ mask ⊆ Set.range (R.tailAt i j),
      signFlip (Torus d m) (M := R.M) mask ⁻¹' A = A := by
    intro mask hm
    ext ω
    change K (signFlip _ mask ω) ∈ s ↔ K ω ∈ s
    rw [hinv mask hm]
  have hmap := hD.2.2 A ha hfix
  let g : R.Ω → ℕ → Bool := fun ω k => ω.1 (R.tailAt i j k)
  have hg : Measurable g := Measurable.of_eval fun k => (measurable_pi_apply _).comp measurable_fst
  have hm := congrArg (fun μ : Measure (ℕ → Bool) => μ (decode ⁻¹' t)) hmap
  change (Measure.map g (R.μ.restrict (D ∩ A))) (decode ⁻¹' t) =
    (R.μ (D ∩ A) • AuxiliaryLaw) (decode ⁻¹' t) at hm
  rw [Measure.map_apply hg (mdecode ht), Measure.restrict_apply (hg (mdecode ht)),
    Measure.smul_apply, smul_eq_mul, ← Measure.map_apply mdecode ht, decode_law] at hm
  rw [Measure.map_apply (hK.prodMk (R.mdraw i j)) (hs.prod ht),
    Measure.restrict_apply ((hK.prodMk (R.mdraw i j)) (hs.prod ht)),
    Measure.map_apply hK hs, Measure.restrict_apply ha]
  change R.μ ((A ∩ (g ⁻¹' (decode ⁻¹' t))) ∩ D) = R.μ (A ∩ D) * _
  rw [Set.inter_comm A D, ← hm]
  congr 1
  ext
  simp only [Set.mem_inter_iff]
  tauto
end Trace
end IV

