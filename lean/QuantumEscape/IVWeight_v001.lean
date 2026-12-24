-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVWeightJoint_v001
@[expose] public section
open MeasureTheory AndersonAC.AgentS78
open AndersonAC.S2 (binaryValue binaryValue_measurable binary_prefix_suffix binarySuffix_eq_scaled binaryPrefix uniformInterval AuxiliaryLaw SignIndex)
open AndersonAC.SolS2
open AndersonAC.S9 AndersonAC.SolS9 OAI.Anderson
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace IV
variable {d m : ℕ}

theorem exact_spectral_inputs (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    SpectralInputs d e := by
  obtain ⟨F,c,ch,C,hc,hch,hC,q,hq,K,hK,h⟩ := exact_physical_inputs d hd e he
  refine ⟨F,c,ch,C,hc,hch,hC,q,hq,K,hK,?_⟩
  intro r ε hε
  obtain ⟨δ,hδ,H⟩ := h ε hε
  obtain ⟨b,hb,hB⟩ := Trace.sum_small d r hK hc hch hε
  refine ⟨min δ b,lt_min hδ hb,?_⟩
  intro _ l hl hlt E hE m hm
  obtain ⟨hcoupling,hη,hp,hu,hn,hPlan,hR⟩ := H l hl (lt_min_iff.mp hlt).1 E hE m hm
  refine ⟨hcoupling,hη,hp,hu,hn,hPlan,?_⟩
  intro P hn₀ hPu hf
  obtain ⟨hLaw,ρ,hρ,hmS,hfail,hr,hfin,hx,hused,h2,ha,hmodes,hph,hj,hs⟩ := hR P hn₀ hPu hf
  let R : Trace d m := ⟨P,E,ρ⟩
  have hw := R.weighted hl hu.1 hn₀
  refine ⟨hLaw,ρ,hρ,hmS,hfail,hr,hfin,hx,hused,h2,ha,hmodes,hph,hw,?_,hj,hs⟩
  apply R.removed hd hK (by change 1/4 < P.u; rw [hPu]; exact hu.1)
    hf h2.1 h2.2.1 hmS (by change P.n₀ ≤ m; omega) hw
  simpa only [R,hn₀] using hB l hl (lt_min_iff.mp hlt).2 (m/2)

end IV
