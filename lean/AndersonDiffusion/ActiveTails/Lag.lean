-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import AndersonDiffusion.ActiveTails.LagTarget

/-!
# The diagonal of the damped resolvent after the last sweep

`LagInputs` holds: at the dampings `u / 4^m`, `m ≥ 4 n₀`, the diagonal of the damped resolvent is
close to the damping at every active site. It follows from the construction for every damping. The
imaginary part is the bound for `q_i - p_i` in Proposition 2.1(1), and the proof of Lemma 5.3(2)
uses it.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IV
theorem exact_lag_inputs (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    LagInputs d e := by
  obtain ⟨F,c,ch,C,hc,hch,hC,q,hq,K,hK,h⟩ := exact_every_inputs d hd e he
  refine ⟨F,F.B,F.hB,c,ch,C,hc,hch,hC,q,hq,K,hK,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,h⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro l hl hs E hE m hm
  have hfirst : n0 l + 1 ≤ m := by
    have h1 := (h l hl hs E hE (4 * n0 l + 1) (by omega)).2.2.2.2.1
    omega
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h l hl hs E hE m hfirst
  have hu : 0 < u l := lt_trans (by norm_num) h4.1
  refine ⟨h1,(unit_ratio m hu).1.symm.trans h2,h3,h4,h5,h6,fun P hp hu' hf => ?_⟩
  obtain ⟨hlaw,ρ,hρ,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11⟩ := h7 P hp hu' hf
  refine ⟨hlaw,ρ,hρ,g1,g2,g3,g4,g5,g6,g7,g8,?_,g10 (by rw [hp] at *; exact hm),g11⟩
  intro ω hexc hgood i hi
  have hlag := (g9 ω hexc hgood).2.2.1 i hi
  rwa [(unit_ratio m (by change 0 < P.u; rw [hu']; exact hu)).1] at hlag
end IV
