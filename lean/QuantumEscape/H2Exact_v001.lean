-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H2Initial_v001
public import AndersonAC.AgentS78.Construction.TileCoreA2Bounds
public import AndersonAC.AgentS78.Construction.WP10Join
@[expose] public section
/- Derived from Yao Xu, anderson-ac-lean4 27247591f6ccabad193e530c2babcffe4fc7fd96,
Apache-2.0. Retain probabilities and the concrete completion event before erasing witnesses. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
namespace AndersonAC.AgentS78
open AndersonAC.S78
open AndersonAC.S2 (RandomSources Query sourcesLaw querySigns SignIndex)
theorem named_phases' (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hCT : ActiveCTStatement d) (hbridge : StartBridgeStatement)
    (hT : SweepTransportStatement d) (hTCT : TerminalCTStatement d)
    (hclr : ClearingPhasePackage d)
    (hRTV : RunTVClosureStatement d) (hAT : RunAllTerminalStatement d) :
    ∀ C : ℝ, 1 ≤ C → ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧
      ∃ N₀ : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      ∃ B : BoxInvariantK d m n₀ u E Cr cp cg c Cg P, Named P E B.rec₀ B.ts₀ B.cl₀ :=
  named_phases d hd e₂ he₂ hCT hbridge
    (sweepEndUniform_of_parts hT (sweepRowTail_proof d) hTCT) hclr hRTV hAT
theorem named_phases'' (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hCT : ActiveCTStatement d) (hbridge : StartBridgeStatement)
    (hT : SweepTransportStatement d) (hTCT : TerminalCTStatement d)
    (hclr : ClearingPhasePackage d)
    (hTT : TileTrueValuesStatement) (hCTV : ClearingTrueValuesStatement)
    (hAT : RunAllTerminalStatement d) :
    ∀ C : ℝ, 1 ≤ C → ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧
      ∃ N₀ : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      ∃ B : BoxInvariantK d m n₀ u E Cr cp cg c Cg P, Named P E B.rec₀ B.ts₀ B.cl₀ :=
  named_phases' d hd e₂ he₂ hCT hbridge hT hTCT hclr
    (runTVClosure_of_parts hTT hCTV) hAT
theorem named_contracts (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hCT : ActiveCTStatement d) (hbridge : StartBridgeStatement)
    (hT : SweepTransportStatement d) (hTCT : TerminalCTStatement d)
    (hclr : ClearingPhasePackage d)
    (hTT : TileTrueValuesStatement) (hCTV : ClearingTrueValuesStatement) :
    ∀ C : ℝ, 1 ≤ C → ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧
      ∃ N₀ : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      ∃ B : BoxInvariantK d m n₀ u E Cr cp cg c Cg P, Named P E B.rec₀ B.ts₀ B.cl₀ :=
  named_phases'' d hd e₂ he₂ hCT hbridge hT hTCT hclr hTT hCTV
    runAllTerminal_proof
theorem named_of_boxInvariantsK' (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (htmark : TileMarkingStatement) (htquery : TileQueryStatement)
    (htpat : TilePatternStatement) (htabort : TileAbortStatement)
    (hthalt : TileHaltPatternStatement)
    (hcmeas : ∀ [AndersonAC.S78.Ratio], ∀ (m n₀ j : ℕ) (u : ℝ) (y : Torus d m),
      (clearingBlock (d := d) (m := m) n₀ j u y).IsMeasurable)
    (hTTB : ∀ C : ℝ, 1 ≤ C → TileTrialBoundStatement d C)
    (hbox : ∀ C : ℝ, 1 ≤ C → ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧
      ∃ N₀ : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      ∃ B : BoxInvariantK d m n₀ u E Cr cp cg c Cg P, Named P E B.rec₀ B.ts₀ B.cl₀) :
    NamedFamily d e₂ :=
  named_of_boxInvariantsK d hd e₂ htmark htquery htpat htabort hthalt hcmeas
    (fun m => clearingFailGuarded_proof d m) (fun m => clearingCoreRadius_proof d m)
    (fun m => clearingEligibleIntro_proof d m) hTTB hbox

theorem named_closedMT (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hcmeas : ∀ [AndersonAC.S78.Ratio], ∀ (m n₀ j : ℕ) (u : ℝ) (y : Torus d m),
      (clearingBlock (d := d) (m := m) n₀ j u y).IsMeasurable)
    (hTTB : ∀ C : ℝ, 1 ≤ C → TileTrialBoundStatement d C) :
    NamedFamily d e₂ :=
  named_of_boxInvariantsK' d hd e₂ tileMarkingStatement_proof
    tileQueryStatement_proof tilePatternStatement_proof tileAbortStatement_proof
    tileHaltPatternStatement_proof hcmeas hTTB
    (named_contracts d hd e₂ he₂ (activeCT_proof d hd) startBridge_proof
      (sweepTransport_proof d) (terminalCT_proof d)
      (clearingPhasePackage_closed d hd (clearingBoundR_proof d hd)) tileTrueValues_proof
      clearingTrueValues_proof)


theorem named_realisation (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ) (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) :
    NamedFamily d e₂ :=
  named_closedMT d hd e₂ he
    (fun _ n₀ j u y => clearingBlock_measurable n₀ j u y)
    (fun C hC => tileTrialBound_of_crossing d C
      (tileCrossing_of_pieces2 d C tileSlotDescription_proof tileSlotLaw_proof
        (tileMonitorBounds2_proof d C hC)
        (tileFailCrossing_of_transfer d C (tileTransfer_proof d C hC))))


end AndersonAC.AgentS78

namespace IV
open AndersonAC.AgentS78
/-- Appendix G, H2(3). The failure event is computed by running the actual blocks. -/
theorem exact_h2 (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    Exact d e :=
  named_limit (named_realisation d hd e he)
end IV
