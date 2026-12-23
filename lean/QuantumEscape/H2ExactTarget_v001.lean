-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H2Rate_v001
public import QuantumEscape.H2Schedule_v001
public import AndersonAC.AgentS78.Construction.BoxAssembly
public import AndersonAC.AgentS78.Construction.InitialRecord
@[expose] public section
/- Event specification. Initial conditions from Xu's BoxPhases,
   under the product source law, followed through stage m+1. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw)
noncomputable section
namespace IV
variable {d m : ℕ}

def start [AndersonAC.S78.Ratio] (P : TilePlan d m) (E : ℝ) (ρ : ℂ) : RunRecord d m :=
  initialRecord P.n₀ P.u E ρ (sweepTheta P.u m (P.n₀ + 1))
    (sweepScale P.u m (P.n₀ + 1)) ⟨0, BirthType.tile, site₀ d m⟩

def damping [AndersonAC.S78.Ratio] (P : TilePlan d m) (E : ℝ) (ρ : ℂ) : Prop :=
  IsDampedEndpoint (initialEndpoint d m E (stageScale P.u P.n₀ m) ρ)
    (fun _ => ρ) (stageScale P.u P.n₀ m)

def completed [AndersonAC.S78.Ratio] (P : TilePlan d m) (E : ℝ) (ρ : ℂ) :
    Set (RandomSources (Torus d m) (tileOrderSize P)) :=
  let r := start P E ρ
  let t := initScratch r
  let b := clearInitScratch 0 P.u (site₀ d m) r
  iv_complete (tileOrderSize P) (scheduleBlocks (runOp P t b (clrOf P.n₀ P.u))) r

/-- This proposition has no process or probability premise. -/
def Exact (d : ℕ) (e : ℝ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ [AndersonAC.S78.Ratio], ∀ l : ℝ, 0 < l → l < δ →
    ∀ E ∈ window d e, ∀ m : ℕ, n0 l + 1 ≤ m →
    OAI.Anderson.scaleCoupling (n0 l) (u l) = l ∧
    AndersonAC.S78.dampHeight m (u l) = eta l m ∧
    0 < eta l m ∧ u l ∈ Set.Ioc (1/4 : ℝ) 1 ∧
    (∃ P : TilePlan d m, P.n₀ = n0 l ∧ P.u = u l ∧
      ∀ j, StageCoverFacts K ((4 : ℝ)^6 * K) P.u P.n₀ j (P.cover j)) ∧
    ∀ P : TilePlan d m, P.n₀ = n0 l → P.u = u l →
    (∀ j, StageCoverFacts K ((4 : ℝ)^6 * K) P.u P.n₀ j (P.cover j)) →
    (sourcesLaw (Torus d m) (tileOrderSize P)).map trueConfig = OAI.Anderson.torusLaw d m ∧
    ∃ ρ : ℂ, damping P E ρ ∧
      let μ := sourcesLaw (Torus d m) (tileOrderSize P)
      let S := completed P E ρ
      MeasurableSet S ∧ μ.real Sᶜ ≤ rate d m q 1 ∧ μ.real Sᶜ / eta l m < ε
end IV
