-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H21Joint_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
/- Appendix G, H2(2). Adapted from Yao Xu, anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. See reference notices. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw SignIndex querySigns ObeysQueryRules)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IV.Trace
variable {d m : ℕ} (R : Trace d m)

/-- The actual globally latched first-failure flag, even if retries later succeed. -/
def failed (n : ℕ) : Set R.Ω :=
  globalFirstFail R.M R.ops R.init n ∩ {ω | R.time n ω ≠ ⊤}

/-- Stage j has ended at the entrance to j+1, including the cutoff stage. -/
def pendingEnd (j : ℕ) (i : Torus d m) : Set R.Ω :=
  {ω | R.time (first d m (j+1)) ω ≠ ⊤ ∧
    i ∈ (R.pre (first d m (j+1)) ω).pending}

/-- Equation (155) on the full stopped retained sigma-field, at all possible labels.
The trial estimate concerns the event of failure at the slot, counting skipped slots as zero. -/
def Trials (c : ℝ) : Prop :=
  ∃ hQ : ObeysQueryRules (Torus d m) R.Q,
  ∃ hτ : ∀ n, IsStoppingTime (retainedFiltration (Torus d m) hQ) (R.time n),
  ∀ a : BirthLabel (Torus d m),
    let n := slotIndex a
    MeasurableSet[(hτ (n+1)).measurableSpace] (R.failed n) ∧
    (∀ᵐ ω ∂R.μ, R.μ[(R.failed n).indicator (fun _ => (1:ℝ)) |
      (hτ n).measurableSpace] ω ≤ Real.exp (-(4:ℝ) ^ (c * (a.scale : ℝ))))

def Pending (ch : ℝ) : Prop :=
  ∀ j, R.P.n₀ < j → j ≤ m/2 → ∀ i,
    MeasurableSet (R.pendingEnd j i) ∧ R.μ.real (R.pendingEnd j i) ≤
      Real.exp (-(4:ℝ) ^ (ch * (j : ℝ)))

/-- Broad set of touched sites: includes provisional removals, changed labels on
already pending sites, the whole core, recorded inspections and committed effects. -/
def touched (j : ℕ) (y : Torus d m) (x : RunRecord d m)
    (s : RunRecord d m × ClearScratch d m) (i : Torus d m) : Prop :=
  let z := (R.clear j y).exit s
  i ∈ s.2.core ∨ i ∈ s.2.inspected ∨
  (i ∈ x.endpoint.active ∧ i ∉ s.2.active) ∨
  (i ∈ z.pending ∧ i ∉ x.pending) ∨ z.latest i ≠ x.latest i ∨
  (i ∈ z.terminal ∧ i ∉ x.terminal) ∨
  (i ∈ x.endpoint.active ∧ i ∉ z.endpoint.active) ∨
  ((R.clear j y).halted s = false ∧ ∃ k, Sum.inl (i,k) ∈
    querySigns (Torus d m) ((R.clear j y).next s))

def nearby (j : ℕ) (ω : R.Ω) (i : Torus d m) (C : ℝ) : Prop :=
  ∃ p ∈ (R.pre (snap d m j) ω).pending,
    physicalDistance d m i p ≤ C * (4:ℝ)^((8 + nu d) * (j:ℝ))

/-- The schedule identifies each clearing block, with the snapshot strictly earlier.
The universal reach clause includes intermediate states and failed tentative trials. -/
def Clearing (C : ℝ) : Prop :=
  ∀ j, R.P.n₀ < j → j ≤ m/2 → ∀ y : Torus d m,
    let n := opIndex d m j 2 y
    snap d m j ≤ n ∧ n < first d m (j+1) ∧
    R.ops n = (R.clear j y).embed (clearEmbed R.ts) clearProj ∧
    ∀ ω, R.time n ω ≠ ⊤ →
      let x := R.pre n ω
      x.components = snapshotComponents (R.pre (snap d m j) ω).pending (separationRadius j) ∧
      (∀ s, BlockReach (R.clear j y) x s → ∀ i, R.touched j y x s i → R.nearby j ω i C) ∧
      (R.time (n+1) ω ≠ ⊤ → ∃ s, BlockReach (R.clear j y) x s ∧
        (R.clear j y).halted s = true ∧ R.pre (n+1) ω = (R.clear j y).exit s)

/-- Terminals in the manuscript are the complement of the physical active set.
The field RunRecord.terminal also records active sites completed at the last sweep. -/
def Cutoff : Prop :=
  ∀ n, first d m (m/2+1) ≤ n → ∀ ω, R.time n ω ≠ ⊤ →
    (R.pre n ω).endpoint.active = (R.pre (first d m (m/2+1)) ω).endpoint.active

def PartTwo (c ch C : ℝ) : Prop := R.Trials c ∧ R.Pending ch ∧ R.Clearing C ∧ R.Cutoff
end IV.Trace
namespace IV
/-- All three parts on one construction, with uniform positive constants. -/
def FullH2 (d : ℕ) (e : ℝ) : Prop :=
  ∃ c ch C : ℝ, 0 < c ∧ 0 < ch ∧ 1 ≤ C ∧ ∃ q : ℝ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ [AndersonAC.S78.Ratio], ∀ l : ℝ, 0 < l → l < δ →
    ∀ E ∈ window d e, ∀ m : ℕ, n0 l + 1 ≤ m →
    OAI.Anderson.scaleCoupling (n0 l) (u l) = l ∧
    AndersonAC.S78.dampHeight m (u l) = eta l m ∧
    0 < eta l m ∧ u l ∈ Set.Ioc (1/4 : ℝ) 1 ∧ 1 ≤ n0 l ∧
    (∃ P : TilePlan d m, P.n₀ = n0 l ∧ P.u = u l ∧
      ∀ j, StageCoverFacts K ((4 : ℝ)^6 * K) P.u P.n₀ j (P.cover j)) ∧
    ∀ P : TilePlan d m, P.n₀ = n0 l → P.u = u l →
    (∀ j, StageCoverFacts K ((4 : ℝ)^6 * K) P.u P.n₀ j (P.cover j)) →
    (sourcesLaw (Torus d m) (tileOrderSize P)).map trueConfig = OAI.Anderson.torusLaw d m ∧
    ∃ ρ : ℂ, damping P E ρ ∧
      let R : Trace d m := ⟨P,E,ρ⟩
      let S := completed P E ρ
      MeasurableSet S ∧ R.μ.real Sᶜ ≤ rate d m q 1 ∧ R.μ.real Sᶜ / eta l m < ε ∧
      (∀ n, ∀ᵐ ω ∂R.μ, R.time n ω ≠ ⊤) ∧ R.Exposure ∧ R.Used ∧ R.PartTwo c ch C ∧
      (4 * n0 l ≤ m → P.n₀ + 1 ≤ m / 2) ∧ (∀ᵐ ω ∂R.μ, ∀ i, ω ∈ R.began (P.n₀+1) i)
end IV
