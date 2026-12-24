-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H2Exact_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
/- H2(1). Specification of the exposure event in Appendix G.
   Uses Yao Xu's run. See THIRD_PARTY.md for Apache-2.0 sources and changes. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw SignIndex Query queriedSigns querySigns retained)
open AndersonAC.SolS2 (signFlip)
noncomputable section
namespace IV
structure Trace (d m : ℕ) where
  P : TilePlan d m
  E : ℝ
  ρ : ℂ
namespace Trace
variable {d m : ℕ} (R : Trace d m)

abbrev M := tileOrderSize R.P
abbrev Ω := RandomSources (Torus d m) R.M
abbrev μ : Measure R.Ω := sourcesLaw (Torus d m) R.M
abbrev init := start R.P R.E R.ρ
abbrev ts := initScratch R.init
abbrev cs := clearInitScratch 0 R.P.u (site₀ d m) R.init
abbrev clear := clrOf (d := d) (m := m) R.P.n₀ R.P.u
abbrev ops := scheduleBlocks (runOp R.P R.ts R.cs R.clear)
abbrev Q := runQ R.M R.ops R.init
abbrev time := blockStart R.M R.ops R.init
abbrev pre := blockPrestate R.M R.ops R.init
abbrev first (d m j : ℕ) := stageStartIdx d m j
abbrev snap (d m j : ℕ) := afterSnapshotIdx d m j

def began (j : ℕ) (i : Torus d m) : Set R.Ω :=
  {ω | R.time (first d m j) ω ≠ ⊤ ∧
    let x := R.pre (first d m j) ω
    x.aborted = false ∧ i ∈ x.endpoint.active ∧ i ∉ x.pending}

/-- The exact B of Appendix G. There is no future acceptance, mask or success condition. -/
def nearPending (j : ℕ) (i : Torus d m) : Set R.Ω :=
  {ω | ω ∈ R.began j i ∧ R.time (snap d m j) ω ≠ ⊤ ∧
    ∃ y ∈ (R.pre (snap d m j) ω).pending, physicalDistance d m i y ≤ (4 : ℝ)^(10*j)}

/-- A reached event measurable on each finite slice of a stopped history. -/
def Recorded (n : ℕ) (D : Set R.Ω) : Prop :=
  (∀ ω ∈ D, R.time n ω ≠ ⊤) ∧
  ∀ q : ℕ, MeasurableSet[retained (Torus d m) R.Q q] (D ∩ {ω | R.time n ω = q})

def seen (n : ℕ) (ω : R.Ω) : Set (SignIndex (Torus d m)) :=
  queriedSigns (Torus d m) R.Q ((R.time n ω).untopD 0) ω

/-- The full joint sign law, including countably infinite suffixes. Slice by any
measurable restrictions invariant under changes of the selected coordinates. -/
def ProductOn {κ : Type} (D : Set R.Ω) (e : κ → SignIndex (Torus d m)) : Prop :=
  MeasurableSet D ∧
  (∀ mask ⊆ Set.range e, signFlip (Torus d m) (M := R.M) mask ⁻¹' D = D) ∧
  ∀ A : Set R.Ω, MeasurableSet A →
    (∀ mask ⊆ Set.range e, signFlip (Torus d m) (M := R.M) mask ⁻¹' A = A) →
    (R.μ.restrict (D ∩ A)).map (fun ω k => ω.1 (e k)) =
      R.μ (D ∩ A) • Measure.infinitePi (fun _ : κ => xuUniform Bool)

def tailAt (i : Torus d m) (j : ℕ) (k : ℕ) : SignIndex (Torus d m) :=
  Sum.inl (i, j - R.P.n₀ + k)

def AtSweep (j : ℕ) : Prop :=
  (∀ i ω, ω ∈ R.began j i →
    (R.pre (first d m j) ω).prefixLength i = j - 1 - R.P.n₀ ∧
    ∀ k, j - 1 - R.P.n₀ ≤ k → Sum.inl (i,k) ∉ R.seen (first d m j) ω) ∧
  (∀ ω, R.time (snap d m j) ω ≠ ⊤ → ∀ i k,
    Sum.inl (i,k) ∈ R.seen (snap d m j) ω →
    Sum.inl (i,k) ∉ R.seen (first d m j) ω → k = j - 1 - R.P.n₀) ∧
  (∀ i ω, ω ∈ R.began j i → R.time (snap d m j) ω ≠ ⊤ →
    ∀ k, j - R.P.n₀ ≤ k → Sum.inl (i,k) ∉ R.seen (snap d m j) ω) ∧
  (∀ (κ : Type) (e : κ → SignIndex (Torus d m)), Function.Injective e →
    ∀ D : Set R.Ω, R.Recorded (snap d m j) D →
    (∀ ω ∈ D, ∀ a, e a ∉ R.seen (snap d m j) ω) → R.ProductOn D e) ∧
  (∀ i, R.Recorded (snap d m j) (R.nearPending j i) ∧
    R.ProductOn (R.nearPending j i) (R.tailAt i j))

/-- Local rules for the very blocks used by ops, including failed trials.
Retries have order and administrative queries, but their scalar inputs are auxiliary. -/
def LocalRules : Prop :=
  (∀ j, R.P.n₀ < j → j ≤ m / 2 → ∀ T : Fin (R.P.cover j).cover.count,
    ∀ s : RunRecord d m × TileScratch d m,
    (s.2.attempt = 0 → ∀ i ∈ TS R.P j T, i ∈ s.1.endpoint.active →
      i ∈ (failTrial R.P j T s).1.pending) ∧
    (s.2.attempt ≠ 0 → ∀ i, s.2.site = some i →
      tileQuery R.P j T s = Query.decision ∨
      ∃ a, tileQuery R.P j T s = Query.auxiliary a)) ∧
  (∀ j y x k (ω : R.Ω),
    let B := R.clear j y
    (∀ t < k, B.halted (localState R.M B x t ω) = false) →
    (localState R.M B x k ω).2.failed = true →
    ∀ t < k, ∀ i b, Sum.inl (i,b) ∈ querySigns (Torus d m)
      (B.next (localState R.M B x t ω)) → i ∈ (B.exit (localState R.M B x k ω)).pending)

def Exposure : Prop :=
  AndersonAC.S2.ObeysQueryRules (Torus d m) R.Q ∧
  Monotone (retained (Torus d m) R.Q) ∧ R.LocalRules ∧
  ∀ j, R.P.n₀ < j → j ≤ m/2 → R.AtSweep j

end Trace

/-- One and the same realization as in H2(3), for both laws and all early stages. -/
def WithExposure (d : ℕ) (e : ℝ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧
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
      (∀ n, ∀ᵐ ω ∂R.μ, R.time n ω ≠ ⊤) ∧ R.Exposure
end IV
