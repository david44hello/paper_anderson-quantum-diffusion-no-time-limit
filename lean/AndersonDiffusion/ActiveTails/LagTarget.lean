-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import QuantumEscape.EveryDamping_v001

/-!
# What Section 5 uses of the construction, with the diagonal of the damped resolvent

`Trace.Lagged` is the bound `|g_ii - r_i| ≤ CA η^(0.42 δ)`, which gives the bound for `q_i - p_i` in
Proposition 2.1(1). `LagInputs` collects it with the other facts on the run at the dampings
`η = u / 4^m`. The construction is the one of Yao Xu's library anderson-ac-lean4 (Apache License
2.0), as run in the folder `QuantumEscape`.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
open MeasureTheory Filter AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw)
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace IV
variable {d m : ℕ}

/-- After the last sweep the diagonal of the inverse is close to the frozen damping: `|g_ii - r_i| ≤ CA
η^(0.42 δ)` at every active site of the completed run, outside of the exceptional set. -/
def Trace.Lagged (R : Trace d m) (CA : ℝ) : Prop :=
  ∀ ω : R.Ω, ω ∉ exceptionalSet (d := d) (m := m) R.P.n₀ R.P.u R.E R.M →
    ω ∈ completed R.P R.E R.ρ →
    ∀ i ∈ (R.outcome ω).endpoint.active,
      ‖(R.outcome ω).endpoint.g i i - (R.boundary m ω).r i‖ ≤
        CA * OAI.Anderson.scaleHeight m R.P.u ^ (0.42 * delta)

/-- The facts on the construction at the dampings `u / 4^m`, `m ≥ 4 n₀`, with the bound
`Trace.Lagged` for the diagonal of the damped resolvent. -/
def LagInputs (d : ℕ) (e : ℝ) : Prop :=
  ∃ F : Factors, ∃ CA : ℝ, 0 < CA ∧
  ∃ c ch C : ℝ, 0 < c ∧ 0 < ch ∧ 1 ≤ C ∧ ∃ q : ℝ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ, 0 < l → l < δ →
    ∀ E ∈ window d e, ∀ m : ℕ, 4 * n0 l ≤ m →
    OAI.Anderson.scaleCoupling (n0 l) (u l) = l ∧
    OAI.Anderson.scaleHeight m (u l) = eta l m ∧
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
      (∀ n, ∀ᵐ ω ∂R.μ, R.time n ω ≠ ⊤) ∧ R.Exposure ∧ R.Used ∧ R.PartTwo c ch C ∧ R.Analytic F ∧
      R.Lagged CA ∧
      P.n₀ + 1 ≤ m / 2 ∧ (∀ᵐ ω ∂R.μ, ∀ i, ω ∈ R.began (P.n₀+1) i)

end IV
