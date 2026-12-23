-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1ModeTarget_v001
public import QuantumEscape.H1Physical_v001
@[expose] public section
noncomputable section
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (sourcesLaw)
set_option autoImplicit false
namespace IV
open Compression

/-- The physical Hamiltonian at disorder l. The same null set works simultaneously
for every mask and frequency. No success restriction is needed in this comparison. -/
def Trace.Physical [AndersonAC.S78.Ratio] {d m : ℕ} (R : Trace d m) (l : ℝ) : Prop :=
  ∀ᵐ ω ∂R.μ,
    let S := OAI.Anderson.periodicHamiltonian l (trueConfig ω) - (R.E : ℂ) • 1
    let G := (S - (eta l m * Complex.I) • 1)⁻¹
    IsUnit S ∧ ∀ A : Finset (Torus d m),
      let GP := Compression.F (eta l m) (mask A * S⁻¹ * mask A)
      eta l m * hs (G-GP) ≤ 2 * ∑ i ∈ Aᶜ, (G i i).im ∧
      ∀ k : Torus d m, J (eta l m) (wave k) (G-GP) ≤
        4 * (∑ i ∈ Aᶜ, (G i i).im) / (Fintype.card (Torus d m) : ℝ)

def PhysicalInputs (d : ℕ) (e : ℝ) : Prop :=
  ∃ F : Factors, ∃ c ch C : ℝ, 0 < c ∧ 0 < ch ∧ 1 ≤ C ∧ ∃ q : ℝ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧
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
      (∀ n, ∀ᵐ ω ∂R.μ, R.time n ω ≠ ⊤) ∧ R.Exposure ∧ R.Used ∧ R.PartTwo c ch C ∧ R.Analytic F ∧ R.Modes l F ∧ R.Physical l ∧
      (4 * n0 l ≤ m → P.n₀ + 1 ≤ m / 2) ∧ (∀ᵐ ω ∂R.μ, ∀ i, ω ∈ R.began (P.n₀+1) i)
end IV
