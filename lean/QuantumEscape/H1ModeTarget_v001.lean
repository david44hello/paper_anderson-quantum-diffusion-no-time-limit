-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Joint_v001
@[expose] public section
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (sourcesLaw)
noncomputable section
set_option autoImplicit false
namespace IV
variable {d m : ℕ}

/-- The actual reciprocal character and its symbol, including k = 0. -/
def wave (k x : Torus d m) : ℂ :=
  AndersonAC.S3.character (L := OAI.Anderson.sideLength m) k x
def ell (k : Torus d m) : ℝ :=
  AndersonAC.S3.laplacianSymbol (AndersonAC.S3.gridAngle (L := OAI.Anderson.sideLength m) k)
def complexify {ι : Type} (D : (ι → ℝ) → ℝ) (f : ι → ℂ) : ℝ :=
  D (fun x => (f x).re) + D (fun x => (f x).im)
def response [AndersonAC.S78.Ratio] (l : ℝ) (k : Torus d m) : ℝ :=
  ell k / (ell k + l ^ 2 * eta l m)

def MaskBound : Prop :=
  ∀ d m : ℕ, 0 < m → ∀ b : ℝ, 0 < b → ∀ A : Finset (Torus d m), ∀ k : Torus d m,
    let N := (Fintype.card (Torus d m) : ℝ)
    let W := complexify (spatialEnergy (nnGraph d m) A b) (wave k)
    N * (ell k / (ell k + b)) - 4 * (Aᶜ.card : ℝ) ≤ W ∧ W ≤ N * (ell k / (ell k + b))

def Trace.Modes [AndersonAC.S78.Ratio] (R : Trace d m) (l : ℝ) (F : Factors) : Prop :=
  stageScale R.P.u R.P.n₀ m = l^2/3 + eta l m ∧
  0 < eta l m ∧ eta l m ≤ l^2/3 ∧
  ∀ᵐ ω ∂R.μ, ω ∈ completed R.P R.E R.ρ →
    let z := R.outcome ω
    let N := (Fintype.card (Torus d m) : ℝ)
    ∀ k : Torus d m,
      let D := complexify (endpointEnergy z.endpoint z.r (eta l m)) (wave k)
      F.hi⁻¹ * (N * response l k - 4 * (z.endpoint.activeᶜ.card : ℝ)) ≤ D ∧
      D ≤ F.lo⁻¹ * (3 * N * response l k)

def ModeInputs (d : ℕ) (e : ℝ) : Prop :=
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
      (∀ n, ∀ᵐ ω ∂R.μ, R.time n ω ≠ ⊤) ∧ R.Exposure ∧ R.Used ∧ R.PartTwo c ch C ∧ R.Analytic F ∧ R.Modes l F ∧
      (4 * n0 l ≤ m → P.n₀ + 1 ≤ m / 2) ∧ (∀ᵐ ω ∂R.μ, ∀ i, ω ∈ R.began (P.n₀+1) i)
end IV
