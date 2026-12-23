-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H22Joint_v001
public import QuantumEscape.H1Reference_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
/- Appendix G. Adapted from Yao Xu, cadamcat/anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. See source notices. -/
open MeasureTheory Filter AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw)
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace IV

/-- Constants are fixed before disorder, volume, cover, energy and history. -/
structure Factors where
  p : ℝ
  P : ℝ
  l : ℝ
  L : ℝ
  U : ℝ
  A : ℝ
  /-- for the lag, the sum of the resets and the reference form -/
  B : ℝ
  hp : 0 < p
  hP : p ≤ P
  hl : 0 < l
  hL : 0 < L
  hU : 0 < U
  hA : 0 < A
  hB : 0 < B

variable {d m : ℕ}
def Factors.low (F : Factors) := min F.l (1/(2*(F.P*F.P))) / 2
def Factors.high (F : Factors) := max F.U F.L
def Factors.lo (F : Factors) := min F.l (3/(8*F.P^2)) / 2
def Factors.hi (F : Factors) := 3/2 * max (F.U + 1/F.p^2) F.L

/-- Neutral charges are zero outside the mask, as in S78.neutral. -/
def dualModel (s : Endpoint (Torus d m)) (b : ℝ) (y : Torus d m → ℝ) :=
  (∑ i ∈ s.active, y i ^ 2) + b * inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y

def stageModel (F : Factors) (P : TilePlan d m) (k : ℕ) (x : RunRecord d m) : Prop :=
  let t := stageScale P.u k m
  let b := stageScale P.u P.n₀ m * t
  let s := x.endpoint
  StageBounds d m P.n₀ k P.u F.p F.P F.l F.L F.U s x.r ∧
  IsDampedEndpoint s x.r t ∧
  ∀ y, neutral s.active y →
    F.low * dualModel s b y ≤ Xof s x.r t y ∧ Xof s x.r t y ≤ F.high * dualModel s b y

/-- The reserve formula of the last sweep with its ratio `h/t`, constant kernel and the spatial
comparison. At `kappa = 1` the ratio is one half. -/
def lastForm (F : Factors) (P : TilePlan d m) (x z : RunRecord d m) : Prop :=
  let t := stageScale P.u m m
  let h := AndersonAC.S78.dampHeight m P.u
  let b := stageScale P.u P.n₀ m * h
  let D := endpointEnergy z.endpoint x.r h
  let err := F.A * t ^ (0.10 * delta)
  (0 < h ∧ 1/4 ≤ h/t ∧ h/t ≤ 4/7) ∧ err ≤ 1/2 ∧
  z.endpoint.active = x.endpoint.active ∧ z.r = x.r ∧
  IsDampedEndpoint z.endpoint x.r h ∧
  constantKernel z.endpoint.active D ∧
  (∀ y, neutral x.endpoint.active y →
    let target := h/t * Xof x.endpoint x.r t y +
      (1 - h/t) * ∑ i ∈ x.endpoint.active, y i ^ 2 / (x.r i).im ^ 2
    (1 - err) * target ≤ Xof z.endpoint x.r h y ∧
      Xof z.endpoint x.r h y ≤ (1 + err) * target) ∧
  (∀ y, neutral z.endpoint.active y →
    F.lo * dualModel z.endpoint b y ≤ Xof z.endpoint x.r h y ∧
    Xof z.endpoint x.r h y ≤ F.hi * dualModel z.endpoint b y) ∧
  ∀ f, F.hi⁻¹ * spatialEnergy (nnGraph d m) z.endpoint.active b f ≤ D f ∧
    D f ≤ F.lo⁻¹ * spatialEnergy (nnGraph d m) z.endpoint.active b f

/-- The facts of the paper about the last matrix that the random walk needs: the lag of the last
sweep, the sum of all resets, and the comparison with the reference form
`tau X_init + (1 - tau) p_init^{-2}`, `tau = eta / t_{n0}` (Lemma 3.2(1)). -/
def reference (F : Factors) (P : TilePlan d m) (E : ℝ) (ρ : ℂ) (x z : RunRecord d m) : Prop :=
  let t₀ := stageScale P.u P.n₀ m
  let h := AndersonAC.S78.dampHeight m P.u
  let err := F.B * t₀ ^ (0.10 * delta)
  (F.p ≤ ρ.im ∧ ρ.im ≤ F.P) ∧ err ≤ 1/2 ∧
  (∀ i ∈ z.endpoint.active, ‖z.endpoint.g i i - x.r i‖ ≤ F.B * h ^ (0.42 * delta)) ∧
  (∀ i, ‖x.r i - ρ‖ ≤ F.B * t₀ ^ (0.35 * delta)) ∧
  ∀ y, neutral z.endpoint.active y →
    (1 - err) * refForm d m E t₀ ρ (h/t₀) y ≤ Xof z.endpoint x.r h y ∧
    Xof z.endpoint x.r h y ≤ (1 + err) * refForm d m E t₀ ρ (h/t₀) y

namespace Trace
variable (R : Trace d m)
def boundary (k : ℕ) (ω : R.Ω) := R.pre (first d m (k+1)) ω
def outcome (ω : R.Ω) := R.pre (first d m (m+2)) ω

/-- Every live boundary, and the true Schur and inverse identities on completion.
The exceptional set is fixed by singular principal submatrices alone. -/
def Analytic (F : Factors) : Prop :=
  (∀ᵐ ω ∂R.μ, ω ∉ exceptionalSet (d := d) (m := m) R.P.n₀ R.P.u R.E R.M) ∧
  ∀ ω : R.Ω, ω ∉ exceptionalSet (d := d) (m := m) R.P.n₀ R.P.u R.E R.M →
    (∀ k, R.P.n₀ ≤ k → k ≤ m → R.time (first d m (k+1)) ω ≠ ⊤ →
      (R.boundary k ω).aborted = false → stageModel F R.P k (R.boundary k ω)) ∧
    (ω ∈ completed R.P R.E R.ρ →
      let x := R.boundary m ω
      let z := R.outcome ω
      stageModel F R.P m x ∧ lastForm F R.P x z ∧
      (∀ i, z.installed i = OAI.Anderson.scaleCoupling R.P.n₀ R.P.u * (trueConfig ω i : ℝ)) ∧
      TrueSchurIdentity R.P.n₀ R.P.u R.E (trueConfig ω) z.endpoint)

/-- The reference comparison on every completed run, with the initial fixed point `ρ`. -/
def Reference (F : Factors) : Prop :=
  ∀ ω : R.Ω, ω ∉ exceptionalSet (d := d) (m := m) R.P.n₀ R.P.u R.E R.M →
    ω ∈ completed R.P R.E R.ρ → reference F R.P R.E R.ρ (R.boundary m ω) (R.outcome ω)

end Trace
def FiniteInputs (d : ℕ) (e : ℝ) : Prop :=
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
      (∀ n, ∀ᵐ ω ∂R.μ, R.time n ω ≠ ⊤) ∧ R.Exposure ∧ R.Used ∧ R.PartTwo c ch C ∧ R.Analytic F ∧
      (4 * n0 l ≤ m → P.n₀ + 1 ≤ m / 2) ∧ (∀ᵐ ω ∂R.μ, ∀ i, ω ∈ R.began (P.n₀+1) i)
/-- `FiniteInputs` with the comparison to the reference form. All constants come before the ratio. -/
def EveryInputs (d : ℕ) (e : ℝ) : Prop :=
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
      (∀ n, ∀ᵐ ω ∂R.μ, R.time n ω ≠ ⊤) ∧ R.Exposure ∧ R.Used ∧ R.PartTwo c ch C ∧ R.Analytic F ∧ R.Reference F ∧
      (4 * n0 l ≤ m → P.n₀ + 1 ≤ m / 2) ∧ (∀ᵐ ω ∂R.μ, ∀ i, ω ∈ R.began (P.n₀+1) i)
end IV
