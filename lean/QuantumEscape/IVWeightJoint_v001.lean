-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVOmitted_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
/- Adapted from Yao Xu's AndersonAC.AgentS78.Construction at 27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace IV.Trace
variable {d m : ℕ} (R : Trace d m)

def Removed (l : ℝ) (r : ℕ) (ε : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Integrable (R.total l t) R.μ ∧
    (∫ ω, R.total l t ω ∂R.μ) ≤ ε * l^r

theorem removed (hd : 3 ≤ d) {K c ch : ℝ} (hK : 1 ≤ K) (hu : 1/4 < R.P.u)
    (hf : ∀ j, StageCoverFacts K ((4:ℝ)^6*K) R.P.u R.P.n₀ j (R.P.cover j))
    (ht : R.Trials c) (hp : R.Pending ch) (hS : MeasurableSet (completed R.P R.E R.ρ))
    (hn : R.P.n₀ ≤ m) {l : ℝ} (hw : R.Weighted l)
    {ε : ℝ} {r : ℕ} (hs : ∑ j ∈ Finset.Ioc R.P.n₀ (m/2), cost d K c ch j ≤ ε*l^r) :
    R.Removed l r ε := by
  intro t htt
  have h := R.single_loss hd hK hu hf ht hp hS hn hw t htt
  have hi (i : Torus d m) (_ : i ∈ Finset.univ) := (h i).1
  rw [R.total_eq]
  refine ⟨(integrable_finsetSum _ hi).div_const _,?_⟩
  rw [integral_div,integral_finsetSum Finset.univ hi]
  have hN : 0 < (Fintype.card (Torus d m) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hN).mpr
  refine (Finset.sum_le_sum (fun i _ => (h i).2.trans hs)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_comm]

end IV.Trace
namespace IV
open AndersonAC.S2 (sourcesLaw)
def SpectralInputs (d : ℕ) (e : ℝ) : Prop :=
  ∃ F : Factors, ∃ c ch C : ℝ, 0 < c ∧ 0 < ch ∧ 1 ≤ C ∧ ∃ q : ℝ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ [AndersonAC.S78.Ratio], ∀ l : ℝ, 0 < l → l < δ →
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
      (∀ n, ∀ᵐ ω ∂R.μ, R.time n ω ≠ ⊤) ∧ R.Exposure ∧ R.Used ∧ R.PartTwo c ch C ∧ R.Analytic F ∧ R.Modes l F ∧ R.Physical l ∧ R.Weighted l ∧ R.Removed l r ε ∧
      (4 * n0 l ≤ m → P.n₀ + 1 ≤ m / 2) ∧ (∀ᵐ ω ∂R.μ, ∀ i, ω ∈ R.began (P.n₀+1) i)
end IV

