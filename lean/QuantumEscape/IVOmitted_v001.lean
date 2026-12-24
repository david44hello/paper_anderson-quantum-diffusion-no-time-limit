-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVSum_v001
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

def lost (i : Torus d m) := completed R.P R.E R.ρ ∩ {ω | i ∉ (R.outcome ω).endpoint.active}

def perSite (l t : ℝ) (i : Torus d m) :=
  (R.lost i).indicator (fun ω => 1 + R.weight l t i ω)

def omitted (l t : ℝ) (ω : R.Ω) :=
  (∑ i ∈ (R.outcome ω).endpoint.activeᶜ, (1 + R.weight l t i ω)) /
    (Fintype.card (Torus d m) : ℝ)

def total (l t : ℝ) := (completed R.P R.E R.ρ).indicator (R.omitted l t)

theorem total_eq (l t : ℝ) : R.total l t = fun ω =>
    (∑ i, R.perSite l t i ω) / (Fintype.card (Torus d m) : ℝ) := by
  classical
  funext ω
  by_cases hs : ω ∈ completed R.P R.E R.ρ
  · rw [total,Set.indicator_of_mem hs,omitted]
    congr 1
    rw [← Finset.univ_inter (R.outcome ω).endpoint.activeᶜ,← Finset.filter_mem_eq_inter,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    simp [perSite,lost,Set.indicator,hs]
  · simp [total,perSite,lost,Set.indicator,hs]

theorem mlost (hS : MeasurableSet (completed R.P R.E R.ρ)) (i : Torus d m) :
    MeasurableSet (R.lost i) := by
  obtain ⟨_,ht,_,hp⟩ := R.stopped
  exact hS.inter (((ht _).measurableSpace_le _ ((hp (first d m (m+2))) (measurable_active i))).compl)

theorem single_loss (hd : 3 ≤ d) {K c ch : ℝ} (hK : 1 ≤ K) (hu : 1/4 < R.P.u)
    (hf : ∀ j, StageCoverFacts K ((4:ℝ)^6*K) R.P.u R.P.n₀ j (R.P.cover j))
    (ht : R.Trials c) (hp : R.Pending ch) (hS : MeasurableSet (completed R.P R.E R.ρ))
    (hn : R.P.n₀ ≤ m) {l : ℝ} (hw : R.Weighted l)
    (t : ℝ) (ht' : 0 < t) (i : Torus d m) :
    Integrable (R.perSite l t i) R.μ ∧
    (∫ ω, R.perSite l t i ω ∂R.μ) ≤
      ∑ j ∈ Finset.Ioc R.P.n₀ (m/2), cost d K c ch j := by
  classical
  let W := fun ω => 1 + R.weight l t i ω
  let F := fun j => (R.nearPending j i).indicator W
  let J := Finset.Ioc R.P.n₀ (m/2)
  have hi : Integrable W R.μ := (integrable_const _).add (R.weight_int i l t ht')
  have hil := hi.indicator (R.mlost hS i)
  have hm (j : ℕ) := R.recorded_measurable (R.near_recorded j i)
  have hif (j : ℕ) (_ : j ∈ J) : Integrable (F j) R.μ := hi.indicator (hm j)
  refine ⟨hil,?_⟩
  calc
    _ ≤ ∫ ω, ∑ j ∈ J, F j ω ∂R.μ := by
      refine integral_mono hil (integrable_finsetSum J hif) ?_
      intro ω
      have hw0 : 0 ≤ W ω := add_nonneg zero_le_one
        (AndersonAC.SolS9.scalarQ_nonneg _ (periodicHamiltonian_isHermitian_proof d m _ _) _ _ ht' _)
      have hp0 (j : ℕ) (_ : j ∈ J) : 0 ≤ F j ω := by
        unfold F Set.indicator
        split <;> simp [hw0]
      by_cases hs : ω ∈ R.lost i
      · obtain ⟨j,hj',hx⟩ := R.first_loss hd hn ω hs.1.1 i hs.2
        refine le_trans ?_ (Finset.single_le_sum hp0 hj')
        rw [perSite,Set.indicator_of_mem hs,show F j ω = W ω from Set.indicator_of_mem hx W]
      · rw [perSite,Set.indicator_of_notMem hs]
        exact Finset.sum_nonneg hp0
    _ ≤ _ := by
      rw [integral_finsetSum J hif]
      apply Finset.sum_le_sum
      intro j hx
      obtain ⟨h1,h2⟩ := Finset.mem_Ioc.mp hx
      obtain ⟨hint,_,he⟩ := hw j h1 h2 i t ht'
      unfold F W cost
      rw [integral_indicator (hm j),integral_add (integrable_const _) hint.integrableOn,
        setIntegral_const,smul_eq_mul,mul_one]
      refine (add_le_add le_rfl he).trans ?_
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_left (R.near_mass hd hK hu hf ht hp i h1 h2) (by positivity)

end IV.Trace

