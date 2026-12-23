-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H2Run_v001
public import AndersonAC.AgentS78.Construction.BlockRun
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
theorem iv_query [AndersonAC.S78.Ratio] (hmach : MachineRunStatement) (hcomp : BlockCompositionStatement)
    {d m n₀ : ℕ} {u E Cr cp cg Ch c Clate : ℝ} (R : BlockRun d m n₀ u E Cr cp cg Ch c Clate) :
    ∃ Q : QueryRun d m n₀ u E Cr cp cg Ch c Clate,
      sourcesLaw (Torus d m) R.M R.successᶜ = sourcesLaw (Torus d m) Q.M Q.successᶜ := by
  obtain ⟨hQ, hstart, hmono, hprest, hlocal, hbirth⟩ := hcomp (Torus d m) R.M R.Rec R.St
    R.blocks R.rec₀ R.blocks_measurable R.orderSet R.orderSet_disjoint R.auxSet
    R.auxSet_disjoint R.orders R.aux
  refine ⟨{
    M := R.M
    Q := runQ R.M R.blocks R.rec₀
    rules := hQ
    start := blockStart R.M R.blocks R.rec₀
    start_stopping := hstart
    start_mono := hmono
    start_finite := R.start_finite
    slotScale := R.slotScale
    slot := R.slot
    slot_injective := R.slot_injective
    slot_scale := R.slot_scale
    S := R.Rec
    prestate := blockPrestate R.M R.blocks R.rec₀
    prestate_measurable := hprest
    pattern := R.pattern
    pattern_measurable := R.pattern_measurable
    fail := fun n => localFirstFail R.M (R.blocks n)
    fail_measurable := fun n => localFirstFail_measurable hmach R.M (R.blocks n)
      (R.blocks_measurable n)
    fail_local := R.fail_local
    fresh := R.fresh
    good := R.good
    prestate_good := R.prestate_good
    product_bound := R.product_bound
    birth_adapted := ?_
    pending := R.pending
    latest := R.latest
    pending_measurable := R.pending_measurable
    before := R.before
    step := R.step
    dichotomy := R.dichotomy
    late := R.late
    late_card := R.late_card
    late_scale := R.late_scale
    exceptional := R.exceptional
    exceptional_null := R.exceptional_null
    success := R.success
    failure_cover := R.failure_cover
    certificate := R.certificate }, rfl⟩
  intro n
  have hset : {ω | blockStart R.M R.blocks R.rec₀ n ω ≠ ⊤ ∧
      ω ∈ localFirstFail R.M (R.blocks n) (blockPrestate R.M R.blocks R.rec₀ n ω)} =
      globalFirstFail R.M R.blocks R.rec₀ n ∩ {ω | blockStart R.M R.blocks R.rec₀ n ω ≠ ⊤} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hlocal n ω h1).mpr h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨h1, (hlocal n ω h1).mp h2⟩
  rw [hset]
  exact hbirth n

/-- No probability assumption about the chosen block run. -/
theorem iv_block_bound (d : ℕ) (hd : 3 ≤ d) (Ch c : ℝ)
    (hCh : 1 ≤ Ch) (hc : 0 < c) :
    ∃ q : ℝ, 0 < q ∧ ∃ N : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ (n₀ m : ℕ), N ≤ n₀ → n₀ + 1 ≤ m →
    ∀ (u E Cr cp cg : ℝ) (R : BlockRun d m n₀ u E Cr cp cg Ch c 1),
      sourcesLaw (Torus d m) R.M R.successᶜ ≤ ENNReal.ofReal (abortBound d m q 1) := by
  obtain ⟨q,hq,N,hN⟩ := iv_run_bound d hd Ch c 1 hCh hc zero_le_one
  refine ⟨q,hq,N,?_⟩
  intro _ n₀ m hn hm u E Cr cp cg R
  obtain ⟨Q,hQ⟩ := iv_query machineRun_proof (blockComposition_proof machineRun_proof) R
  rw [hQ]
  exact hN n₀ m hn hm u E Cr cp cg _ (runLaw_of_slotRun hc.le (slotRun_of_queryRun Q))

end AndersonAC.AgentS78
