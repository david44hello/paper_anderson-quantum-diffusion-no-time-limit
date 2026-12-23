-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H22Target_v001
@[expose] public section
/- Appendix G, H2(2). Adapted from Yao Xu, anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. See reference notices. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw SignIndex querySigns ObeysQueryRules)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace AndersonAC.AgentS78
open AndersonAC.S2 (Query)

/-- Uniform all-stage consequence supplied by Xu's pending history theorem. -/
def Ready22 [AndersonAC.S78.Ratio] (d m n₀ : ℕ) (Ch c : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : PendingHistory d m n₀ Ω), H.C = Ch →
    (∀ j x, MeasurableSet (H.pending j x)) → (∀ a, MeasurableSet (H.birth a)) →
    (∀ S : Finset (BirthLabel (Torus d m)),
      μ (⋂ a ∈ S, H.birth a) ≤ ENNReal.ofReal (witnessWeight c S)) →
    ∀ j x, n₀ ≤ j → clearingScheduled j m →
      μ (H.pending j x) ≤ ENNReal.ofReal (birthBound (historyExponent d c) j)

theorem ready22_large (d : ℕ) (hd : 3 ≤ d) (Ch c : ℝ) (hCh : 1 ≤ Ch) (hc : 0 < c) :
    ∃ N : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ n₀ m, N ≤ n₀ → Ready22 d m n₀ Ch c := by
  obtain ⟨N,hN⟩ := pending_site_bound d hd c Ch hc hCh
  exact ⟨N,fun n₀ m hn Ω _ μ _ H => hN m n₀ Ω μ H hn⟩

/-- Neither the pretrial history nor the two events may be chosen later. -/
def Stats22 [AndersonAC.S78.Ratio] {d m : ℕ} {Rec St : Type} (n₀ : ℕ) (Ch c : ℝ)
    (M : ℕ → ℕ) (blocks : ℕ → Block (Torus d m) Rec St) (x : Rec)
    (scale : ℕ → ℕ) (pending : ℕ → Torus d m → Set (RandomSources (Torus d m) M)) : Prop :=
  let μ := sourcesLaw (Torus d m) M
  let τ := blockStart M blocks x
  let F := fun n => globalFirstFail M blocks x n ∩ {ω | τ n ω ≠ ⊤}
  (∃ hQ : ObeysQueryRules (Torus d m) (runQ M blocks x),
    ∃ ht : ∀ n, IsStoppingTime (retainedFiltration (Torus d m) hQ) (τ n),
    ∀ n, MeasurableSet[(ht (n+1)).measurableSpace] (F n) ∧
      (∀ᵐ ω ∂μ, μ[(F n).indicator (fun _ => (1:ℝ)) | (ht n).measurableSpace] ω ≤
        birthBound c (scale n))) ∧
  (0 < c → Ready22 d m n₀ Ch c → ∀ j, n₀ ≤ j → j ≤ m/2 → ∀ i,
    MeasurableSet (pending j i) ∧ μ (pending j i) ≤ ENNReal.ofReal (birthBound (historyExponent d c) j))

theorem stats_of_block [AndersonAC.S78.Ratio] {d m n₀ : ℕ} {u E Cr cp cg Ch c Clate : ℝ}
    (R : BlockRun d m n₀ u E Cr cp cg Ch c Clate) :
    Stats22 n₀ Ch c R.M R.blocks R.rec₀ R.slotScale R.pending := by
  have hmach := machineRun_proof
  have hcomp := blockComposition_proof hmach
  obtain ⟨hQ, hstart, hmono, hprest, hlocal, hbirth⟩ := hcomp (Torus d m) R.M R.Rec R.St
    R.blocks R.rec₀ R.blocks_measurable R.orderSet R.orderSet_disjoint R.auxSet
    R.auxSet_disjoint R.orders R.aux
  have heq (n : ℕ) : {ω | blockStart R.M R.blocks R.rec₀ n ω ≠ ⊤ ∧
      ω ∈ localFirstFail R.M (R.blocks n) (blockPrestate R.M R.blocks R.rec₀ n ω)} =
      globalFirstFail R.M R.blocks R.rec₀ n ∩ {ω | blockStart R.M R.blocks R.rec₀ n ω ≠ ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hlocal n ω h1).mpr h2, h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨h1, (hlocal n ω h1).mp h2⟩
  let Q : QueryRun d m n₀ u E Cr cp cg Ch c Clate := {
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
    birth_adapted := fun n => by rw [heq n]; exact hbirth n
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
    certificate := R.certificate }
  constructor
  · refine ⟨hQ,hstart,fun n => ?_⟩
    have hsame : Q.process.event n = globalFirstFail R.M R.blocks R.rec₀ n ∩
        {ω | blockStart R.M R.blocks R.rec₀ n ω ≠ ⊤} := heq n
    exact ⟨hbirth n,by have t := Q.conditional n; rw [hsame] at t; exact t⟩
  · intro hc hlarge j hj hs i
    let A := runLaw_of_slotRun hc.le (slotRun_of_queryRun Q)
    have := A.prob
    exact ⟨R.pending_measurable j i,
      hlarge _ A.μ A.history A.history_C A.pending_measurable A.birth_measurable
        A.birth_joint j i hj hs⟩

/-- The actual next-stage prestate, including the finite entrance guard. -/
def StatsOn22 [AndersonAC.S78.Ratio] {d m : ℕ} {Sc : Type} (n₀ : ℕ) (Ch c : ℝ)
    (M : ℕ → ℕ) (blocks : ℕ → Block (Torus d m) (RunRecord d m) (RunRecord d m × Sc))
    (x : RunRecord d m) : Prop :=
  Stats22 n₀ Ch c M blocks x (slotScaleOf d m)
    (fun j i => {ω | blockStart M blocks x (stageStartIdx d m (j+1)) ω ≠ ⊤ ∧
      i ∈ (blockPrestate M blocks x (stageStartIdx d m (j+1)) ω).pending})
end AndersonAC.AgentS78
