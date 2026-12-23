-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Schedule_v001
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
namespace IV.Trace
variable {d m : ℕ} (R : Trace d m)

/-- At completion, identify the record at the actual end of the last tile list.
The intervening dummy blocks contribute no changes. -/
theorem complete_last (hn : R.P.n₀ ≤ m) (ω : R.Ω) (hs : ω ∈ completed R.P R.E R.ρ) :
    let j := lastSlot d m
    let x := R.boundary m ω
    let y := R.pre j ω
    R.time j ω ≠ ⊤ ∧ x.aborted = false ∧ y.aborted = false ∧
    y.endpoint = x.endpoint ∧ y.r = x.r ∧
    R.outcome ω = sweepEndMapTheta (sweepTheta R.P.u m (m+1)) y := by
  let j := lastSlot d m
  have hl : first d m (m+1) ≤ j := (last_bounds d m).1
  have hu : j < first d m (m+2) := (last_bounds d m).2
  have hrf : R.time (first d m (m+2)) ω ≠ ⊤ := hs.1
  have hf : (R.outcome ω).aborted = false := hs.2
  have ht (n : ℕ) (ha : j+1 ≤ n) (hb : n ≤ first d m (m+2)) :
      R.pre n ω = R.pre (j+1) ω := by
    induction n, ha using Nat.le_induction with
    | base => rfl
    | succ n ha ih =>
      obtain ⟨s,h,_,hx⟩ := run_chain R.M R.ops R.init R.ord R.aux R.disj R.orders R.auxes
        ω _ (R.prior hb hrf) n (Nat.lt_succ_self _)
      change R.pre (n+1) ω = (R.ops n).exit s at hx
      rw [R.tail_id n ha hb] at h hx
      rw [simpleBlock_reach (R.ts,R.cs) id _ s h] at hx
      exact hx.trans (ih (by omega))
  obtain ⟨s,h,_,hx⟩ := run_chain R.M R.ops R.init R.ord R.aux R.disj R.orders R.auxes
    ω _ (R.prior hu hrf) j (Nat.lt_succ_self _)
  have hB : R.ops j = simpleBlock (R.ts,R.cs) (guardMap (endMap R.P (m+1))) := by
    unfold ops j lastSlot
    rw [scheduleBlocks_opIndex _ (m+1) 1 _ (by norm_num)]
    unfold runOp
    rw [ite_eq_left ⟨by omega,le_rfl⟩,ite_eq_right (by norm_num),ite_eq_left rfl,ite_eq_left rfl]
  rw [hB] at h hx
  rw [simpleBlock_reach (R.ts,R.cs) _ _ s h] at hx
  have he : R.outcome ω = guardMap (endMap R.P (m+1)) (R.pre j ω) :=
    (ht _ hu le_rfl).trans hx
  have hay : (R.pre j ω).aborted = false := by
    cases hab : (R.pre j ω).aborted with
    | false => rfl
    | true =>
      rw [he,guardMap_aborted _ _ hab,hab] at hf
      contradiction
  rw [guardMap_live _ _ hay] at he
  unfold endMap at he
  rw [ite_eq_right (by omega : ¬ m+1 ≤ m/2)] at he
  have hp := R.prior hu.le hrf
  obtain ⟨hep,hr,ha⟩ := R.last_tiles hn ω hl le_rfl hp
  exact ⟨hp,by cases hab : (R.boundary m ω).aborted with
               | false => rfl
               | true => exact absurd (ha hab) (by simp [hay]),hay,hep,hr,he⟩

theorem analytic_of_box {Cg Cb Cr cp cg c : ℝ}
    (F : Factors) (hm : R.P.n₀ < m) (hu : R.P.u ∈ Set.Ioc (1/4:ℝ) 1)
    (B : BoxInvariantK d m R.P.n₀ R.P.u R.E Cr cp cg c Cg R.P)
    (hrec : B.rec₀ = R.init) (hts : B.ts₀ = R.ts) (hcs : B.cl₀ = R.cs)
    (RB : ℕ → Set (RunRecord d m)) (CL : ℕ → ℕ → Set (RunRecord d m))
    (hInv : B.Inv = boxInv R.P RB (boxTS Cg R.P R.P.n₀ R.P.u R.E R.ρ Cb F.p F.P) CL
       (boxFG R.P.u R.E Cr cp cg))
    (hist : ∀ k s r, R.P.n₀ ≤ k → k ≤ m → BoundaryHist R.P.n₀ R.P.u R.E R.ρ Cb k s r →
       StageBounds d m R.P.n₀ k R.P.u F.p F.P F.l F.L F.U s r)
    (ht : F.A * stageScale R.P.u m m ^ (0.10 * delta) ≤ 1/2)
    (hend : ∀ y : RunRecord d m,
       StageBounds d m R.P.n₀ m R.P.u F.p F.P F.l F.L F.U y.endpoint y.r →
       TileSweepCore Cg R.P (m+1) R.P.n₀ R.P.u R.E R.ρ Cb Finset.univ y →
       Reserve F R.P y (sweepEndMapTheta (sweepTheta R.P.u m (m+1)) y))
    {B₀ : ℝ} (hB₀ : 1 ≤ B₀) (hFB : 2 * (B₀ + F.A) + 4 * F.A ≤ F.B)
    (hsB : F.B * stageScale R.P.u R.P.n₀ m ^ (0.10 * delta) ≤ 1/2)
    (href : ∀ s rk, BoundaryHist R.P.n₀ R.P.u R.E R.ρ Cb m s rk →
       HistRef B₀ F.p F.P R.P R.E R.ρ s rk) :
    R.Analytic F ∧ R.Reference F := by
  have hp : 0 < R.P.u := by linarith [hu.1]
  suffices main : ∀ ω : R.Ω, ω ∉ exceptionalSet (d := d) (m := m) R.P.n₀ R.P.u R.E R.M →
      (∀ k, R.P.n₀ ≤ k → k ≤ m → R.time (first d m (k+1)) ω ≠ ⊤ →
        (R.boundary k ω).aborted = false → stageModel F R.P k (R.boundary k ω)) ∧
      (ω ∈ completed R.P R.E R.ρ →
        (stageModel F R.P m (R.boundary m ω) ∧ lastForm F R.P (R.boundary m ω) (R.outcome ω) ∧
          (∀ i, (R.outcome ω).installed i =
            OAI.Anderson.scaleCoupling R.P.n₀ R.P.u * (trueConfig ω i : ℝ)) ∧
          TrueSchurIdentity R.P.n₀ R.P.u R.E (trueConfig ω) (R.outcome ω).endpoint) ∧
        reference F R.P R.E R.ρ (R.boundary m ω) (R.outcome ω)) from
    ⟨⟨ae_notMem_exceptionalSet R.P.n₀ hp R.E R.M, fun ω hexc =>
      ⟨(main ω hexc).1, fun hs => ((main ω hexc).2 hs).1⟩⟩, fun ω hexc hs => ((main ω hexc).2 hs).2⟩
  intro ω hexc
  have joint (n : ℕ) (hn : R.time n ω ≠ ⊤) :
      R.pre n ω ∈ boxInv R.P RB (boxTS Cg R.P R.P.n₀ R.P.u R.E R.ρ Cb F.p F.P) CL
        (boxFG R.P.u R.E Cr cp cg) n ∧ R.pre n ω ∈ TrueValues R.P.n₀ R.P.u ω := by
    rw [← hInv]
    simp only [pre, time, ops] at hn ⊢
    rw [← hrec,← hts,← hcs] at hn ⊢
    exact blockPrestate_mem_joint R.M _ B.rec₀ R.ord R.aux R.disj
      (runOps_orders R.P B.ts₀ B.cl₀ R.clear
        (fun j y M S => clearingBlock_orders R.P.n₀ j R.P.u y M S))
      (runOps_aux R.P B.ts₀ B.cl₀ R.clear R.M
        (fun j y S => clearingBlock_aux R.P.n₀ j R.P.u y R.M S))
      ω B.Inv (TrueValues R.P.n₀ R.P.u ω)
      (fun n x k hx hi hk hh => B.hInv n x k ω hexc hx hi hk hh)
      (fun n x k hx hi hk hh => B.hTV n x k ω hexc hx hi hk hh)
      B.hInv0 (B.hTV0 ω) n hn
  have stage (k : ℕ) (hl : R.P.n₀ ≤ k) (hk : k ≤ m) (hr : R.time (first d m (k+1)) ω ≠ ⊤)
      (ha : (R.boundary k ω).aborted = false) : stageModel F R.P k (R.boundary k ω) := by
    have h := (joint _ hr).1.2
    rw [first_phase R.P k hl hk] at h
    have hi := (h.1 ha).hist
    rw [Nat.add_sub_cancel] at hi
    exact stage_of_bounds hu k _ (hist k _ _ hl hk hi) (hi.damped hl)
  refine ⟨stage,?_⟩
  intro hs
  obtain ⟨hr,hax,hay,hep,her,hz⟩ := R.complete_last hm.le ω hs
  have ho := stage m hm.le le_rfl (R.prior (last_bounds d m).1 hr) hax
  have hc := (joint _ hr).1.2
  rw [last_phase R.P hm.le] at hc
  have hc' : R.pre (lastSlot d m) ω ∈ TileSweepInv Cg R.P (m+1) R.P.n₀ R.P.u R.E R.ρ Cb
      Finset.univ := by
    have h := hc.1
    rwa [doneUpTo_all] at h
  have hb := hend _ (by rw [hep,her];exact ho.1) (hc' hay)
  have hlastHist := (hc' hay).hist
  rw [Nat.add_sub_cancel,hep,her] at hlastHist
  rw [← hz] at hb
  unfold Reserve at hb
  dsimp only at hb
  rw [hep,her] at hb
  have hzr : (R.outcome ω).r = (R.boundary m ω).r := by rw [hz];exact her
  have hf : R.time (first d m (m+2)) ω ≠ ⊤ := hs.1
  have hfa : (R.outcome ω).aborted = false := hs.2
  have hj := joint _ hf
  have hf' := hj.1.2
  unfold first at hf'
  rw [boxPhase_final R.P hm.le] at hf'
  have hf'' : R.outcome ω ∈ FinalGood R.P.u R.E Cr cp cg := hf' hfa
  have hat : ∀ i, i ∈ (R.outcome ω).terminal := by
    simp only [outcome, pre, time, ops] at hf hfa ⊢
    rw [← hrec,← hts,← hcs] at hf hfa ⊢
    exact B.hAT ω hf hfa
  have hi := installed_eq_true R.P.n₀ R.P.u ω (R.outcome ω) hj.2 hfa hat
  exact ⟨⟨ho,last_of_reserve (by omega) hu _ _ ho hzr hb ht,hi,
    trueSchurIdentity_of_physical R.P.n₀ R.P.u R.E (trueConfig ω) _ hi hf''.1⟩,
    reference_of_reserve hm.le hu _ _ hB₀ hFB hsB hb (href _ _ hlastHist)⟩

end IV.Trace
