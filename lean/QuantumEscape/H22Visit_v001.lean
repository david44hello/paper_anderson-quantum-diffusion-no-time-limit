-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H22Target_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
/- Appendix G, H2(2). Adapted from Yao Xu, anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. See reference notices. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw SignIndex querySigns ObeysQueryRules)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace IV.Trace
variable {d m : ℕ} (R : Trace d m)
open AndersonAC.S2 (Answer)

/-- Even provisional deletions before a rollback are covered. -/
theorem keeps_unseen (n₀ j : ℕ) (u : ℝ) (y : Torus d m) (x : RunRecord d m)
    (s : RunRecord d m × ClearScratch d m) (h : BlockReach (clearingBlock n₀ j u y) x s)
    (i : Torus d m) (hi : i ∈ x.endpoint.active) :
    i ∉ s.2.core → i ∉ s.2.inspected → i ∈ s.2.active := by
  induction h with
  | enter => exact fun _ _ => hi
  | step s a hr hh ih =>
    let r := clearingUpdate (d := d) (m := m) n₀ j u s a
    change i ∉ r.2.core → i ∉ r.2.inspected → i ∈ r.2.active
    intro hcore hinsp
    have hfd : ¬ (s.2.failed = true ∨ s.2.done = true) := by
      change clearingHalted s = false at hh
      simp only [clearingHalted,Bool.or_eq_false_iff] at hh
      simp [hh.1,hh.2]
    have shape := clearingUpdate_shape_ctv n₀ j u s a hfd
    have hc : i ∉ s.2.core := by rw [← shape.core];exact hcore
    have hp : i ∉ s.2.inspected := fun hm => hinsp (clr_update_inspected n₀ j u s a hm)
    have hact := ih hc hp
    rcases shape.cases with h | h | ⟨p,_,_,ha,hp',_⟩ | ⟨p,hp',hac,_,ha,_⟩ | h
    · exact h.2.1.symm ▸ hact
    · exact h.2.2.1.symm ▸ hact
    · change r.2.active = _ at ha
      rw [ha]
      apply Finset.mem_erase.mpr
      refine ⟨?_,hact⟩
      rintro rfl
      apply hinsp
      change r.2.inspected = _ at hp'
      rw [hp'];exact Finset.mem_insert_self _ _
    · change r.2.active = _ at ha
      rw [ha]
      refine Finset.mem_erase.mpr ⟨?_,hact⟩
      rintro rfl
      exact hc ((clr_reach n₀ j u y x s hr).2.2 (actionOf_coreQuery_mem j u s.1 s.2 i hp' hac))
    · exact h.2.2.1.symm ▸ hact

/-- An unchanged scalar label can be re-marked. The whole inspected and core sets
are covered independently of the visible changes to the record. -/
theorem off_exit (j : ℕ) (y i : Torus d m) (s : RunRecord d m × ClearScratch d m)
    (hc : i ∉ s.2.core) (hi : i ∉ s.2.inspected)
    (ha : i ∈ s.1.endpoint.active → i ∈ s.2.active) :
    let z := clearingExit j y s
    (i ∈ z.pending → i ∈ s.1.pending) ∧ z.latest i = s.1.latest i ∧
    (i ∈ z.terminal → i ∈ s.1.terminal) ∧
    (i ∈ s.1.endpoint.active → i ∈ z.endpoint.active) := by
  dsimp only
  rcases clr_exit_cases j y s with he | he | he
  · rw [he];exact ⟨id,rfl,id,id⟩
  · rw [he];simp [clearingFailExit,hc,hi]
  · rw [he];simpa [clearingDoneExit,hc,hi] using ha

/-- Distance to a snapshot pending site is at most half the inspection radius.
The pivot guard points directly to a member of the frozen core. -/
theorem visited (j : ℕ) (y : Torus d m) (ω : R.Ω) (x : RunRecord d m)
    (hcomp : x.components = snapshotComponents (R.pre (snap d m j) ω).pending (separationRadius j))
    (s : RunRecord d m × ClearScratch d m) (hs : BlockReach (R.clear j y) x s)
    (i : Torus d m) (hi : R.touched j y x s i) :
    ∃ p ∈ (R.pre (snap d m j) ω).pending,
      physicalDistance d m i p ≤ inspectionRadius j / 2 := by
  have hcore (t : RunRecord d m × ClearScratch d m) (ht : BlockReach (R.clear j y) x t) :
      t.2.core ⊆ (R.pre (snap d m j) ω).pending := by
    rw [(clr_reach R.P.n₀ j R.P.u y x t ht).2.1]
    intro p hp
    obtain ⟨B,hB,_,hpB⟩ := mem_theCore j R.P.u y x hp
    rw [hcomp] at hB
    obtain ⟨hp',_⟩ := eq_snapComp_of_mem _ _ B hB p hpB
    exact hp'
  have hg := clrGuarded_of_fail (d := d) (m := m) R.P.n₀ j R.P.u y
    (fun rc sc p h => clearingFailGuarded_proof d m j R.P.u rc sc p h)
  have hvisit (t : RunRecord d m × ClearScratch d m) (ht : BlockReach (R.clear j y) x t)
      (hit : i ∈ t.2.inspected) :
      ∃ p ∈ (R.pre (snap d m j) ω).pending,
        physicalDistance d m i p ≤ inspectionRadius j / 2 := by
    obtain ⟨_,_,p,hp,hd⟩ := hg x t ht i hit
    exact ⟨p,hcore t ht hp,hd⟩
  by_cases hc : i ∈ s.2.core
  · refine ⟨i,hcore s hs hc,?_⟩
    simp only [physicalDistance,SimpleGraph.dist_self,Nat.cast_zero]
    unfold inspectionRadius;positivity
  by_cases hin : i ∈ s.2.inspected
  · exact hvisit s hs hin
  have ha := fun h => keeps_unseen R.P.n₀ j R.P.u y x s hs i h hc hin
  have he := off_exit j y i s hc hin (by rw [(clr_reach R.P.n₀ j R.P.u y x s hs).1];exact ha)
  rw [(clr_reach R.P.n₀ j R.P.u y x s hs).1] at he
  rcases hi with h|h|h|h|h|h|h|⟨hh,k,hq⟩
  · exact (hc h).elim
  · exact (hin h).elim
  · exact (h.2 (ha h.1)).elim
  · exact (h.2 (he.1 h.1)).elim
  · exact (h he.2.1).elim
  · exact (h.2 (he.2.2.1 h.1)).elim
  · exact (h.2 (he.2.2.2 h.1)).elim
  · let a : Answer (Torus d m) := (fun _ => none,none)
    obtain ⟨p,b,heq,hp⟩ := clr_next_signs R.P.n₀ j R.P.u s a hh _ hq
    have hip := (Prod.mk.inj (Sum.inl.inj heq)).1
    subst p
    rcases hp with hp | hp
    · exact hvisit _ (.step s a hs hh) hp
    · exact (hc ((clr_reach R.P.n₀ j R.P.u y x s hs).2.2 hp)).elim

end IV.Trace
