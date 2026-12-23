-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H21Target_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
/- Appendix G, H2(1). Based on Yao Xu, anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96 (Apache-2.0).
   See the accompanying source manifest for attribution and modifications. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw SignIndex Query queriedSigns querySigns retained
  ObeysQueryRules Answer)
open AndersonAC.SolS2 (signFlip signFlip_retained signFlip_involutive map_restrict_signs_of_invariant)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace IV.Trace
variable {d m : ℕ} (R : Trace d m)

/-- Any exposed clearing digit was in the core or was recorded in the inspected list
before an outcome test, including a pivot at the very step of failure. -/
theorem failed_clear (n₀ j : ℕ) (u : ℝ) (y : Torus d m) (M : ℕ → ℕ)
    (x : RunRecord d m) (k : ℕ) (ω : RandomSources (Torus d m) M) :
    let B := clearingBlock n₀ j u y
    (∀ t < k, B.halted (localState M B x t ω) = false) →
    (localState M B x k ω).2.failed = true →
    ∀ t < k, ∀ i b, Sum.inl (i,b) ∈ querySigns (Torus d m)
      (B.next (localState M B x t ω)) → i ∈ (B.exit (localState M B x k ω)).pending := by
  intro B hnh hf t ht i b hq
  have hinv := clr_local_inv n₀ j u y M x ω k
  obtain ⟨p,c,he,hp⟩ := clr_next_signs n₀ j u (localState M B x t ω)
    (localAnswer (Torus d m) M (machineRun (Torus d m) M (B.enter x) B.next B.update t ω).2
      (B.next (localState M B x t ω)) ω) (hnh t ht) _ hq
  have hi : i = p := (Prod.mk.inj (Sum.inl.inj he)).1
  subst p
  have hpk : i ∈ (localState M B x k ω).2.inspected ∨ i ∈ (localState M B x k ω).2.core := by
    rcases hp with hp | hp
    · exact Or.inl (clr_local_inspected_mono n₀ j u y M x ω (t+1) k ht hp)
    · right
      have h' := (clr_local_inv n₀ j u y M x ω t).2
      rw [hinv.2.1, ← h'.1]
      exact h'.2 hp
  obtain ⟨hab,hsch,hcore⟩ := clr_nonempty_of_running n₀ j u y M x ω (hnh 0 (by omega))
  have hc : (localState M B x k ω).2.core ≠ ∅ := by rw [hinv.2.1]; exact hcore
  change i ∈ (clearingExit j y (localState M B x k ω)).pending
  unfold clearingExit
  rw [hinv.1]
  simp only [hab,hsch,hc,Bool.false_eq_true,ite_false,decide_true,Bool.not_true,hf,ite_true]
  change i ∈ x.pending ∪ (localState M B x k ω).2.core ∪ (localState M B x k ω).2.inspected
  exact hpk.elim (Finset.mem_union_right _) (fun h => Finset.mem_union_left _ (Finset.mem_union_right _ h))

theorem local_rules : R.LocalRules := by
  classical
  constructor
  · intro j hj hm T s
    constructor
    · intro h i hi ha
      have hn : ¬ m / 2 < j := by omega
      simp only [failTrial,h,ite_true,hn,ite_false,markTile]
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hi,ha⟩)
    · intro h i hs
      have hn : ¬ usesTrue s i := fun hu => h hu.1
      simp only [tileQuery,hs,hn,ite_false]
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl⟩
  · intro j y x k ω
    exact failed_clear R.P.n₀ j R.P.u y R.M x k ω

/-- A true sign query in an ordinary running tile has exactly the next index. -/
theorem digit_query (P : TilePlan d m) (j : ℕ) (T : Fin (P.cover j).cover.count)
    (s : RunRecord d m × TileScratch d m) (hm : j ≤ m) (i : Torus d m) (k : ℕ)
    (hq : Sum.inl (i,k) ∈ querySigns (Torus d m) (tileQuery P j T s)) :
    s.2.attempt = 0 ∧ i ∈ TS P j T ∧ i ∈ s.1.endpoint.active ∧ i ∉ s.1.pending ∧
      k = s.1.prefixLength i := by
  classical
  have hf : ¬ IsFinalSweep m j := not_lt.mpr hm
  unfold tileQuery at hq
  cases hs : s.2.site with
  | none =>
    rw [hs] at hq
    simp only at hq
    split_ifs at hq <;> simp [querySigns] at hq
  | some a =>
    rw [hs] at hq
    simp only [hf, ite_false] at hq
    split_ifs at hq with ha ht hu <;> simp [querySigns] at hq
    obtain ⟨rfl,hk⟩ := hq
    exact ⟨ht.1,ha.1,ha.2.1,ht.2,hk⟩

theorem tile_index (P : TilePlan d m) (j : ℕ) (n : ℕ) (hj : P.n₀ < j) (hm : j ≤ m)
    (hJ : decodeJ d m n = j) (hK : decodeK d m n = 0)
    (T : Fin (P.cover j).cover.count) (hT : tileAt P j (decodeY d m n) = some T)
    (x : RunRecord d m) (hx : x ∈ RunBasics P n)
    (M : ℕ → ℕ) (t : ℕ) (ω : RandomSources (Torus d m) M)
    (h0 : (tileBlock P j T).halted (localState M (tileBlock P j T) x 0 ω) = false)
    (ht : (tileBlock P j T).halted (localState M (tileBlock P j T) x t ω) = false)
    (i : Torus d m) (k : ℕ) (hq : Sum.inl (i,k) ∈ querySigns (Torus d m)
        ((tileBlock P j T).next (localState M (tileBlock P j T) x t ω))) :
    k = j - 1 - P.n₀ := by
  have hab : x.aborted = false := by
    cases h : x.aborted
    · rfl
    · rw [localState_zero] at h0
      simp [tileBlock,h] at h0
  have hstep := localState_induct M (tileBlock P j T) x (FirstTrialInv x)
    (firstTrialInv_enter P j T x) (firstTrialInv_update P j T x) t ω
  rw [tileBlock_next_running P j T _ ht] at hq
  obtain ⟨ha,hi,hm',hp,hk⟩ := digit_query P j T _ hm i k hq
  have he := hstep.2 ha ht
  rw [he] at hm' hp hk
  have hph := (hx hab).2.2
  have hphase := (phaseOf_tile P n hK (by omega) (by omega)).1
  rw [hphase,hJ,← rank_decodeY] at hph
  have hsp : SweepProps P j (siteRank d m (decodeY d m n)) x := hph
  exact hk.trans (hsp.undone i hm' hp (not_processedBy_of_mem P _ _ T hT i hi))
end IV.Trace
