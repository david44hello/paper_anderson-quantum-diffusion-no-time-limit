-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H22Visit_v001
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

/-- Only reach of the slot itself is needed, even if a later block never exits. -/
theorem frozen {j n : ℕ} (hj : R.P.n₀ < j) (hm : j ≤ m/2)
    (ha : snap d m j ≤ n) (hu : n ≤ first d m (j+1)) (ω : R.Ω) (hn : R.time n ω ≠ ⊤) :
    (R.pre n ω).components = (R.pre (snap d m j) ω).components := by
  induction n, ha using Nat.le_induction with
  | base => rfl
  | succ n h1 ih =>
    have hlt : n < stageStartIdx d m (j+1) := hu
    obtain ⟨s, hs, hh, hx⟩ := run_chain R.M R.ops R.init R.ord R.aux R.disj R.orders R.auxes
      ω _ hn n (Nat.lt_succ_self _)
    change R.pre (n+1) ω = (R.ops n).exit s at hx
    rw [hx, ← ih hlt.le (R.prior (Nat.le_succ _) hn)]
    unfold ops at hs hh ⊢
    rcases tail_block R.P R.ts R.cs R.clear j n hj hm h1 hlt with ⟨_, hB⟩ | ⟨f,hB,_,hf⟩
    · rw [hB] at hs hh ⊢
      obtain ⟨s0,hs0,rfl⟩ := blockReach_embed (R.clear j _) (clearEmbed R.ts) clearProj
        (fun _ => rfl) _ s hs
      exact clr_comp R.P.n₀ j R.P.u _ _ _ hs0
    · rw [hB] at hs ⊢
      rw [simpleBlock_reach (R.ts,R.cs) f _ s hs]
      exact hf _

theorem clearing : R.Clearing 1 := by
  intro j hj hm y
  let n := opIndex d m j 2 y
  have hS := siteCount_pos d m
  have hy := (siteRank d m y).isLt
  have h1 : snap d m j ≤ n := by
    unfold snap afterSnapshotIdx n opIndex
    rw [rank_site₀]
    nlinarith
  have h2 : n < first d m (j+1) := by
    unfold n first stageStartIdx opIndex
    nlinarith
  have hB : R.ops n = (R.clear j y).embed (clearEmbed R.ts) clearProj := by
    unfold ops n
    rw [scheduleBlocks_opIndex _ j 2 y (by norm_num)]
    unfold runOp
    rw [ite_eq_left ⟨hj, by omega⟩, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl,
      ite_eq_left hm]
  refine ⟨h1,h2,hB,?_⟩
  intro ω hn
  have hr := R.prior h1 hn
  have hcut1 : opIndex d m j 1 (site₀ d m) ≤ cutoffIndex d m := by
    unfold cutoffIndex opIndex
    nlinarith
  have hab1 := not_aborted_before_cutoff R.P R.ts R.cs R.clear R.M R.init rfl
    R.ord R.aux R.disj R.orders R.auxes tileAbortStatement_proof
    (fun k z x s hs _ => clr_abort R.P.n₀ k R.P.u z x s hs) ω _ hcut1
    (R.prior (Nat.le_succ _) hr)
  have hcs := snapshot_components R.P R.ts R.cs R.clear R.M R.init R.ord R.aux
    R.disj R.orders R.auxes ω j hj hm hr hab1
  have hc := (R.frozen hj hm h1 h2.le ω hn).trans hcs
  refine ⟨hc,?_,?_⟩
  · intro s hs i hi
    obtain ⟨p,hp,hv⟩ := R.visited j y ω _ hc s hs i hi
    refine ⟨p,hp,hv.trans ?_⟩
    rw [one_mul]
    have hν : 0 ≤ nu d := by unfold nu delta; positivity
    unfold inspectionRadius
    apply le_trans (half_le_self (by positivity))
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [mul_nonneg hν (Nat.cast_nonneg (α:=ℝ) j)]
  · intro hn'
    obtain ⟨s, hs, hh, hx⟩ := run_chain R.M R.ops R.init R.ord R.aux R.disj R.orders R.auxes
      ω _ hn' n (Nat.lt_succ_self _)
    rw [hB] at hs hh hx
    obtain ⟨s0,hs0,rfl⟩ := blockReach_embed (R.clear j y) (clearEmbed R.ts) clearProj
      (fun _ => rfl) _ s hs
    exact ⟨s0,hs0,hh,hx⟩

end IV.Trace
