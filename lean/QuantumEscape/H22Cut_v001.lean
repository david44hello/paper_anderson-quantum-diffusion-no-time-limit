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

/-- Field-level control for the interpretation of "terminal". This is a conditional
transition calculation and does not assert that the inputs occur on every run. -/
theorem final_flag (x : RunRecord d m) (sc : TileScratch d m) (i : Torus d m)
    (h : i ∈ x.endpoint.active) (ht : i ∉ x.terminal) (hc : sc.consumed i = true) :
    i ∈ (commitTrial x sc true).endpoint.active ∧
    i ∈ (commitTrial x sc true).terminal ∧ (commitTrial x sc true).terminal ≠ x.terminal := by
  have hf : i ∈ (commitTrial x sc true).terminal := by simp [commitTrial,hc]
  exact ⟨h,hf,fun he => ht (he ▸ hf)⟩

theorem late_step (n : ℕ) (hn : first d m (m/2+1) ≤ n) (x : RunRecord d m)
    (hx : x ∈ RunBasics R.P n)
    (s : RunRecord d m × (TileScratch d m × ClearScratch d m)) (hs : BlockReach (R.ops n) x s) :
    ((R.ops n).exit s).endpoint.active = x.endpoint.active := by
  have hl : m/2 < decodeJ d m n := by
    rw [decodeJ_eq_div]
    have h : 4*(m/2+1) ≤ n / siteCount d m :=
      (Nat.le_div_iff_mul_le (siteCount_pos d m)).mpr hn
    omega
  have simple (f : RunRecord d m → RunRecord d m)
      (hf : R.ops n = simpleBlock (R.ts,R.cs) f) : (R.ops n).exit s = f x := by
    rw [hf] at hs ⊢
    rw [simpleBlock_reach (R.ts,R.cs) f _ s hs]
    rfl
  by_cases hin : R.P.n₀ < decodeJ d m n ∧ decodeJ d m n ≤ m + 1
  swap
  · rw [simple id (by unfold ops scheduleBlocks runOp; rw [ite_eq_right hin])]
    rfl
  by_cases hk0 : decodeK d m n = 0
  · cases hT : tileAt R.P (decodeJ d m n) (decodeY d m n) with
    | none =>
      rw [simple id (by unfold ops scheduleBlocks runOp; rw [ite_eq_left hin, ite_eq_left hk0, hT])]
      rfl
    | some T =>
      have hB : R.ops n = (tileBlock R.P (decodeJ d m n) T).embed (tileEmbed R.cs) tileProj := by
        unfold ops scheduleBlocks runOp
        rw [ite_eq_left hin, ite_eq_left hk0, hT]
      rw [hB] at hs ⊢
      obtain ⟨s0,hs0,rfl⟩ := blockReach_embed (tileBlock R.P _ T) (tileEmbed R.cs) tileProj
        (fun _ => rfl) _ s hs
      exact (tileFreshMono_reach R.P _ T x s0 hs0).2.2.2.2
  by_cases hk1 : decodeK d m n = 1
  · by_cases hy : decodeY d m n = site₀ d m
    · rw [simple (guardMap (endMap R.P (decodeJ d m n))) (by
        unfold ops scheduleBlocks runOp
        rw [ite_eq_left hin, ite_eq_right hk0, ite_eq_left hk1, ite_eq_left hy])]
      unfold guardMap
      split_ifs with ha
      · rfl
      have hxa : x.aborted = false := by simpa using ha
      obtain ⟨_,_,h3⟩ := hx hxa
      have hph := (phaseOf_end R.P n hk1 ((decodeY_eq_site₀_iff n).mp hy) hin.1 hin.2).1
      rw [hph] at h3
      exact (endMap_fields R.P _ x).1.trans (sweepEndActive_eq_rb x h3.reserve)
    · rw [simple id (by
        unfold ops scheduleBlocks runOp
        rw [ite_eq_left hin, ite_eq_right hk0, ite_eq_left hk1, ite_eq_right hy])]
      rfl
  by_cases hk2 : decodeK d m n = 2
  · rw [simple id (by
      unfold ops scheduleBlocks runOp
      rw [ite_eq_left hin, ite_eq_right hk0, ite_eq_right hk1, ite_eq_left hk2, ite_eq_right (not_le.mpr hl)])]
    rfl
  by_cases hy : decodeJ d m n ≤ m ∧ decodeY d m n = site₀ d m
  · rw [simple (guardMap (stageMap R.P (decodeJ d m n))) (by
      unfold ops scheduleBlocks runOp
      rw [ite_eq_left hin, ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk2, ite_eq_left hy])]
    unfold guardMap
    split_ifs
    · rfl
    let j := decodeJ d m n
    exact (stageWith_fields _ (resetMapA_keepsBasics (stageScale R.P.u j m))
      (sweepTheta R.P.u m (j+1)) (sweepScale R.P.u m (j+1)) (j = m/2) x).1
  · rw [simple id (by
      unfold ops scheduleBlocks runOp
      rw [ite_eq_left hin, ite_eq_right hk0, ite_eq_right hk1, ite_eq_right hk2, ite_eq_right hy])]
    rfl

theorem cutoff : R.Cutoff := by
  intro n hn ω hr
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hp := R.prior (Nat.le_succ n) hr
    obtain ⟨s, hs, _, hx⟩ := run_chain R.M R.ops R.init R.ord R.aux R.disj R.orders R.auxes
      ω _ hr n (Nat.lt_succ_self _)
    change R.pre (n+1) ω = (R.ops n).exit s at hx
    rw [hx, R.late_step n hn _ (R.basics n ω hp) s hs]
    exact ih hp

end IV.Trace
