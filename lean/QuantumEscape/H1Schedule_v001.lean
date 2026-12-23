-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Frame_v001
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
open AndersonAC.S2 (Query Answer)
variable {d m : ℕ}
def lastSlot (d m : ℕ) := opIndex d m (m+1) 1 (site₀ d m)

theorem last_bounds (d m : ℕ) :
    first d m (m+1) ≤ lastSlot d m ∧ lastSlot d m < first d m (m+2) := by
  have := siteCount_pos d m
  unfold first stageStartIdx lastSlot opIndex
  rw [rank_site₀]
  constructor <;> nlinarith

theorem last_phase (P : TilePlan d m) (hn : P.n₀ ≤ m) :
    boxPhase P (lastSlot d m) = .tile (m+1) (siteCount d m) := by
  obtain ⟨hj,hk,hy⟩ := decode_opIndex (m+1) 1 (site₀ d m) (by norm_num)
  have h0 := (decodeY_eq_site₀_iff _).mp hy
  exact (boxPhase_finalEnd P _ hk h0 (by rw [hj];omega) hj).1.trans (by rw [hj])

theorem first_phase (P : TilePlan d m) (k : ℕ) (hl : P.n₀ ≤ k) (hu : k ≤ m) :
    boxPhase P (first d m (k+1)) = .tile (k+1) 0 := by
  have h := boxPhase_opTile P (k+1) (site₀ d m) (by omega) (by omega)
  unfold opIndex at h
  rw [rank_site₀,Nat.add_zero,Nat.add_zero] at h
  exact h

theorem tile_same (P : TilePlan d m) (j : ℕ) (T : Fin (P.cover j).cover.count)
    (x : RunRecord d m) (s : RunRecord d m × TileScratch d m)
    (h : BlockReach (tileBlock P j T) x s) :
    s.1.endpoint = x.endpoint ∧ s.1.r = x.r := by
  have fail (v : RunRecord d m × TileScratch d m) :
      (failTrial P j T v).1.endpoint = v.1.endpoint ∧ (failTrial P j T v).1.r = v.1.r := by
    unfold failTrial
    split_ifs <;> exact ⟨rfl,rfl⟩
  have sc (v : RunRecord d m × TileScratch d m) (i : Torus d m) (a : ℝ) :
      (scalarStep P j T v i a).1.endpoint = v.1.endpoint ∧ (scalarStep P j T v i a).1.r = v.1.r := by
    unfold scalarStep
    dsimp only
    split_ifs
    · exact ⟨rfl,rfl⟩
    · exact fail v
  have st (v : RunRecord d m × TileScratch d m) (q : Query (Torus d m)) (a : Answer (Torus d m)) :
      (tileStep P j T v q a).1.endpoint = v.1.endpoint ∧ (tileStep P j T v q a).1.r = v.1.r := by
    cases q <;> cases hh : v.2.site <;> simp only [tileStep,hh] <;>
      first | exact ⟨trivial,trivial⟩ | exact ⟨rfl,rfl⟩ | exact sc v _ _
  induction h with
  | enter =>
    simp only [tileBlock]
    split_ifs <;> exact ⟨rfl,rfl⟩
  | step s a _ hh ih =>
    change s.2.halted = false at hh
    simp only [tileBlock,hh,Bool.false_eq_true,ite_false]
    have h' := st (s.1, logQuery (tileQuery P j T s) s.2) (tileQuery P j T s) a
    exact ⟨h'.1.trans ih.1,h'.2.trans ih.2⟩

variable (R : Trace d m)

theorem last_tiles (hn : R.P.n₀ ≤ m) (ω : R.Ω) {n : ℕ}
    (h₀ : first d m (m+1) ≤ n) (h₁ : n ≤ lastSlot d m) (hr : R.time n ω ≠ ⊤) :
    let x := R.boundary m ω
    let y := R.pre n ω
    y.endpoint = x.endpoint ∧ y.r = x.r ∧ (x.aborted = true → y.aborted = true) := by
  induction n,h₀ using Nat.le_induction with
  | base => exact ⟨rfl,rfl,id⟩
  | succ n h₀ ih =>
    obtain ⟨s,hs,_,hx⟩ := run_chain R.M R.ops R.init R.ord R.aux R.disj R.orders R.auxes
      ω _ hr n (Nat.lt_succ_self _)
    change R.pre (n+1) ω = (R.ops n).exit s at hx
    obtain ⟨he,hr',ha⟩ := ih (by omega) (R.prior (Nat.le_succ _) hr)
    have hp := siteCount_pos d m
    have hlo : 4*(m+1) ≤ n / siteCount d m := (Nat.le_div_iff_mul_le hp).mpr h₀
    have hhi : n / siteCount d m < 4*(m+1)+1 := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      unfold lastSlot opIndex at h₁
      rw [rank_site₀] at h₁
      omega
    have hj : decodeJ d m n = m+1 := by rw [decodeJ_eq_div];omega
    have hk : decodeK d m n = 0 := by unfold decodeK;omega
    dsimp only
    rw [hx]
    unfold ops scheduleBlocks runOp at hs ⊢
    rw [hj,hk,ite_eq_left ⟨by omega,le_rfl⟩,ite_eq_left rfl] at hs ⊢
    cases hT : tileAt R.P (m+1) (decodeY d m n) with
    | none =>
      rw [hT] at hs
      rw [simpleBlock_reach (R.ts,R.cs) id _ s hs]
      exact ⟨he,hr',ha⟩
    | some T =>
      rw [hT] at hs
      obtain ⟨s0,h0,rfl⟩ := blockReach_embed (tileBlock R.P _ T) (tileEmbed R.cs) tileProj
        (fun _ => rfl) _ s hs
      obtain ⟨h1,h2⟩ := tile_same R.P _ T _ _ h0
      exact ⟨h1.trans he,h2.trans hr',fun h =>
        (tileFreshMono_reach R.P _ T _ _ h0).2.2.2.1 (ha h)⟩

theorem tail_id (n : ℕ) (hl : lastSlot d m < n) (hu : n < first d m (m+2)) :
    R.ops n = simpleBlock (R.ts,R.cs) id := by
  have hp := siteCount_pos d m
  have hlo : 4*(m+1)+1 ≤ n / siteCount d m := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    unfold lastSlot opIndex at hl
    rw [rank_site₀] at hl
    omega
  have hhi : n / siteCount d m < 4*(m+2) := (Nat.div_lt_iff_lt_mul hp).mpr hu
  have hj : decodeJ d m n = m+1 := by rw [decodeJ_eq_div];omega
  have hk : decodeK d m n ≠ 0 := by unfold decodeK;omega
  have hy : decodeK d m n = 1 → decodeY d m n ≠ site₀ d m := by
    intro hk1 he
    have hz := (decodeY_eq_site₀_iff n).mp he
    have heq : n / siteCount d m = 4*(m+1)+1 := by unfold decodeK at hk1;omega
    have hdiv := Nat.mod_add_div n (siteCount d m)
    rw [hz,heq,zero_add,mul_comm] at hdiv
    unfold lastSlot opIndex at hl
    rw [rank_site₀] at hl
    omega
  unfold ops scheduleBlocks runOp
  rw [hj]
  split_ifs <;> first | rfl | omega | solve_by_elim

end IV.Trace
