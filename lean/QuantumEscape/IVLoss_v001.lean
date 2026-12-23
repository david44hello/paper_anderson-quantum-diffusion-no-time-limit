-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVAveraging_v001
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
theorem nonclear_step (n : ℕ) (hk2 : ¬ decodeK d m n = 2) (x : RunRecord d m)
    (hx : x ∈ RunBasics R.P n)
    (s : RunRecord d m × (TileScratch d m × ClearScratch d m)) (hs : BlockReach (R.ops n) x s) :
    ((R.ops n).exit s).endpoint.active = x.endpoint.active := by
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


theorem until_snap {j n : ℕ} (h1 : first d m j ≤ n) (h2 : n ≤ snap d m j)
    {ω : R.Ω} (hn : R.time n ω ≠ ⊤) :
    (R.pre n ω).endpoint.active = (R.pre (first d m j) ω).endpoint.active := by
  induction n,h1 using Nat.le_induction with
  | base => rfl
  | succ n h1 ih =>
    have hp := R.prior (Nat.le_succ n) hn
    have hk := (span j n h1 h2).2
    obtain ⟨s,hs,_,hx⟩ := run_chain R.M R.ops R.init R.ord R.aux R.disj R.orders R.auxes
      ω _ hn n (Nat.lt_succ_self _)
    change R.pre (n+1) ω = (R.ops n).exit s at hx
    rw [hx,R.nonclear_step n (by omega) _ (R.basics n ω hp) _ hs,ih (by omega) hp]

theorem slow (hd : 3 ≤ d) (j : ℕ) :
    (4:ℝ) ^ ((8+nu d)*(j:ℝ)) ≤ 4^(10*j) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hm : nu d ≤ 2 := by
    unfold nu delta
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) j)]

theorem preserves (hd : 3 ≤ d) {j : ℕ} (hj : R.P.n₀ < j) (hm : j ≤ m/2)
    {ω : R.Ω} {i : Torus d m} (hb : ω ∈ R.began j i) (hno : ω ∉ R.nearPending j i)
    {n : ℕ} (h1 : snap d m j ≤ n) (h2 : n ≤ first d m (j+1)) (hn : R.time n ω ≠ ⊤) :
    i ∈ (R.pre n ω).endpoint.active ∧ i ∉ (R.pre n ω).pending := by
  induction n,h1 using Nat.le_induction with
  | base =>
    have he := R.until_snap (j:=j) (afterSnapshotIdx_ge j) le_rfl hn
    refine ⟨he.symm ▸ hb.2.2.1, fun hi => hno ⟨hb,hn,i,hi,?_⟩⟩
    simp [physicalDistance]
    <;> positivity
  | succ n h1 ih =>
    have hp := R.prior (Nat.le_succ n) hn
    obtain ⟨ha,hp'⟩ := ih (by omega) hp
    by_cases hK : decodeK d m n = 2
    · obtain ⟨hJ,-⟩ := decode_stage_tail j n h1 h2
      let y := decodeY d m n
      have he : opIndex d m j 2 y = n := by rw [← hJ,← hK]; exact opIndex_decode n
      have h := (R.clearing j hj hm y).2.2.2
      dsimp only at h
      rw [he] at h
      obtain ⟨_,hv,hz⟩ := h ω hp
      obtain ⟨s,hs,_,hx⟩ := hz hn
      have ht : ¬ R.touched j y (R.pre n ω) s i := by
        intro hti
        obtain ⟨p,hh,hr⟩ := hv s hs i hti
        rw [one_mul] at hr
        exact hno ⟨hb,R.prior h1 hp,p,hh,hr.trans (slow hd j)⟩
      rw [hx]
      constructor
      · by_contra hbad
        exact ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha,hbad⟩)))))))
      · intro hbad
        exact ht (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbad,hp'⟩))))
    obtain ⟨s,hs,_,hx⟩ := run_chain R.M R.ops R.init R.ord R.aux R.disj R.orders R.auxes
      ω _ hn n (Nat.lt_succ_self _)
    change R.pre (n+1) ω = (R.ops n).exit s at hx
    rw [hx]
    refine ⟨by rw [R.nonclear_step n hK _ (R.basics n ω hp) s hs]; exact ha,?_⟩
    obtain ⟨f,hf,hkeep,_⟩ := (tail_block R.P R.ts R.cs R.clear j n hj hm h1 h2).resolve_left
      (fun h => hK h.1)
    unfold ops at hs ⊢
    rw [hf] at hs ⊢
    rw [simpleBlock_reach (R.ts,R.cs) f _ s hs]
    change i ∉ (f _).pending
    rw [(hkeep _).1]
    exact hp'
end IV.Trace
