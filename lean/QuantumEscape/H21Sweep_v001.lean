-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H21Run_v001
public import QuantumEscape.H21Local_v001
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

/-- Only tile slots and the deterministic end operation occur in this interval. -/
theorem span (j n : ℕ) (h1 : first d m j ≤ n) (h2 : n < snap d m j) :
    decodeJ d m n = j ∧ (decodeK d m n = 0 ∨ decodeK d m n = 1) := by
  have hS := siteCount_pos d m
  unfold snap afterSnapshotIdx opIndex at h2
  rw [rank_site₀] at h2
  unfold first stageStartIdx at h1
  have hm : 4 * j ≤ n / siteCount d m := (Nat.le_div_iff_mul_le hS).mpr h1
  have hh : n / siteCount d m < 4*j + 2 := by
    rw [Nat.div_lt_iff_lt_mul hS]; nlinarith
  constructor
  · rw [decodeJ_eq_div]; omega
  · unfold decodeK; omega

theorem slot_index (j n : ℕ) (hj : R.P.n₀ < j) (hu : j ≤ m/2)
    (h1 : first d m j ≤ n) (h2 : n < snap d m j)
    (x : RunRecord d m) (hx : x ∈ RunBasics R.P n) (t : ℕ) (ω : R.Ω)
    (h0 : (R.ops n).halted (localState R.M (R.ops n) x 0 ω) = false)
    (ht : (R.ops n).halted (localState R.M (R.ops n) x t ω) = false)
    (i : Torus d m) (k : ℕ)
    (hq : Sum.inl (i,k) ∈ querySigns (Torus d m)
      ((R.ops n).next (localState R.M (R.ops n) x t ω))) : k = j-1-R.P.n₀ := by
  classical
  obtain ⟨hJ,hK⟩ := span j n h1 h2
  have he : R.ops n = runOp R.P R.ts R.cs R.clear j (decodeK d m n) (decodeY d m n) := by
    rw [← hJ]; rfl
  rcases hK with ha | ha
  · rw [ha,runOp,ite_eq_left ⟨hj,by omega⟩,ite_eq_left rfl] at he
    cases hT : tileAt R.P j (decodeY d m n) with
    | none =>
      rw [hT] at he
      rw [he] at h0
      cases h0
    | some T =>
      rw [hT] at he
      change R.ops n = (tileBlock R.P j T).embed (tileEmbed R.cs) tileProj at he
      rw [he,localState_embed R.M _ _ _ (fun _ => rfl)] at ht h0 hq
      exact tile_index R.P j n hj (by omega) hJ ha T hT x hx R.M t ω h0 ht i k hq
  · rw [ha,runOp,ite_eq_left ⟨hj,by omega⟩,ite_eq_right (by decide : ¬ (1:ℕ) = 0),ite_eq_left rfl] at he
    split_ifs at he <;> rw [he] at h0 <;> cases h0

/-- Extract the actual global query from a newly seen digit, using the entrance time
of this block. The extra operation at halt issues no sign query. -/
theorem single_new {j n : ℕ} (hj : R.P.n₀ < j) (hu : j ≤ m/2)
    (h1 : first d m j ≤ n) (h2 : n < snap d m j) (ω : R.Ω)
    (hn : R.time (n+1) ω ≠ ⊤) (i : Torus d m) (b : ℕ)
    (hseen : Sum.inl (i,b) ∈ R.seen (n+1) ω)
    (hold : Sum.inl (i,b) ∉ R.seen n ω) : b = j-1-R.P.n₀ := by
  have hr := R.prior (Nat.le_succ n) hn
  obtain ⟨s,x,hE⟩ := BlocksProof.entered_of_blockStart_ne_top R.M R.ops R.init R.ord R.aux
    R.disj R.orders R.auxes hr
  have hx := R.basics n ω hr
  have hpre : R.pre n ω = x := BlocksProof.blockPrestate_eq R.M R.ops R.init R.ord R.aux hE
  rw [hpre] at hx
  obtain ⟨k,hk,halt,hend,-⟩ := halting_step R.M R.ops R.init R.ord R.aux R.disj
    R.orders R.auxes hE hn
  have hs : R.time n ω = s := BlocksProof.blockStart_eq R.M R.ops R.init R.ord R.aux hE
  change R.time (n+1) ω = _ at hend
  unfold seen at hseen hold
  rw [hend] at hseen
  rw [hs] at hold
  simp only [queriedSigns,Set.mem_iUnion,Finset.mem_range] at hseen
  obtain ⟨q,hq,hz⟩ := hseen
  change q < s + k + 1 at hq
  have hge : s ≤ q := by
    by_contra! hlt
    apply hold
    simp only [queriedSigns,Set.mem_iUnion,Finset.mem_range]
    exact ⟨q,hlt,hz⟩
  obtain ⟨t,rfl⟩ : ∃ t, q = s+t := ⟨q-s,by omega⟩
  have htk : t ≤ k := by omega
  have hidx := BlocksProof.seg_index R.M R.ops R.init R.ord R.aux R.disj R.orders hE t
    (fun a ha => hk a (by omega))
  have hq' : R.Q (s+t) ω = gnext R.ops (n,x,localState R.M (R.ops n) x t ω) := by
    unfold Q; rw [BlocksProof.runQ_eq,hidx]
  rw [hq'] at hz
  rcases lt_or_eq_of_le htk with hlt | rfl
  · rw [gnext,ite_eq_right (by rw [hk t hlt]; decide)] at hz
    exact R.slot_index j n hj hu h1 h2 x hx t ω (hk 0 (by omega)) (hk t hlt) i b hz
  · rw [gnext,ite_eq_left (by exact halt)] at hz
    simp [querySigns] at hz

theorem newly_seen {j : ℕ} (hj : R.P.n₀ < j) (hu : j ≤ m/2)
    (ω : R.Ω) (hn : R.time (snap d m j) ω ≠ ⊤) (i : Torus d m) (b : ℕ)
    (hs : Sum.inl (i,b) ∈ R.seen (snap d m j) ω)
    (ho : Sum.inl (i,b) ∉ R.seen (first d m j) ω) : b = j-1-R.P.n₀ := by
  suffices h : ∀ n, first d m j ≤ n → n ≤ snap d m j →
      Sum.inl (i,b) ∈ R.seen n ω → b = j-1-R.P.n₀ from
    h _ (afterSnapshotIdx_ge j) le_rfl hs
  intro n hn₀
  induction n,hn₀ using Nat.le_induction with
  | base => exact fun _ h => (ho h).elim
  | succ n h1 ih =>
    intro h2 hseen
    by_cases hp : Sum.inl (i,b) ∈ R.seen n ω
    · exact ih (Nat.le_of_succ_le h2) hp
    exact R.single_new hj hu h1 h2 ω (R.prior h2 hn) i b hseen hp

/-- No pending test at the end of the sweep. The result applies to newly marked sites. -/
theorem untouched {j : ℕ} (hj : R.P.n₀ < j) (hu : j ≤ m/2)
    (i : Torus d m) (ω : R.Ω) (hb : ω ∈ R.began j i) (hs : R.time (snap d m j) ω ≠ ⊤)
    (k : ℕ) (hk : j-R.P.n₀ ≤ k) : Sum.inl (i,k) ∉ R.seen (snap d m j) ω := by
  intro hseen
  have h := R.newly_seen hj hu ω hs i k hseen ((R.beginning hj hu i ω hb).2 k (by omega))
  omega

end IV.Trace
