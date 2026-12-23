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

abbrev ord := scheduleSets (runOrderSet R.P)
abbrev aux := scheduleSets (runAuxSet R.P)

theorem orders : BlocksProof.HOrders R.M R.ops R.ord :=
  runOps_orders R.P R.ts R.cs R.clear
    (fun j y M S => clearingBlock_orders R.P.n₀ j R.P.u y M S)

theorem auxes : BlocksProof.HAux R.M R.ops R.aux :=
  runOps_aux R.P R.ts R.cs R.clear R.M
    (fun j y S => clearingBlock_aux R.P.n₀ j R.P.u y R.M S)

theorem disj : Pairwise fun n n' => Disjoint (R.ord n) (R.ord n') :=
  runOrderSet_disjoint R.P

theorem stopped :
    ∃ hQ : ObeysQueryRules (Torus d m) R.Q,
    ∃ hτ : ∀ n, IsStoppingTime (retainedFiltration (Torus d m) hQ) (R.time n),
      (∀ n, R.time n ≤ R.time (n+1)) ∧
      (∀ n, Measurable[(hτ n).measurableSpace] (R.pre n)) := by
  have hm : ∀ j y, (R.clear j y).IsMeasurable :=
    fun j y => clearingBlock_measurable R.P.n₀ j R.P.u y
  obtain ⟨hQ, hτ, hmono, hp, -, -⟩ := blockComposition_proof machineRun_proof
    (Torus d m) R.M (RunRecord d m) (RunRecord d m × (TileScratch d m × ClearScratch d m))
    R.ops R.init (fun n => runOp_measurable R.P R.ts R.cs R.clear hm _ _ _)
    R.ord R.disj R.aux (runAuxSet_disjoint R.P) R.orders R.auxes
  exact ⟨hQ,hτ,hmono,hp⟩

theorem rules : ObeysQueryRules (Torus d m) R.Q := R.stopped.choose

theorem times : Monotone R.time := by
  obtain ⟨_,_,hm,_⟩ := R.stopped
  exact monotone_nat_of_le_succ hm

theorem prior {n n' : ℕ} {ω : R.Ω} (hl : n ≤ n') (hr : R.time n' ω ≠ ⊤) :
    R.time n ω ≠ ⊤ := ne_top_of_le_ne_top hr (R.times hl ω)

theorem step {n : ℕ} {ω : R.Ω} (hn : R.time (n+1) ω ≠ ⊤) :
    ∃ k, (∀ t < k, (R.ops n).halted (localState R.M (R.ops n) (R.pre n ω) t ω) = false) ∧
      (R.ops n).halted (localState R.M (R.ops n) (R.pre n ω) k ω) = true ∧
      R.pre (n+1) ω = (R.ops n).exit (localState R.M (R.ops n) (R.pre n ω) k ω) := by
  obtain ⟨s,x,hE⟩ := BlocksProof.entered_of_blockStart_ne_top R.M R.ops R.init R.ord R.aux
    R.disj R.orders R.auxes (R.prior (Nat.le_succ n) hn)
  obtain ⟨k,hk,halt,_,hp⟩ := halting_step R.M R.ops R.init R.ord R.aux R.disj
    R.orders R.auxes hE hn
  have he : R.pre n ω = x := BlocksProof.blockPrestate_eq R.M R.ops R.init R.ord R.aux hE
  rw [he]
  exact ⟨k,hk,halt,hp⟩

theorem basics (n : ℕ) (ω : R.Ω) (hn : R.time n ω ≠ ⊤) : R.pre n ω ∈ RunBasics R.P n := by
  induction n with
  | zero =>
    have he : R.pre 0 ω = R.init := BlocksProof.blockPrestate_eq R.M R.ops R.init R.ord R.aux
      (BlocksProof.entered_zero R.M R.ops R.init R.ord R.aux ω)
    rw [he]
    exact initialRecord_runBasics R.P _ _ _ _ _ _ _
  | succ n ih =>
    obtain ⟨k,hk,halt,hp⟩ := R.step hn
    rw [hp]
    exact runBasics_closed' R.P R.P.n₀ R.P.u R.ts R.cs n _ k ω
      (ih (R.prior (Nat.le_succ n) hn)) hk halt

theorem fresh (n : ℕ) (ω : R.Ω) (hn : R.time n ω ≠ ⊤) :
    ∀ z ∈ declaredFresh (R.pre n ω), z ∉ R.seen n ω := by
  have hq := runOps_query R.P R.ts R.cs R.clear R.M tileQueryStatement_proof
    (fun j y x k ω hk hh => clr_query R.P.n₀ j R.P.u y _ x k ω hk hh)
  obtain ⟨s,x,hE⟩ := BlocksProof.entered_of_blockStart_ne_top R.M R.ops R.init R.ord R.aux
    R.disj R.orders R.auxes hn
  have ht : R.time n ω = s := BlocksProof.blockStart_eq R.M R.ops R.init R.ord R.aux hE
  have he : R.pre n ω = x := BlocksProof.blockPrestate_eq R.M R.ops R.init R.ord R.aux hE
  unfold seen
  rw [ht,he]
  exact declared_unqueried R.M R.ops R.init R.ord R.aux R.disj R.orders R.auxes
    declaredFresh hq ω n s x hE

theorem beginning {j : ℕ} (hj : R.P.n₀ < j) (hu : j ≤ m/2)
    (i : Torus d m) (ω : R.Ω) (h : ω ∈ R.began j i) :
    (R.pre (first d m j) ω).prefixLength i = j - 1 - R.P.n₀ ∧
    ∀ k, j - 1 - R.P.n₀ ≤ k → Sum.inl (i,k) ∉ R.seen (first d m j) ω := by
  obtain ⟨hr, hab, ha, hp⟩ := h
  have he : first d m j = opIndex d m j 0 (site₀ d m) := by
    unfold first stageStartIdx opIndex
    rw [rank_site₀]; ring
  have hph : phaseOf R.P (first d m j) = .sweep j 0 := by
    rw [he]; exact phaseOf_firstTile R.P j hj (by omega)
  have hl : first d m j ≤ finalStart d m := by
    rw [finalStart_eq]; unfold first stageStartIdx
    rw [show (m + 1) * (4 * siteCount d m) = (4 * (m + 1)) * siteCount d m by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨hterm,hlen,-⟩ := runBasics_sweepStart R.P j (by omega) _ hph hl
    (fun hf => by unfold IsFinalSweep at hf; omega) _ (R.basics _ ω hr) hab
  exact ⟨hlen i ha hp, fun k hk => R.fresh _ ω hr _
    ⟨hab,i,k,rfl,hp,hterm i ha,(hlen i ha hp).le.trans hk⟩⟩

end IV.Trace
