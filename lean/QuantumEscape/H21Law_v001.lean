-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H21Sweep_v001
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

theorem measurable_active (i : Torus d m) :
    MeasurableSet {x : RunRecord d m | i ∈ x.endpoint.active} := by
  have h : Measurable (fun x : RunRecord d m => (RunRecord.code x).2.1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp
      (measurable_fst.comp (measurable_snd.comp (RunRecord.measurable_code d m))))
  have he : {x : RunRecord d m | i ∈ x.endpoint.active} =
      (fun x : RunRecord d m => (RunRecord.code x).2.1.1 i) ⁻¹' {true} := by
    ext x; simp [RunRecord.code,finsetCode]
  rw [he]; exact h (measurableSet_singleton true)

theorem measurable_near (j : ℕ) (i : Torus d m) :
    MeasurableSet {x : RunRecord d m | ∃ y ∈ x.pending,
      physicalDistance d m i y ≤ (4:ℝ)^(10*j)} := by
  classical
  let r := fun y => physicalDistance d m i y ≤ (4:ℝ)^(10*j)
  have he : {x : RunRecord d m | ∃ y ∈ x.pending, r y} =
      ⋃ y, ⋃ _ : r y, {x : RunRecord d m | y ∈ x.pending} := by
    ext x; simp only [Set.mem_ofPred_eq,Set.mem_iUnion]; aesop
  change MeasurableSet {x : RunRecord d m | ∃ y ∈ x.pending, r y}
  rw [he]
  exact MeasurableSet.iUnion fun y => MeasurableSet.iUnion fun _ => measurableSet_pending_mem y

/-- Both the pre-sweep status and the post-sweep test are in the stopped history. -/
theorem near_recorded (j : ℕ) (i : Torus d m) :
    R.Recorded (snap d m j) (R.nearPending j i) := by
  obtain ⟨hQ,hτ,hm,hp⟩ := R.stopped
  have hf (n : ℕ) : MeasurableSet[(hτ n).measurableSpace] {ω | R.time n ω ≠ ⊤} := by
    have he : {ω | R.time n ω ≠ ⊤} = ⋃ t : ℕ, {ω | R.time n ω = t} := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
      constructor
      · intro h; exact ⟨_,(WithTop.coe_untop _ h).symm⟩
      · rintro ⟨t,ht⟩;rw [ht];exact WithTop.coe_ne_top
    rw [he]
    exact MeasurableSet.iUnion fun t => (hτ n).measurableSet_eq' t
  have hh : MeasurableSet[(hτ (first d m j)).measurableSpace] (R.began j i) :=
    (hf _).inter ((hp _ ((measurable_aborted (d := d) (m := m))
      (measurableSet_singleton false))).inter
      ((hp _ (measurable_active i)).inter ((hp _ (measurableSet_pending_mem i)).compl)))
  have hl : first d m j ≤ snap d m j := afterSnapshotIdx_ge j
  have hB : MeasurableSet[(hτ (snap d m j)).measurableSpace] (R.nearPending j i) :=
    ((IsStoppingTime.measurableSpace_mono (hτ _) (hτ _) (R.times hl)) _ hh).inter
      ((hf _).inter (hp _ (measurable_near j i)))
  exact ⟨fun _ h => h.2.1, fun q => ((hτ _).measurableSet_inter_eq_iff _ q).mp
    (hB.inter ((hτ _).measurableSet_eq' q))⟩

theorem recorded_measurable {n : ℕ} {D : Set R.Ω} (hD : R.Recorded n D) :
    MeasurableSet D := by
  have he : D = ⋃ q : ℕ, D ∩ {ω | R.time n ω = q} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hw
      exact ⟨_,hw,(WithTop.coe_untop _ (hD.1 ω hw)).symm⟩
    · rintro ⟨q,hw,-⟩; exact hw
  rw [he]
  exact MeasurableSet.iUnion fun q => (retainedFiltration (Torus d m) R.rules).le q _ (hD.2 q)

/-- For a reached, recorded event, the whole fibre of a path with unused coordinates
belongs to the same event. No a.e. version of a point conditional is needed. -/
theorem stays {n : ℕ} {D : Set R.Ω} (hD : R.Recorded n D) (ω : R.Ω) (hw : ω ∈ D)
    (mask : Set (SignIndex (Torus d m))) (hm : Disjoint mask (R.seen n ω)) :
    signFlip (Torus d m) mask ω ∈ D ∧
    R.time n (signFlip (Torus d m) mask ω) = R.time n ω := by
  let q := (R.time n ω).untopD 0
  have hq : R.time n ω = q := by
    cases he : R.time n ω with
    | top => exact (hD.1 ω hw he).elim
    | coe a => unfold q; rw [he]; rfl
  have he := (signFlip_retained (Torus d m) R.Q R.rules q ω mask hm).1
  obtain ⟨hin,ht⟩ := (he _ (hD.2 q)).mp ⟨hw,hq⟩
  exact ⟨hin,Eq.trans ht hq.symm⟩

theorem observed_law {n : ℕ} {κ : Type} (e : κ → SignIndex (Torus d m))
    (he : Function.Injective e) (D : Set R.Ω) (hD : R.Recorded n D)
    (hu : ∀ ω ∈ D, ∀ a, e a ∉ R.seen n ω) : R.ProductOn D e := by
  have hmeas := R.recorded_measurable hD
  have hinv : ∀ mask ⊆ Set.range e, signFlip (Torus d m) (M := R.M) mask ⁻¹' D = D := by
    intro mask hmask
    have hforward : ∀ ω ∈ D, signFlip (Torus d m) mask ω ∈ D := by
      intro ω hw
      refine (R.stays hD ω hw mask (Set.disjoint_left.mpr ?_)).1
      intro z hz
      obtain ⟨a,rfl⟩ := hmask hz
      exact hu ω hw a
    ext ω
    constructor
    · intro h
      have hh := hforward _ h
      simpa only [signFlip_involutive (Torus d m) mask ω] using hh
    · exact hforward ω
  refine ⟨hmeas,hinv,fun A hA hinvA => ?_⟩
  apply map_restrict_signs_of_invariant (Torus d m) e he (D ∩ A) (hmeas.inter hA)
  intro mask h
  rw [Set.preimage_inter,hinv mask h,hinvA mask h]

theorem tail_injective (i : Torus d m) (j : ℕ) : Function.Injective (R.tailAt i j) := by
  intro k l h
  exact Nat.add_left_cancel (Prod.mk.inj (Sum.inl.inj h)).2

theorem transport_event {j : ℕ} (hj : R.P.n₀ < j) (hu : j ≤ m/2) (i : Torus d m) :
    R.ProductOn (R.nearPending j i) (R.tailAt i j) := by
  apply R.observed_law _ (R.tail_injective i j) _ (R.near_recorded j i)
  intro ω hw a
  exact R.untouched hj hu i ω hw.1 hw.2.1 _ (Nat.le_add_right _ a)

theorem exposure : R.Exposure := by
  refine ⟨R.rules,AndersonAC.S2.retained_mono _ _,R.local_rules,?_⟩
  intro j hj hu
  exact ⟨R.beginning hj hu,R.newly_seen hj hu,R.untouched hj hu,
    fun _ e he D hD hf => R.observed_law e he D hD hf,
    fun i => ⟨R.near_recorded j i,R.transport_event hj hu i⟩⟩

end IV.Trace
