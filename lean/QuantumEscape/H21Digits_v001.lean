-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H21Exact_v001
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
open AndersonAC.S2 (binaryPrefix signValue)
open AndersonAC.SolS2 (flipSigns signFlip_measurable signFlip_law)

/-- A stronger meaning of "used", tested separately from the original target.
The set of actual true queries at this site is exactly the initial segment. -/
def Used : Prop := ∀ᵐ ω ∂R.μ, ∀ j, R.P.n₀ < j → j ≤ m / 2 →
    ∀ i, ω ∈ R.began j i →
      (R.pre (first d m j) ω).installed i =
        binaryPrefix (OAI.Anderson.scaleCoupling R.P.n₀ R.P.u)
          (j - 1 - R.P.n₀) (trueDigits ω i) ∧
      ∀ k, Sum.inl (i,k) ∈ R.seen (first d m j) ω ↔ k < j - 1 - R.P.n₀

/-- Changing a single digit inside a finite prefix changes its value. -/
theorem changes (ω : R.Ω) (i : Torus d m) {h k : ℕ} (hk : k < h)
    {l : ℝ} (hl : 0 < l) :
    binaryPrefix l h (trueDigits (signFlip (Torus d m) {Sum.inl (i,k)} ω) i) ≠
      binaryPrefix l h (trueDigits ω i) := by
  let f := fun t => l / (2:ℝ)^(t+1) * signValue
    (trueDigits (signFlip (Torus d m) {Sum.inl (i,k)} ω) i t)
  let g := fun t => l / (2:ℝ)^(t+1) * signValue (trueDigits ω i t)
  have he : ∑ t ∈ (Finset.range h).erase k, f t = ∑ t ∈ (Finset.range h).erase k, g t := by
    refine Finset.sum_congr rfl ?_
    intro t ht
    have ht' := (Finset.mem_erase.mp ht).1
    simp [f,g,trueDigits,signFlip,flipSigns,ht']
  have hm := Finset.mem_range.mpr hk
  change ∑ t ∈ Finset.range h, f t ≠ ∑ t ∈ Finset.range h, g t
  rw [← Finset.sum_erase_add _ f hm,← Finset.sum_erase_add _ g hm,he]
  intro eq
  have hmul := add_left_cancel eq
  have hs := mul_left_cancel₀ (by positivity : l / (2:ℝ)^(k+1) ≠ 0) hmul
  simp [trueDigits,signFlip,flipSigns,signValue] at hs
  cases hb : ω.1 (Sum.inl (i,k)) <;> norm_num [hb] at hs

theorem value_recorded (j : ℕ) (i : Torus d m) (v : ℝ) :
    R.Recorded (first d m j) {ω | ω ∈ R.began j i ∧
        (R.pre (first d m j) ω).installed i = v} := by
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
  have hv : Measurable (fun x : RunRecord d m => (RunRecord.code x).2.2.2.1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (RunRecord.measurable_code d m))))))
  have hB := hh.inter (hp (first d m j) (hv (measurableSet_singleton v)))
  exact ⟨fun _ h => h.1.1, fun q => ((hτ _).measurableSet_inter_eq_iff _ q).mp
    (hB.inter ((hτ _).measurableSet_eq' q))⟩

def Correct (ω : R.Ω) : Prop :=
  ∀ n, R.time n ω ≠ ⊤ → R.pre n ω ∈ TrueValues R.P.n₀ R.P.u ω

theorem used_of_correct (hu : 0 < R.P.u) (h : ∀ᵐ ω ∂R.μ, R.Correct ω) :
    R.Used := by
  have hf : ∀ᵐ ω ∂R.μ, ∀ (i : Torus d m) (k : ℕ),
      R.Correct (signFlip (Torus d m) {Sum.inl (i,k)} ω) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
    have hp : MeasurePreserving (signFlip (Torus d m) {Sum.inl (i,k)}) R.μ R.μ :=
      ⟨signFlip_measurable _ _,signFlip_law _ _⟩
    exact hp.quasiMeasurePreserving.ae h
  filter_upwards [h,hf] with ω hω hflip j hj hjm i hb
  have installed (w : R.Ω) (hc : R.Correct w) (hw : w ∈ R.began j i) :
      (R.pre (first d m j) w).installed i =
      binaryPrefix (OAI.Anderson.scaleCoupling R.P.n₀ R.P.u)
        (j - 1 - R.P.n₀) (trueDigits w i) := by
    have hl : first d m j ≤ finalStart d m := by
      rw [finalStart_eq]; unfold first stageStartIdx
      rw [show (m + 1) * (4 * siteCount d m) = (4 * (m + 1)) * siteCount d m by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have ht := (R.basics _ w hw.1 hw.2.1).1 hl i hw.2.2.1
    have hv := (hc _ hw.1 hw.2.1).2 i hw.2.2.2 ht
    rw [(R.beginning hj hjm i w hw).1] at hv
    exact hv
  have hv := installed _ hω hb
  refine ⟨hv, fun k => ⟨fun hs => lt_of_not_ge fun hk =>
    (R.beginning hj hjm i ω hb).2 k hk hs, fun hk => ?_⟩⟩
  by_contra huq
  have he := R.value_recorded j i ((R.pre (first d m j) ω).installed i)
  have hw := (R.stays he ω ⟨hb,rfl⟩ {Sum.inl (i,k)}
    (Set.disjoint_singleton_left.mpr huq)).1
  have hl : 0 < OAI.Anderson.scaleCoupling R.P.n₀ R.P.u := by
    unfold OAI.Anderson.scaleCoupling; positivity
  exact R.changes ω i hk hl ((installed _ (hflip i k) hw.1).symm.trans (hw.2.trans hv))

theorem used {n₀ : ℕ} {u E Cr cp cg c : ℝ} (P : TilePlan d m)
    (hn : P.n₀ = n₀) (hu : P.u = u) (hpos : 0 < u)
    (B : BoxInvariant d m n₀ u E Cr cp cg c P) (ρ : ℂ)
    (hr : B.rec₀ = IV.start P E ρ) (ht : B.ts₀ = initScratch B.rec₀)
    (hb : B.cl₀ = clearInitScratch 0 P.u (site₀ d m) B.rec₀) :
    (Trace.mk P E ρ).Used := by
  subst hn hu
  apply used_of_correct _ hpos
  have horders := runOps_orders P B.ts₀ B.cl₀ (clrOf P.n₀ P.u)
    (fun j y M S => clearingBlock_orders P.n₀ j P.u y M S)
  have haux := runOps_aux P B.ts₀ B.cl₀ (clrOf P.n₀ P.u) (tileOrderSize P)
    (fun j y S => clearingBlock_aux P.n₀ j P.u y _ S)
  have htv : ∀ᵐ ω ∂sourcesLaw (Torus d m) (tileOrderSize P), ∀ n,
      blockStart (tileOrderSize P) (scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u)))
        B.rec₀ n ω ≠ ⊤ →
      blockPrestate (tileOrderSize P) (scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u)))
        B.rec₀ n ω ∈ TrueValues P.n₀ P.u ω := by
    filter_upwards [ae_notMem_exceptionalSet P.n₀ hpos E (tileOrderSize P)] with ω hexc n hn
    exact (blockPrestate_mem_joint (tileOrderSize P)
      (scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u))) B.rec₀
      (scheduleSets (runOrderSet P)) (scheduleSets (runAuxSet P)) (runOrderSet_disjoint P)
      horders haux ω B.Inv (TrueValues P.n₀ P.u ω)
      (fun n x k hx hi hk hh => B.hInv n x k ω hexc hx hi hk hh)
      (fun n x k hx hi hk hh => B.hTV n x k ω hexc hx hi hk hh) B.hInv0 (B.hTV0 ω) n hn).2
  rw [ht,hb,hr] at htv
  exact htv
end IV.Trace
