-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H21Digits_v001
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
/-- All preamble blocks are identities. Check the first sweep on the actual schedule. -/
theorem preamble (n : ℕ) (hl : n ≤ first d m (R.P.n₀+1))
    (ω : R.Ω) (hn : R.time n ω ≠ ⊤) : R.pre n ω = R.init := by
  induction n with
  | zero =>
    exact BlocksProof.blockPrestate_eq R.M R.ops R.init R.ord R.aux
      (BlocksProof.entered_zero R.M R.ops R.init R.ord R.aux ω)
  | succ n ih =>
    have h : decodeJ d m n < R.P.n₀+1 := by
      have hs := siteCount_pos d m
      unfold decodeJ
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      unfold first stageStartIdx at hl
      exact (show n < 4*(R.P.n₀+1)*siteCount d m from hl).trans_eq (by ring)
    have he : R.ops n = simpleBlock (R.ts,R.cs) id := by
      change runOp R.P R.ts R.cs R.clear (decodeJ d m n) (decodeK d m n) (decodeY d m n) = _
      rw [runOp,ite_eq_right (by omega)]
    obtain ⟨k,hk,_,hp⟩ := R.step hn
    have hk0 : k = 0 := by
      by_contra hc
      have hf := hk 0 (Nat.pos_of_ne_zero hc)
      rw [he] at hf
      cases hf
    rw [hp,he,hk0]
    exact ih (by omega) (R.prior (Nat.le_succ _) hn)

theorem starts (ω : R.Ω) (hn : R.time (first d m (R.P.n₀+1)) ω ≠ ⊤) :
    ∀ i, ω ∈ R.began (R.P.n₀+1) i := by
  intro i
  refine ⟨hn,?_⟩
  dsimp only
  rw [R.preamble _ le_rfl ω hn]
  exact ⟨rfl,Finset.mem_univ _,Finset.notMem_empty _⟩

/-- Tail flips at i leave every other true potential unchanged. -/
theorem outside (i : Torus d m) (j : ℕ) (mask : Set (SignIndex (Torus d m)))
    (hm : mask ⊆ Set.range (R.tailAt i j)) (ω : R.Ω) (y : Torus d m) (hy : y ≠ i) :
    trueConfig (signFlip (Torus d m) mask ω) y = trueConfig ω y := by
  have he : trueDigits (signFlip (Torus d m) mask ω) y = trueDigits ω y := by
    funext k
    have hn : Sum.inl (y,k) ∉ mask := by
      intro h
      obtain ⟨a,ha⟩ := hm h
      exact hy (Prod.mk.inj (Sum.inl.inj ha)).1.symm
    simp [trueDigits,signFlip,AndersonAC.SolS2.flipSigns,hn]
  simp only [trueConfig,he]

/-- Negative control. Selection by a future digit violates the flip test. -/
theorem selected (i : Torus d m) (j : ℕ) :
    ¬ R.ProductOn {ω : R.Ω | ω.1 (R.tailAt i j 0) = true} (R.tailAt i j) := by
  intro hp
  let z := R.tailAt i j 0
  let ω : R.Ω := (fun _ => true,fun _ => 1)
  let D : Set R.Ω := {w | w.1 z = true}
  have he : signFlip (Torus d m) (M := R.M) {z} ⁻¹' D = D :=
    hp.2.1 {z} (Set.singleton_subset_iff.mpr ⟨0,rfl⟩)
  have hw : ω ∈ signFlip (Torus d m) {z} ⁻¹' D := by rw [he];exact rfl
  simp [D,ω,signFlip,AndersonAC.SolS2.flipSigns] at hw

end IV.Trace
