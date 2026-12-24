-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVCover_v001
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

def zone (K : ℝ) (j : ℕ) (i : Torus d m) :=
  Finset.univ.filter fun y : Torus d m =>
    physicalDistance d m i y ≤ (1 + historySize d K) * 4^(10*j)

def hazard (j : ℕ) (y : Torus d m) : Set R.Ω :=
  R.pendingEnd (j-1) y ∪ R.failed (slotIndex ⟨j,.tile,y⟩)

theorem locate (hd : 3 ≤ d) {K : ℝ} (hK : 1 ≤ K) (hu : 1/4 < R.P.u)
    (hf : ∀ j, StageCoverFacts K ((4:ℝ)^6*K) R.P.u R.P.n₀ j (R.P.cover j))
    (i : Torus d m) {j : ℕ} (hj : R.P.n₀ < j) :
    R.nearPending j i ⊆ ⋃ y ∈ zone K j i, R.hazard j y := by
  let Ch := historySize d K
  have h₁ : (4:ℝ)^6 * K ≤ Ch := by
    unfold Ch historySize
    have : 0 ≤ (4:ℝ)^(nu d) := by positivity
    linarith
  have hc : 0 ≤ Ch := zero_le_one.trans (one_le_historySize hK)
  have h₂ : R.P.u ^ (-nu d) + 1 ≤ Ch := by
    unfold Ch historySize
    linarith [upow_le_four_pow (d := d) R.P.u hu]
  have hu0 : 0 < R.P.u := by linarith
  have hb := runOps_mark R.P R.ts R.cs R.clear Ch tileMarkingStatement_proof
    (fun k T y hy => ((hf k).diam T y hy).trans (mul_le_mul_of_nonneg_right h₁ (by positivity)))
    (fun k y x s hs hh => clr_mark R.P.n₀ k R.P.u y
      (clrGuarded_of_fail R.P.n₀ k R.P.u y (fun rc sc p h =>
        clearingFailGuarded_proof d m k R.P.u rc sc p h))
      (stageScale R.P.u k m ^ (-nu d) * separationRadius k) Ch
      (fun x' v hv => clearingCoreRadius_proof d m k R.P.u y x' v hv)
      (clear_mark_radius R.P.u hu0 k Ch h₂) x s hs hh)
  rintro ω ⟨hi,ht,x,hp,hx⟩
  have hr := marking_along_run R.M R.ops R.init R.ord R.aux R.disj R.orders R.auxes
    (fun r => {y | y ∈ r.pending}) RunRecord.latest (opLabel d m)
    (fun n y => physicalDistance d m y (opLabel d m n).anchor ≤
      Ch * (4:ℝ)^((8+nu d)*((opLabel d m n).scale:ℝ)) ∧ slotIndex (opLabel d m n) = n)
    hb (first d m j) ω (snap d m j) (afterSnapshotIdx_ge j) ht x hp
  rcases hr with ⟨hx',_⟩ | ⟨n,hn,hn',_,ht',hfail,hy,hslot⟩
  · refine Set.mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩, Or.inl ?_⟩
    · exact hx.trans (le_mul_of_one_le_left (by positivity) (show 1 ≤ 1+Ch by linarith))
    · unfold pendingEnd
      rw [Nat.sub_add_cancel (show 1 ≤ j by omega)]
      exact ⟨hi.1,hx'⟩
  · let a := opLabel d m n
    obtain ⟨hj',hk⟩ := span j n hn hn'
    have he : a = ⟨j,.tile,a.anchor⟩ := by
      have hk' : decodeK d m n ≠ 2 := by omega
      unfold decodeK at hk'
      unfold a opLabel
      rw [if_neg hk']
      change n / (4 * siteCount d m) = j at hj'
      rw [hj']
    change physicalDistance d m x a.anchor ≤ Ch * (4:ℝ)^((8+nu d)*(a.scale:ℝ)) at hy
    have hz : a.scale = j := congrArg BirthLabel.scale he
    rw [hz] at hy
    refine Set.mem_iUnion₂.mpr ⟨a.anchor,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩, Or.inr ?_⟩
    · refine (AndersonAC.SolS78AnchorTail.physicalDistance_triangle d m i x a.anchor).trans ?_
      unfold Ch at *
      rw [add_mul,one_mul]
      exact add_le_add hx (hy.trans (mul_le_mul_of_nonneg_left (slow hd j) hc))
    · rw [← he]
      change ω ∈ R.failed (slotIndex (opLabel d m n))
      rw [hslot]
      exact ⟨hfail,ht'⟩
end IV.Trace
