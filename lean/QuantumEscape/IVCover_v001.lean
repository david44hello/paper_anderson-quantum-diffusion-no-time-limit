-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVLoss_v001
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

/-- Without a clearing stage (`⌊m/2⌋ ≤ n₀`) no site becomes terminal. -/
theorem no_loss (hj : m/2 ≤ R.P.n₀) (hn : R.P.n₀ ≤ m) (ω : R.Ω)
    (ht : R.time (first d m (m+2)) ω ≠ ⊤) (i : Torus d m) :
    i ∈ (R.outcome ω).endpoint.active := by
  have hr : R.time (first d m (R.P.n₀+1)) ω ≠ ⊤ :=
    R.prior (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) ht
  unfold outcome
  rw [R.cutoff (first d m (m+2)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) ω ht,
    ← R.cutoff (first d m (R.P.n₀+1)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) ω hr]
  exact (R.starts ω hr i).2.2.1

/-- Every lost site was near a pending site at a clearing stage. For every `m ≥ n₀`. -/
theorem first_loss (hd : 3 ≤ d) (hn : R.P.n₀ ≤ m) (ω : R.Ω)
    (ht : R.time (first d m (m+2)) ω ≠ ⊤) (i : Torus d m)
    (hi : i ∉ (R.outcome ω).endpoint.active) :
    ∃ j ∈ Finset.Ioc R.P.n₀ (m/2), ω ∈ R.nearPending j i := by
  classical
  have hj : R.P.n₀ + 1 ≤ m/2 := by
    by_contra hsmall
    exact hi (R.no_loss (by omega) hn ω ht i)
  by_contra! h
  have hr (k : ℕ) (hk : k ≤ m/2+1) : R.time (first d m k) ω ≠ ⊤ := by
    apply R.prior _ ht
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have go (j : ℕ) (h1 : R.P.n₀+1 ≤ j) (h2 : j ≤ m/2+1) :
      i ∈ (R.pre (first d m j) ω).endpoint.active ∧ i ∉ (R.pre (first d m j) ω).pending := by
    induction j,h1 using Nat.le_induction with
    | base => exact (R.starts ω (hr _ h2) i).2.2
    | succ j h1 ih =>
      have hcut : first d m j ≤ cutoffIndex d m := by
        unfold first stageStartIdx cutoffIndex opIndex
        have hj' : j ≤ m / 2 := by omega
        exact le_trans (Nat.mul_le_mul_right _ (show 4*j ≤ 4*(m/2)+3 by omega)) (Nat.le_add_right ..)
      have ha := not_aborted_before_cutoff R.P R.ts R.cs R.clear R.M R.init rfl
        R.ord R.aux R.disj R.orders R.auxes tileAbortStatement_proof
        (fun k z x s hs _ => clr_abort R.P.n₀ k R.P.u z x s hs) ω _ hcut (hr j (by omega))
      have hb : ω ∈ R.began j i := ⟨hr _ (by omega),ha,ih (by omega)⟩
      exact R.preserves hd h1 (by omega) hb (h j (Finset.mem_Ioc.mpr ⟨h1,by omega⟩))
        (afterSnapshotIdx_le j) le_rfl (hr _ h2)
  apply hi
  unfold outcome
  rw [R.cutoff (first d m (m+2)) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) ω ht]
  exact (go _ (by omega) le_rfl).1
end IV.Trace
