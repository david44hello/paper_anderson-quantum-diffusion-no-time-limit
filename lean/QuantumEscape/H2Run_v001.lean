-- This file was changed from its original, see THIRD_PARTY.md.
module
public import AndersonAC.AgentS78.Construction.RunLaw
@[expose] public section
/- Derived from Yao Xu, anderson-ac-lean4 27247591f6ccabad193e530c2babcffe4fc7fd96,
Apache-2.0. Retain probabilities and the concrete completion event before erasing witnesses. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
namespace AndersonAC.AgentS78
open AndersonAC.S78
open AndersonAC.S2 (RandomSources Query sourcesLaw querySigns SignIndex)

/-- Extract Xu's local hfail, before either relaxation. -/
theorem iv_run_bound (d : ℕ) (hd : 3 ≤ d) (Ch c Clate : ℝ)
    (hCh : 1 ≤ Ch) (hc : 0 < c) (hClate : 0 ≤ Clate) :
    ∃ q : ℝ, 0 < q ∧ ∃ N : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ (n₀ m : ℕ), N ≤ n₀ → n₀ + 1 ≤ m →
    ∀ (u E Cr cp cg : ℝ) (Ω : Type) [MeasurableSpace Ω]
      (R : RunLaw d m n₀ u E Cr cp cg Ch c Clate Ω),
      R.μ R.successᶜ ≤ ENNReal.ofReal (abortBound d m q Clate) := by
  obtain ⟨Np, hNp⟩ := pending_site_bound d hd c Ch hc hCh
  set q := min (historyExponent d c) c
  have hq : 0 < q := lt_min (historyExponent_pos d hd c hc) hc
  refine ⟨q, hq, Np, ?_⟩
  intro _ n₀ m hNp' hm u E Cr cp cg Ω _ R
  have := R.prob
  set J := m / 2 with hJ
  have hJs : clearingScheduled J m := le_rfl
  -- pending sites at the cutoff
  have hsite : ∀ x, R.μ (R.history.pending J x) ≤ ENNReal.ofReal (birthBound q J) := by
    intro x
    by_cases hJn : n₀ ≤ J
    swap
    · rw [pending_early R.history (by omega) x]
      simp
    refine le_trans (hNp m n₀ Ω R.μ R.history hNp' R.history_C R.pending_measurable
      R.birth_measurable R.birth_joint J x hJn hJs) ?_
    exact ENNReal.ofReal_le_ofReal (birthBound_anti_exponent (min_le_left _ _) J)
  have hpend := cutoff_probability_bound R.μ d m J (fun x => R.history.pending J x) q hsite
  have hlate := late_failure_bound R.μ R.late R.lateEvent (birthBound q J)
    (fun n hn => le_trans (R.late_prob n hn)
      (ENNReal.ofReal_le_ofReal (birthBound_anti_exponent (min_le_right _ _) J)))
  have hBq : 0 ≤ birthBound q J := by unfold birthBound; positivity
  have hfail : R.μ R.successᶜ ≤ ENNReal.ofReal (abortBound d m q Clate) := by
    calc R.μ R.successᶜ
        ≤ R.μ ((⋃ x, R.history.pending J x) ∪ (⋃ n ∈ R.late, R.lateEvent n) ∪
            R.exceptional) := measure_mono R.failure_cover
      _ ≤ R.μ ((⋃ x, R.history.pending J x) ∪ (⋃ n ∈ R.late, R.lateEvent n)) +
            R.μ R.exceptional := measure_union_le _ _
      _ = R.μ ((⋃ x, R.history.pending J x) ∪ (⋃ n ∈ R.late, R.lateEvent n)) := by
          rw [R.exceptional_null, add_zero]
      _ ≤ R.μ (⋃ x, R.history.pending J x) + R.μ (⋃ n ∈ R.late, R.lateEvent n) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (20 * d * m) * birthBound q J) +
            ENNReal.ofReal ((R.late.card : ℝ) * birthBound q J) := add_le_add hpend hlate
      _ = ENNReal.ofReal ((4 : ℝ) ^ (20 * d * m) * birthBound q J +
            (R.late.card : ℝ) * birthBound q J) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (abortBound d m q Clate) := by
          apply ENNReal.ofReal_le_ofReal
          exact run_failure_le_abortBound d m q Clate hq.le hClate _ _ le_rfl
            (mul_le_mul_of_nonneg_right R.late_card hBq)
  exact hfail

end AndersonAC.AgentS78
