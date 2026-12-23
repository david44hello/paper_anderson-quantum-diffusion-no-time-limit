-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H22Box_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
/- Appendix G, H2(2). Adapted from Yao Xu, anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. See reference notices. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw SignIndex querySigns ObeysQueryRules)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace IV.Trace
variable {d m : ℕ} (R : Trace d m)

/-- The two estimates refer to the actual run, not a reconstructed event with the same mass. -/
theorem rates_of_stats {Ch c : ℝ} (hc : 0 < c)
    (hready : Ready22 d m R.P.n₀ Ch c)
    (h : StatsOn22 R.P.n₀ Ch c R.M R.ops R.init) :
    R.Trials c ∧ R.Pending (historyExponent d c) := by
  obtain ⟨⟨hQ,ht,hb⟩,hs⟩ := h
  constructor
  · refine ⟨hQ,ht,fun a => ?_⟩
    have ht' := hb (slotIndex a)
    rw [slotScaleOf_slotIndex] at ht'
    exact ht'
  · intro j hj hu i
    obtain ⟨hm,hp⟩ := hs hc hready j hj.le hu i
    refine ⟨hm,?_⟩
    have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
    rw [ENNReal.toReal_ofReal (by unfold birthBound; positivity)] at ht'
    exact ht'

/-- This choice of Ch dominates the marking constants in the existing construction. -/
def historySize (d : ℕ) (K : ℝ) := (4:ℝ)^6*K + (4:ℝ)^(nu d) + 1

omit [AndersonAC.S78.Ratio] in
theorem one_le_historySize {K : ℝ} (hK : 1 ≤ K) : 1 ≤ historySize d K := by
  unfold historySize
  have : 0 ≤ (4:ℝ)^(nu d) := by positivity
  linarith

theorem rates {n₀ : ℕ} {u E Cr cp cg c K : ℝ} (hd : 3 ≤ d) (hc : 0 < c)
    (hK : 1 ≤ K) (hu : u ∈ Set.Ioc (1/4:ℝ) 1)
    (hready : Ready22 d m n₀ (historySize d K) c)
    (P : TilePlan d m) (hn : P.n₀ = n₀) (hpu : P.u = u)
    (hfacts : ∀ j, StageCoverFacts K ((4:ℝ)^6 * K) P.u P.n₀ j (P.cover j))
    (B : BoxInvariant d m n₀ u E Cr cp cg c P) (ρ : ℂ)
    (hr : B.rec₀ = IV.start P E ρ) (ht : B.ts₀ = initScratch B.rec₀)
    (hb : B.cl₀ = clearInitScratch 0 P.u (site₀ d m) B.rec₀) :
    (Trace.mk P E ρ).Trials c ∧ (Trace.mk P E ρ).Pending (historyExponent d c) := by
  have h₁ : (4:ℝ)^6 * K ≤ historySize d K := by
    unfold historySize
    have : 0 ≤ (4:ℝ)^(nu d) := by positivity
    linarith
  have h₂ : u ^ (-nu d) + 1 ≤ historySize d K := by
    unfold historySize
    linarith [upow_le_four_pow (d := d) u hu.1]
  have H := stats22_box hd (historySize d K) P hn hpu hu.1 hu.2 K hfacts h₁ h₂
    (one_le_historySize hK) tileMarkingStatement_proof tileQueryStatement_proof
    tilePatternStatement_proof tileAbortStatement_proof tileHaltPatternStatement_proof
    (fun j y => clearingBlock_measurable n₀ j u y)
    (clearingFailGuarded_proof d m) (clearingCoreRadius_proof d m)
    (clearingEligibleIntro_proof d m) B
  rw [ht,hb,hr] at H
  rw [← hn] at hready
  exact (Trace.mk P E ρ).rates_of_stats hc hready H

end IV.Trace
