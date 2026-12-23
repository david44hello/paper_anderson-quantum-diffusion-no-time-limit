-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H22Schedule_v001
@[expose] public section
/- Appendix G, H2(2). Adapted from Yao Xu, anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. See reference notices. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw SignIndex querySigns ObeysQueryRules)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace AndersonAC.AgentS78
open AndersonAC.S2 (Query)
variable {d m : ℕ}
theorem stats22_box [AndersonAC.S78.Ratio] {n₀ : ℕ} {u E Cr cp cg c : ℝ} (hd : 3 ≤ d) (Ch : ℝ) (P : TilePlan d m)
    (hn₀ : P.n₀ = n₀) (hu : P.u = u) (hu4 : 1 / 4 < u) (hu1 : u ≤ 1)
    (C : ℝ) (hfacts : ∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j))
    (hCh1 : (4 : ℝ) ^ 6 * C ≤ Ch) (hCh2 : u ^ (-nu d) + 1 ≤ Ch) (hCh : 1 ≤ Ch)
    (htmark : TileMarkingStatement) (htquery : TileQueryStatement)
    (htpat : TilePatternStatement) (htabort : TileAbortStatement)
    (hthalt : TileHaltPatternStatement)
    (hcmeas : ∀ j y, (clearingBlock (d := d) (m := m) n₀ j u y).IsMeasurable)
    (hfailG : ClearingFailGuarded d m) (hrad : ClearingCoreRadius d m)
    (helig : ClearingEligibleIntro d m)
    (B : BoxInvariant d m n₀ u E Cr cp cg c P) :
    StatsOn22 P.n₀ Ch c (tileOrderSize P)
      (scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u))) B.rec₀ := by
  subst hn₀ hu
  have hu0 : 0 < P.u := by linarith
  have hR : ∀ j, 0 ≤ stageScale P.u j m ^ (-nu d) * separationRadius j := by
    intro j
    have : 0 < stageScale P.u j m := by unfold stageScale; positivity
    unfold separationRadius; positivity
  refine stats22_data (n₀ := P.n₀) (u := P.u) (E := E) (Cr := Cr) (cp := cp) (cg := cg) hd {
    P := P
    hu := hu0
    ClSc := ClearScratch d m
    ts₀ := B.ts₀
    cl₀ := B.cl₀
    clr := clrOf P.n₀ P.u
    clrPat := fun j y => clearingPattern (d := d) (m := m) P.n₀ j P.u y
    rec₀ := B.rec₀
    hpend₀ := B.hpend₀
    hrec₀ := B.hrec₀
    htmark := htmark
    htquery := htquery
    htpat := htpat
    htabort := htabort
    hdiam := fun j T y hy => ((hfacts j).diam T y hy).trans (mul_le_mul_of_nonneg_right hCh1
      (by positivity))
    hcmeas := hcmeas
    hcorders := fun j y M S => clearingBlock_orders P.n₀ j P.u y M S
    hcaux := fun j y M S => clearingBlock_aux P.n₀ j P.u y M S
    hcpatm := fun j y => clearingPattern_measurable P.n₀ j P.u y
    hclocal := fun j y x => clearingBlock_fail_local P.n₀ j P.u y _ x
    hcmark := fun j y x s hs hh => clr_mark P.n₀ j P.u y
      (clrGuarded_of_fail P.n₀ j P.u y (fun rc sc p h => hfailG j P.u rc sc p h))
      (stageScale P.u j m ^ (-nu d) * separationRadius j) Ch
      (fun x' v hv => hrad j P.u y x' v hv) (clear_mark_radius P.u hu0 j Ch hCh2) x s hs hh
    hcabort := fun j y x s hs _ hab => clr_abort P.n₀ j P.u y x s hs hab
    hcquery := fun j y x k ω hk hh => clr_query P.n₀ j P.u y _ x k ω hk hh
    hcpat := fun j y x => clr_pat P.n₀ j P.u y x
    Inv := B.Inv
    hInv0 := B.hInv0
    hInv := B.hInv
    hTV0 := B.hTV0
    hTV := B.hTV
    hbound := B.hbound
    hfinal := B.hfinal
    hthalt := hthalt
    Kc := clearingHaltBound d m P.u
    hchalt := fun j y x k ω hk => clr_halts P.n₀ j P.u y _ x k ω hk
    ε := B.ε
    hε0 := B.hε0
    hε := B.hε
    hhalt := B.hhalt
    hCh := hCh
    huI := ⟨hu0, hu1⟩
    hccomp := fun j y x s hs _ => clr_comp P.n₀ j P.u y x s hs
    hcrelabel := ?_
    hckeep := fun j z x s hs hh => clr_keep P.n₀ j P.u z
      (clrGuarded_of_fail P.n₀ j P.u z (fun rc sc p h => hfailG j P.u rc sc p h)) x s hs hh
    hn₀ := rfl
    hu' := rfl }
  intro j z x s hs hh hab hsch ⟨R, hcomp⟩ Bc hBc hzB hmin hcard
  have hBc' := hBc
  rw [hcomp] at hBc'
  obtain ⟨hz, hBeq⟩ := eq_snapComp_of_mem R (separationRadius j) Bc hBc' z hzB
  have hsep : 0 ≤ separationRadius j := by unfold separationRadius; positivity
  have hradB : ∀ v ∈ Bc, physicalDistance d m v z ≤
      stageScale P.u j m ^ (-nu d) * separationRadius j := by
    rw [hBeq]
    exact snapComp_radius_real R (separationRadius j) hsep z hz _ (hBeq ▸ hcard)
  have hel := helig j P.u z Bc hzB hmin hcard hradB
  exact clr_relabel_of_core P.n₀ j P.u z x s hs hh hab hsch hzB
    (theCore_snapshot j P.u z x R (separationRadius j) hcomp hBc hel)

end AndersonAC.AgentS78
