-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H2Schedule_v001
public import AndersonAC.AgentS78.Construction.BoxAssembly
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

variable {d m : ℕ}
def iv_physical [AndersonAC.S78.Ratio] {n₀ : ℕ} {u E Cr cp cg c : ℝ} (P : TilePlan d m)
    (B : BoxInvariant d m n₀ u E Cr cp cg c P) :
    Set (RandomSources (Torus d m) (tileOrderSize P)) :=
  iv_complete (tileOrderSize P) (scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf n₀ u))) B.rec₀

/-- A plan and invariant exist. All invariant witnesses at these fixed constants satisfy
    the estimate, including those supplied by the original construction. -/
def IVFamily (d : ℕ) (e₂ : ℝ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ ∃ C Cr cp cg c : ℝ, 1 ≤ C ∧ 0 < cp ∧ 0 < cg ∧ 0 < c ∧ ∃ N : ℕ,
    ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
    ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ →
    (∃ P : TilePlan d m, P.n₀ = n₀ ∧ P.u = u ∧
       ∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) ∧
    ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
    (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
    Nonempty (BoxInvariant d m n₀ u E Cr cp cg c P) ∧
    ∀ B : BoxInvariant d m n₀ u E Cr cp cg c P, MeasurableSet (iv_physical P B) ∧
      sourcesLaw (Torus d m) (tileOrderSize P) (iv_physical P B)ᶜ ≤
        ENNReal.ofReal (abortBound d m q 1)
theorem iv_box_data [AndersonAC.S78.Ratio] {n₀ : ℕ} {u E Cr cp cg c : ℝ} (Ch : ℝ) (P : TilePlan d m)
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
    ∃ D : RunOpsInputs d m n₀ u E Cr cp cg Ch c,
      sourcesLaw (Torus d m) (tileOrderSize P) (iv_physical P B)ᶜ =
        sourcesLaw (Torus d m) (tileOrderSize D.P) (iv_success D)ᶜ ∧
      (MeasurableSet (iv_success D) → MeasurableSet (iv_physical P B)) := by
  subst hn₀ hu
  have hu0 : 0 < P.u := by linarith
  have hR : ∀ j, 0 ≤ stageScale P.u j m ^ (-nu d) * separationRadius j := by
    intro j
    have : 0 < stageScale P.u j m := by unfold stageScale; positivity
    unfold separationRadius; positivity
  refine ⟨{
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
    hu' := rfl }, rfl, id⟩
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

theorem iv_of_boxInvariants (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (htmark : TileMarkingStatement) (htquery : TileQueryStatement)
    (htpat : TilePatternStatement) (htabort : TileAbortStatement)
    (hthalt : TileHaltPatternStatement)
    (hcmeas : ∀ [AndersonAC.S78.Ratio], ∀ (m n₀ j : ℕ) (u : ℝ) (y : Torus d m),
      (clearingBlock (d := d) (m := m) n₀ j u y).IsMeasurable)
    (hfailG : ∀ [AndersonAC.S78.Ratio], ∀ m, ClearingFailGuarded d m) (hrad : ∀ [AndersonAC.S78.Ratio], ∀ m, ClearingCoreRadius d m)
    (helig : ∀ [AndersonAC.S78.Ratio], ∀ m, ClearingEligibleIntro d m)
    (hbox : ∀ C : ℝ, 1 ≤ C → ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      Nonempty (BoxInvariant d m n₀ u E Cr cp cg c P)) :
    IVFamily d e₂ := by
  obtain ⟨C, hC, hplan⟩ := tilePlan_exists d
  obtain ⟨Cr, cp, cg, c, hcp, hcg, hc, N₀, hN⟩ := hbox C hC
  set Ch : ℝ := (4 : ℝ) ^ 6 * C + (4 : ℝ) ^ (nu d) + 1 with hChdef
  have h4ν : 0 ≤ (4 : ℝ) ^ (nu d) := by positivity
  have hCh : 1 ≤ Ch := by
    have : 0 ≤ (4 : ℝ) ^ 6 * C := by positivity
    linarith
  obtain ⟨q,hq,Np,hNp⟩ := iv_scheduled_bound d hd Ch c hCh hc
  refine ⟨q,hq,C,Cr,cp,cg,c,hC,hcp,hcg,hc,max (max N₀ 1) Np,?_⟩
  intro _ n₀ m hn h2 u hu E hE
  have h1 := le_of_max_le_left hn
  constructor
  · exact hplan m n₀ u (by omega) (by omega) hu.1 hu.2
  intro P hPn hPu hfacts
  refine ⟨hN n₀ m (le_of_max_le_left h1) h2 u hu E hE P hPn hPu hfacts, ?_⟩
  intro B
  obtain ⟨D,heq,hmeas⟩ := iv_box_data Ch P hPn hPu hu.1 hu.2 C hfacts (by linarith)
    (by have := upow_le_four_pow (d := d) u hu.1; have : 0 ≤ (4 : ℝ) ^ 6 * C := by positivity
        linarith) hCh
    htmark htquery htpat htabort hthalt (fun j y => hcmeas m n₀ j u y) (hfailG m) (hrad m)
    (helig m) B
  obtain ⟨hM,hp⟩ := hNp n₀ m (le_of_max_le_right hn) h2 u E Cr cp cg D
  exact ⟨hmeas hM, heq.le.trans hp⟩

end AndersonAC.AgentS78
