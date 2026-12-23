-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Initial_v001
@[expose] public section
/- Derived from Yao Xu, anderson-ac-lean4 27247591f6ccabad193e530c2babcffe4fc7fd96,
Apache-2.0. Retain probabilities and the concrete completion event before erasing witnesses. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace AndersonAC.AgentS78
open AndersonAC.S78
open AndersonAC.S2 (RandomSources Query sourcesLaw querySigns SignIndex)

variable {d m : ℕ}

theorem forms_box_of_K [AndersonAC.S78.Ratio] {Φ : IV.Factors} {n₀ : ℕ} {u E Cr cp cg c C : ℝ} (P : TilePlan d m)
    (hn₀ : P.n₀ = n₀) (hu : P.u = u)
    (hTB : ∀ j, P.n₀ < j → j ≤ m + 1 → ∀ (T : Fin (P.cover j).cover.count),
      ∀ x ∈ TileGood C P j T, sourcesLaw (Torus d m) (tileOrderSize P)
        (localFirstFail (tileOrderSize P) (tileBlock P j T) x) ≤ ENNReal.ofReal (birthBound c j))
    (εT : ∀ j, (Fin (P.cover j).cover.count) → ℕ → ℝ)
    (hεT0 : ∀ j T k, 0 ≤ εT j T k) (hεT : ∀ j T, Tendsto (εT j T) atTop (𝓝 0))
    (hTH : ∀ j, P.n₀ < j → j ≤ m + 1 → ∀ (T : Fin (P.cover j).cover.count),
      ∀ x ∈ TileGood C P j T, ∀ k, sourcesLaw (Torus d m) (tileOrderSize P)
        (notHalted (tileOrderSize P) (tileBlock P j T) x k) ≤ ENNReal.ofReal (εT j T k))
    (B : BoxInvariantK d m n₀ u E Cr cp cg c C P) (hs : Carries Φ P E B.rec₀ B.ts₀ B.cl₀) :
    (∃ B : BoxInvariant d m n₀ u E Cr cp cg c P, Carries Φ P E B.rec₀ B.ts₀ B.cl₀) := by
  subst hn₀ hu
  -- first-failure bounds
  have hbound : ∀ n, ∀ x ∈ B.Inv n, sourcesLaw (Torus d m) (tileOrderSize P)
      (localFirstFail (tileOrderSize P)
        (scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u)) n) x) ≤
        ENNReal.ofReal (birthBound c (slotScaleOf d m n)) := by
    intro n x hx
    rw [← opIndex_decode (d := d) (m := m) n] at hx ⊢
    have hk := decodeK_lt (d := d) (m := m) n
    generalize decodeJ d m n = j at hx ⊢
    generalize decodeK d m n = k at hk hx ⊢
    generalize decodeY d m n = y at hx ⊢
    rw [scheduleBlocks_opIndex _ j k y hk, slotScaleOf_opIndex j k y hk]
    have hsimple : ∀ (f : RunRecord d m → RunRecord d m), sourcesLaw (Torus d m) (tileOrderSize P)
        (localFirstFail (tileOrderSize P) (simpleBlock (B.ts₀, B.cl₀) f) x) ≤
          ENNReal.ofReal (birthBound c j) := by
      intro f; rw [simpleBlock_localFirstFail]; simp
    unfold runOp
    by_cases h1 : P.n₀ < j ∧ j ≤ m + 1
    · rw [if_pos h1]
      by_cases hk0 : k = 0
      · subst hk0
        rw [if_pos rfl]
        cases hT : tileAt P j y with
        | none => exact hsimple id
        | some T =>
          rw [localFirstFail_embed (tileOrderSize P) (tileBlock P j T) (tileEmbed B.cl₀) tileProj
            (fun _ => rfl)]
          exact hTB j h1.1 h1.2 T x (B.hgoodT j y T h1.1 h1.2 hT x hx)
      rw [if_neg hk0]
      by_cases hk1 : k = 1
      · rw [if_pos hk1]; split_ifs <;> exact hsimple _
      rw [if_neg hk1]
      by_cases hk2 : k = 2
      · subst hk2
        rw [if_pos rfl]
        split_ifs with hjm
        · rw [localFirstFail_embed (tileOrderSize P) (clrOf (d := d) (m := m) P.n₀ P.u j y)
            (clearEmbed B.ts₀) clearProj (fun _ => rfl)]
          exact B.hboundC j y h1.1 hjm x hx
        · exact hsimple _
      rw [if_neg hk2]
      split_ifs <;> exact hsimple _
    · rw [if_neg h1]; exact hsimple _
  -- halting bounds
  have hhalt : ∀ n k, ∀ x ∈ B.Inv n, sourcesLaw (Torus d m) (tileOrderSize P)
      (notHalted (tileOrderSize P) (scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u)) n) x k) ≤
        ENNReal.ofReal (boxEps P P.u εT n k) := by
    intro n k x hx
    classical
    have hblock : scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u)) n =
        runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u) (decodeJ d m n) (decodeK d m n) (decodeY d m n) := rfl
    unfold boxEps
    by_cases h : ∃ T : Fin (P.cover (decodeJ d m n)).cover.count, P.n₀ < decodeJ d m n ∧
        decodeJ d m n ≤ m + 1 ∧ decodeK d m n = 0 ∧
        tileAt P (decodeJ d m n) (decodeY d m n) = some T
    · rw [dif_pos h]
      obtain ⟨h1, h2, hk0, hT⟩ := h.choose_spec
      have hn : opIndex d m (decodeJ d m n) 0 (decodeY d m n) = n := by
        rw [← hk0]; exact opIndex_decode n
      have heq : scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u)) n =
          runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u) (decodeJ d m n) 0 (decodeY d m n) := by
        rw [hblock, hk0]
      rw [heq, runOp_tile_notHalted P B.ts₀ B.cl₀ (clrOf P.n₀ P.u) _ _ _ h1 h2 hT]
      have hx' : x ∈ B.Inv (opIndex d m (decodeJ d m n) 0 (decodeY d m n)) := by
        rw [hn]; exact hx
      exact hTH _ h1 h2 _ x (B.hgoodT _ _ _ h1 h2 hT x hx') k
    · rw [dif_neg h]
      split_ifs with hk
      · rw [ENNReal.ofReal_one]; exact prob_le_one
      · have hempty : notHalted (tileOrderSize P)
            (scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u)) n) x k = ∅ := by
          rw [hblock]
          unfold runOp
          split_ifs with h1 h2 h3 h4 h5 h6 <;>
            first
            | exact notHalted_simple _ _ _ x k
            | (rw [notHalted_embed (tileOrderSize P) (clrOf (d := d) (m := m) P.n₀ P.u _ _)
                (clearEmbed B.ts₀) clearProj (fun _ => rfl)]
               ext ω
               simp only [Set.mem_empty_iff_false, iff_false]
               exact clr_halts P.n₀ _ P.u _ _ x k ω (by omega))
            | skip
          all_goals
            cases hT : tileAt P (decodeJ d m n) (decodeY d m n) with
            | none => exact notHalted_simple _ _ _ x k
            | some T => exact absurd ⟨T, h1.1, h1.2, h2, hT⟩ h
        rw [hempty]; simp
  -- the final record, along the actual run off the exceptional set (joint induction)
  have hfinal : ∀ ω : RandomSources (Torus d m) (tileOrderSize P),
      ω ∉ exceptionalSet (d := d) (m := m) P.n₀ P.u E (tileOrderSize P) →
      blockStart (tileOrderSize P) (scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u))) B.rec₀
        (stageStartIdx d m (m + 2)) ω ≠ ⊤ →
      (blockPrestate (tileOrderSize P) (scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u)))
        B.rec₀ (stageStartIdx d m (m + 2)) ω).aborted = false →
      ∃ (s : Endpoint (Torus d m)) (r : Torus d m → ℂ),
        IsDampedEndpoint s r (AndersonAC.S78.dampHeight m P.u) ∧
        TrueSchurIdentity P.n₀ P.u E (trueConfig ω) s ∧
        Fintype.card (Torus d m) ≤ 2 * s.active.card ∧
        (∀ i ∈ s.active, ‖r i‖ ≤ Cr ∧ cp ≤ (r i).im) ∧
        (∀ i ∈ s.active, ‖s.g i i - r i‖ ≤ cp - cg) := by
    intro ω hexc hst hab
    have hj := blockPrestate_mem_joint (tileOrderSize P)
      (scheduleBlocks (runOp P B.ts₀ B.cl₀ (clrOf P.n₀ P.u))) B.rec₀
      (scheduleSets (runOrderSet P)) (scheduleSets (runAuxSet P)) (runOrderSet_disjoint P)
      (runOps_orders P B.ts₀ B.cl₀ (clrOf P.n₀ P.u)
        (fun j y M S => clearingBlock_orders P.n₀ j P.u y M S))
      (runOps_aux P B.ts₀ B.cl₀ (clrOf P.n₀ P.u) (tileOrderSize P)
        (fun j y S => clearingBlock_aux P.n₀ j P.u y _ S)) ω B.Inv (TrueValues P.n₀ P.u ω)
      (fun n x k hx hi hk hh => B.hInv n x k ω hexc hx hi hk hh)
      (fun n x k hx hi hk hh => B.hTV n x k ω hexc hx hi hk hh) B.hInv0 (B.hTV0 ω) _ hst
    exact B.hfinal _ hj.1 hab ω hexc
      (installed_eq_true P.n₀ P.u ω _ hj.2 hab (B.hAT ω hst hab))
  refine ⟨{
    ts₀ := B.ts₀
    cl₀ := B.cl₀
    rec₀ := B.rec₀
    hpend₀ := B.hpend₀
    hrec₀ := B.hrec₀
    Inv := B.Inv
    hInv0 := B.hInv0
    hInv := B.hInv
    hTV0 := B.hTV0
    hTV := B.hTV
    hbound := hbound
    hfinal := hfinal
    ε := boxEps P P.u εT
    hε0 := ?_
    hε := ?_
    hhalt := hhalt },hs⟩
  · intro n k
    unfold boxEps
    split_ifs
    · exact hεT0 _ _ k
    · norm_num
    · norm_num
  · intro n
    unfold boxEps
    by_cases h : ∃ T : Fin (P.cover (decodeJ d m n)).cover.count, P.n₀ < decodeJ d m n ∧
        decodeJ d m n ≤ m + 1 ∧ decodeK d m n = 0 ∧
        tileAt P (decodeJ d m n) (decodeY d m n) = some T
    · simp only [dif_pos h]; exact hεT _ _
    · simp only [dif_neg h]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (clearingHaltBound d m P.u)] with k hk
      rw [if_neg (by omega)]


def FormFamily (d : ℕ) (e₂ : ℝ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ ∃ Φ : IV.Factors, ∃ C Cr cp cg c : ℝ, 1 ≤ C ∧ 0 < cp ∧ 0 < cg ∧ 0 < c ∧ ∃ N : ℕ,
    ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
    ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ →
    (∃ P : TilePlan d m, P.n₀ = n₀ ∧ P.u = u ∧
       ∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) ∧
    ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
    (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
    (∃ B : BoxInvariant d m n₀ u E Cr cp cg c P, Carries Φ P E B.rec₀ B.ts₀ B.cl₀) ∧
    ∀ B : BoxInvariant d m n₀ u E Cr cp cg c P, MeasurableSet (iv_physical P B) ∧
      sourcesLaw (Torus d m) (tileOrderSize P) (iv_physical P B)ᶜ ≤
        ENNReal.ofReal (abortBound d m q 1)
theorem forms_of_boxInvariants (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (htmark : TileMarkingStatement) (htquery : TileQueryStatement)
    (htpat : TilePatternStatement) (htabort : TileAbortStatement)
    (hthalt : TileHaltPatternStatement)
    (hcmeas : ∀ [AndersonAC.S78.Ratio], ∀ (m n₀ j : ℕ) (u : ℝ) (y : Torus d m),
      (clearingBlock (d := d) (m := m) n₀ j u y).IsMeasurable)
    (hfailG : ∀ [AndersonAC.S78.Ratio], ∀ m, ClearingFailGuarded d m) (hrad : ∀ [AndersonAC.S78.Ratio], ∀ m, ClearingCoreRadius d m)
    (helig : ∀ [AndersonAC.S78.Ratio], ∀ m, ClearingEligibleIntro d m)
    (hbox : ∀ C : ℝ, 1 ≤ C → ∃ Φ : IV.Factors, ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      (∃ B : BoxInvariant d m n₀ u E Cr cp cg c P, Carries Φ P E B.rec₀ B.ts₀ B.cl₀)) :
    FormFamily d e₂ := by
  obtain ⟨C, hC, hplan⟩ := tilePlan_exists d
  obtain ⟨Φ, Cr, cp, cg, c, hcp, hcg, hc, N₀, hN⟩ := hbox C hC
  set Ch : ℝ := (4 : ℝ) ^ 6 * C + (4 : ℝ) ^ (nu d) + 1 with hChdef
  have h4ν : 0 ≤ (4 : ℝ) ^ (nu d) := by positivity
  have hCh : 1 ≤ Ch := by
    have : 0 ≤ (4 : ℝ) ^ 6 * C := by positivity
    linarith
  obtain ⟨q,hq,Np,hNp⟩ := iv_scheduled_bound d hd Ch c hCh hc
  refine ⟨q,hq,Φ,C,Cr,cp,cg,c,hC,hcp,hcg,hc,max (max N₀ 1) Np,?_⟩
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


theorem forms_of_boxInvariantsK (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (htmark : TileMarkingStatement) (htquery : TileQueryStatement)
    (htpat : TilePatternStatement) (htabort : TileAbortStatement)
    (hthalt : TileHaltPatternStatement)
    (hcmeas : ∀ [AndersonAC.S78.Ratio], ∀ (m n₀ j : ℕ) (u : ℝ) (y : Torus d m),
      (clearingBlock (d := d) (m := m) n₀ j u y).IsMeasurable)
    (hfailG : ∀ [AndersonAC.S78.Ratio], ∀ m, ClearingFailGuarded d m) (hrad : ∀ [AndersonAC.S78.Ratio], ∀ m, ClearingCoreRadius d m)
    (helig : ∀ [AndersonAC.S78.Ratio], ∀ m, ClearingEligibleIntro d m)
    (hTTB : ∀ C : ℝ, 1 ≤ C → TileTrialBoundStatement d C)
    (hbox : ∀ C : ℝ, 1 ≤ C → ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Φ : IV.Factors, ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧
      ∃ N₀ : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      ∃ B : BoxInvariantK d m n₀ u E Cr cp cg c Cg P, Carries Φ P E B.rec₀ B.ts₀ B.cl₀) :
    FormFamily d e₂ := by
  refine forms_of_boxInvariants d hd e₂ htmark htquery htpat htabort hthalt
    hcmeas hfailG hrad helig (fun C hC => ?_)
  obtain ⟨Cg, hCg, Φ, Cr, cp, cg, cC, hcp, hcg, hcC, N₀, hN⟩ := hbox C hC
  obtain ⟨cT, hcT, NT, hNT⟩ := tile_first_trial_bound d Cg (hTTB Cg hCg)
  obtain ⟨NH, hNH⟩ := tile_halting_bound d Cg (tileRetry_of_trialBound d Cg (hTTB Cg hCg))
  refine ⟨Φ, Cr, cp, cg, min cT cC, hcp, hcg, lt_min hcT hcC, max N₀ (max NT NH), ?_⟩
  intro _ n₀ m h1 h2 u hu E hE P hPn hPu hfacts
  obtain ⟨B,hs⟩ := hN n₀ m (le_of_max_le_left h1) h2 u hu E hE P hPn hPu hfacts
  have hNT' : NT ≤ n₀ := le_trans (le_max_left _ _) (le_of_max_le_right h1)
  have hNH' : NH ≤ n₀ := le_trans (le_max_right _ _) (le_of_max_le_right h1)
  have hsizes : ∀ j (T : Fin (P.cover j).cover.count), TileOrderSizes P j T (tileOrderSize P) :=
    fun j T a => tileOrderSize_index P j T a
  have hεex : ∀ j (T : Fin (P.cover j).cover.count), ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧
      Tendsto ε atTop (𝓝 0) ∧ (P.n₀ < j → j ≤ m + 1 → ∀ x ∈ TileGood Cg P j T, ∀ k,
        sourcesLaw (Torus d m) (tileOrderSize P)
          (notHalted (tileOrderSize P) (tileBlock P j T) x k) ≤ ENNReal.ofReal (ε k)) := by
    intro j T
    by_cases hj : P.n₀ < j ∧ j ≤ m + 1
    · obtain ⟨ε, h0, hlim, hb⟩ := hNH n₀ hNH' m u hu P hPn hPu j (hPn ▸ hj.1) hj.2 T
        (tileOrderSize P) (hsizes j T)
      exact ⟨ε, h0, hlim, fun _ _ => hb⟩
    · exact ⟨fun _ => 0, fun _ => le_rfl, tendsto_const_nhds,
        fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
  choose εT hεT0 hεT hεTb using hεex
  exact forms_box_of_K P hPn hPu
    (fun j h1 h2 T x hx => (hNT n₀ hNT' m u hu P hPn hPu j (hPn ▸ h1) h2 T (tileOrderSize P)
      (hsizes j T) x hx).trans (ENNReal.ofReal_le_ofReal (birthBound_anti (min_le_left _ _) j)))
    εT hεT0 hεT (fun j h1 h2 T x hx k => hεTb j T h1 h2 x hx k)
    (B.mono (min_le_right _ _)) hs


theorem forms_phases' (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hCT : ActiveCTStatement d) (hbridge : StartBridgeStatement)
    (hT : SweepTransportStatement d) (hTCT : TerminalCTStatement d)
    (hclr : ClearingPhasePackage d)
    (hRTV : RunTVClosureStatement d) (hAT : RunAllTerminalStatement d) :
    ∀ C : ℝ, 1 ≤ C → ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Φ : IV.Factors, ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧
      ∃ N₀ : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      ∃ B : BoxInvariantK d m n₀ u E Cr cp cg c Cg P, Carries Φ P E B.rec₀ B.ts₀ B.cl₀ :=
  forms_phases d hd e₂ he₂ hCT hbridge
    (sweepEndUniform_of_parts hT (sweepRowTail_proof d) hTCT) hclr hRTV hAT
theorem forms_phases'' (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hCT : ActiveCTStatement d) (hbridge : StartBridgeStatement)
    (hT : SweepTransportStatement d) (hTCT : TerminalCTStatement d)
    (hclr : ClearingPhasePackage d)
    (hTT : TileTrueValuesStatement) (hCTV : ClearingTrueValuesStatement)
    (hAT : RunAllTerminalStatement d) :
    ∀ C : ℝ, 1 ≤ C → ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Φ : IV.Factors, ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧
      ∃ N₀ : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      ∃ B : BoxInvariantK d m n₀ u E Cr cp cg c Cg P, Carries Φ P E B.rec₀ B.ts₀ B.cl₀ :=
  forms_phases' d hd e₂ he₂ hCT hbridge hT hTCT hclr
    (runTVClosure_of_parts hTT hCTV) hAT
theorem forms_contracts (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hCT : ActiveCTStatement d) (hbridge : StartBridgeStatement)
    (hT : SweepTransportStatement d) (hTCT : TerminalCTStatement d)
    (hclr : ClearingPhasePackage d)
    (hTT : TileTrueValuesStatement) (hCTV : ClearingTrueValuesStatement) :
    ∀ C : ℝ, 1 ≤ C → ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Φ : IV.Factors, ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧
      ∃ N₀ : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      ∃ B : BoxInvariantK d m n₀ u E Cr cp cg c Cg P, Carries Φ P E B.rec₀ B.ts₀ B.cl₀ :=
  forms_phases'' d hd e₂ he₂ hCT hbridge hT hTCT hclr hTT hCTV
    runAllTerminal_proof
theorem forms_of_boxInvariantsK' (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (htmark : TileMarkingStatement) (htquery : TileQueryStatement)
    (htpat : TilePatternStatement) (htabort : TileAbortStatement)
    (hthalt : TileHaltPatternStatement)
    (hcmeas : ∀ [AndersonAC.S78.Ratio], ∀ (m n₀ j : ℕ) (u : ℝ) (y : Torus d m),
      (clearingBlock (d := d) (m := m) n₀ j u y).IsMeasurable)
    (hTTB : ∀ C : ℝ, 1 ≤ C → TileTrialBoundStatement d C)
    (hbox : ∀ C : ℝ, 1 ≤ C → ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Φ : IV.Factors, ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧
      ∃ N₀ : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      ∃ B : BoxInvariantK d m n₀ u E Cr cp cg c Cg P, Carries Φ P E B.rec₀ B.ts₀ B.cl₀) :
    FormFamily d e₂ :=
  forms_of_boxInvariantsK d hd e₂ htmark htquery htpat htabort hthalt hcmeas
    (fun m => clearingFailGuarded_proof d m) (fun m => clearingCoreRadius_proof d m)
    (fun m => clearingEligibleIntro_proof d m) hTTB hbox

theorem forms_closedMT (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hcmeas : ∀ [AndersonAC.S78.Ratio], ∀ (m n₀ j : ℕ) (u : ℝ) (y : Torus d m),
      (clearingBlock (d := d) (m := m) n₀ j u y).IsMeasurable)
    (hTTB : ∀ C : ℝ, 1 ≤ C → TileTrialBoundStatement d C) :
    FormFamily d e₂ :=
  forms_of_boxInvariantsK' d hd e₂ tileMarkingStatement_proof
    tileQueryStatement_proof tilePatternStatement_proof tileAbortStatement_proof
    tileHaltPatternStatement_proof hcmeas hTTB
    (forms_contracts d hd e₂ he₂ (activeCT_proof d hd) startBridge_proof
      (sweepTransport_proof d) (terminalCT_proof d)
      (clearingPhasePackage_closed d hd (clearingBoundR_proof d hd)) tileTrueValues_proof
      clearingTrueValues_proof)


theorem forms_realisation (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ) (he : e₂ ∈ Set.Ioo (0:ℝ) (1/100)) :
    FormFamily d e₂ :=
  forms_closedMT d hd e₂ he
    (fun _ n₀ j u y => clearingBlock_measurable n₀ j u y)
    (fun C hC => tileTrialBound_of_crossing d C
      (tileCrossing_of_pieces2 d C tileSlotDescription_proof tileSlotLaw_proof
        (tileMonitorBounds2_proof d C hC)
        (tileFailCrossing_of_transfer d C (tileTransfer_proof d C hC))))


end AndersonAC.AgentS78

