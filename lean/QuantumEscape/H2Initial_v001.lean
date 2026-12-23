-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H2Named_v001
public import AndersonAC.AgentS78.Construction.BoxPhases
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
theorem named_phases (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ)
    (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hCT : ActiveCTStatement d) (hbridge : StartBridgeStatement)
    (hend : SweepEndUniformStatement d)
    (hclr : ClearingPhasePackage d) (hRTV : RunTVClosureStatement d)
    (hAT : RunAllTerminalStatement d) :
    ∀ C : ℝ, 1 ≤ C → ∃ Cg : ℝ, 1 ≤ Cg ∧ ∃ Cr cp cg c : ℝ, 0 < cp ∧ 0 < cg ∧ 0 < c ∧
      ∃ N₀ : ℕ, ∀ [AndersonAC.S78.Ratio], ∀ n₀ m : ℕ, N₀ ≤ n₀ → n₀ + 1 ≤ m → ∀ u : ℝ, u ∈ Set.Ioc (1 / 4 : ℝ) 1 →
      ∀ E : ℝ, E ∈ OAI.Anderson.energyWindow d e₂ → ∀ P : TilePlan d m, P.n₀ = n₀ → P.u = u →
      (∀ j, StageCoverFacts C ((4 : ℝ) ^ 6 * C) P.u P.n₀ j (P.cover j)) →
      ∃ B : BoxInvariantK d m n₀ u E Cr cp cg c Cg P, Named P E B.rec₀ B.ts₀ B.cl₀ := by
  intro C hC
  -- the initial stage and the stage constants
  obtain ⟨nmin, cP0, CP0, cL0, CL0, C₀S, -, hcP0, hCP0, hcL0, hCL0, hC0S, hinit⟩ :=
    initial_stage_unconditional hd e₂ he₂
  set C₀ := max C₀S (4 / cP0 ^ 2 + 1) with hC₀def
  have hC₀ : 0 < C₀ := lt_of_lt_of_le hC0S (le_max_left _ _)
  have hcP : 0 < cP0 / 2 := by positivity
  have hCPle : cP0 / 2 ≤ 2 * CP0 := by linarith
  have hcL : 0 < cL0 / 2 := by positivity
  have hCL : 0 < 2 * CL0 := by positivity
  -- the stage start (monotone constants)
  obtain ⟨Ca, hCa, ta, hta, ha⟩ := tileStartAlgebraic_proof d hd (cP0 / 2) (2 * CP0) (cL0 / 2)
    (2 * CL0) C₀ hcP hCPle hcL hCL hC₀
  obtain ⟨Cd, hCd, td, htd, hdc⟩ := tileStartDecay_of_parts prefixPhys_proof hCT (cP0 / 2)
    (2 * CP0) (cL0 / 2) (2 * CL0) C₀ hcP hCPle hcL hCL hC₀
  set Cg := max (max Ca Cd) C with hCgdef
  have hCg1 : 1 ≤ Cg := hCa.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCaCg : Ca ≤ Cg := (le_max_left _ _).trans (le_max_left _ _)
  have hCdCg : Cd ≤ Cg := (le_max_right _ _).trans (le_max_left _ _)
  have hCCg : C ≤ Cg := le_max_right _ _
  -- the sweep end and the clearing package: assembly constants
  obtain ⟨CA₀, hCA₀, cA₀, hcA₀, Cb₀, hCb₀, hSE⟩ := hend (cP0 / 2) (2 * CP0) (cL0 / 2) (2 * CL0) C₀
    hcP hCPle hcL hCL hC₀ Cg hCg1
  obtain ⟨CAc, cAc, PAc, hcAc, hPAc, hpkg⟩ := hclr (cP0 / 2) (2 * CP0) (cL0 / 2) (2 * CL0) C₀
    hcP hCPle hcL hCL hC₀ Cg hCg1
  set CA := max (max CA₀ CAc) (max (2 * CP0) 1) with hCAdef
  set cA := min (min cA₀ cAc) (cP0 / 2) with hcAdef
  have hCA1 : 1 ≤ CA := (le_max_right _ _).trans (le_max_right _ _)
  have hCAP : 2 * CP0 ≤ CA := (le_max_left _ _).trans (le_max_right _ _)
  have hcApos : 0 < cA := lt_min (lt_min hcA₀ hcAc) hcP
  have hcAP : cA ≤ cP0 / 2 := min_le_right _ _
  obtain ⟨Cmin, hCmin, hst⟩ := stage_op_boundary_of_row hd (resetRow_proof d hd) CA cA PAc hCA1
    hcApos hPAc
  obtain ⟨Cbc, hpkg2⟩ := hpkg CA cA PAc ((le_max_right _ _).trans (le_max_left _ _)) hcApos
    ((min_le_left _ _).trans (min_le_right _ _)) le_rfl
  set Cb := max (max Cb₀ Cmin) (max Cbc 1) with hCbdef
  have hCb1 : 1 ≤ Cb := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨tst, htst, hst'⟩ := hst Cb ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨c, hc, Nc, hpkg3⟩ := hpkg2 Cb ((le_max_left _ _).trans (le_max_right _ _))
  have hSEs := hSE Cb ((le_max_left _ _).trans (le_max_left _ _)) CA
    ((le_max_left _ _).trans (le_max_left _ _)) cA hcApos ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨tse, htse, hkeepU⟩ := sweepEnd_keeps hSEs
  -- the final sweep (unconditional, `finalSweep_closed`; stage bounds at `m` from the history)
  obtain ⟨tfs, htfs, hfinU⟩ := finalSweep_good_SB (finalSweep_closed d (cP0 / 2) (2 * CP0)
    (cL0 / 2) (2 * CL0) C₀ hcP hCPle hcL hCL hC₀ Cg hCg1 Cb)
  have hcg : 0 < cP0 / 2 / 2 := by positivity
  -- stage bounds along every history
  obtain ⟨Nh, hNh⟩ := stageBounds_of_hist_unif hd cP0 CP0 cL0 CL0 Cb hcP0 hCP0 hcL0 hCL0 hCb1 C₀
    (le_max_right _ _)
  -- smallness of the scales
  obtain ⟨tpow, htpow, hpow⟩ := AgentS45.power_small (e := 0.10 * delta) (a := 1 / (4 * Cb))
    (by norm_num [delta]) (by positivity)
  set tt := min (min (min ta td) (min tst tse)) (min tfs tpow) with htt
  have htt0 : 0 < tt := lt_min (lt_min (lt_min hta htd) (lt_min htst htse)) (lt_min htfs htpow)
  have htta : tt ≤ ta := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have httd : tt ≤ td := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have httst : tt ≤ tst := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have httse : tt ≤ tse := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have httfs : tt ≤ tfs := (min_le_right _ _).trans (min_le_left _ _)
  have httpow : tt ≤ tpow := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Ns, hNs⟩ := stageScale_small htt0
  obtain ⟨Nw, hNw⟩ := sweepScale_small htt0
  refine ⟨Cg, hCg1, 2 * CP0, cP0 / 2, cP0 / 2 / 2, c, hcP, hcg, hc, max (max (max nmin Nh) (max Nc Ns)) (max Nw 1), ?_⟩
  intro _ n₀ m hN hm u hu E hE P hPn hPu hfacts
  subst hPn hPu
  have hn1 : 1 ≤ P.n₀ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNmin : nmin ≤ P.n₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hNh' : Nh ≤ P.n₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hNc' : Nc ≤ P.n₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hNs' : Ns ≤ P.n₀ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hNw' : Nw ≤ P.n₀ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hnm : P.n₀ < m := by omega
  have hu0 : 0 < P.u := lt_trans (by norm_num) hu.1
  have hsw : ∀ j, P.n₀ < j → j ≤ m + 1 → sweepScale P.u m j < tt :=
    fun j h1 h2 => hNw P.n₀ m j hNw' h1 h2 hnm.le P.u hu
  have hss : ∀ j, P.n₀ ≤ j → stageScale P.u j m < tt :=
    fun j h1 => hNs P.n₀ m j hNs' h1 hnm.le P.u hu
  -- the initial damping
  obtain ⟨ρf, -, hρ⟩ := hinit P.n₀ hNmin m hm P.u hu
  obtain ⟨hdamp0, hSB0, hK0⟩ := hρ E hE
  have hsmall : Cb * stageScale P.u P.n₀ m ^ (0.10 * delta) ≤ 1 / 4 := by
    have hs := stageScale_pos' hu P.n₀ m
    have hlt := hpow _ hs ((hss P.n₀ le_rfl).trans_le httpow)
    have hCbpos : 0 < Cb := lt_of_lt_of_le one_pos hCb1
    have h' : stageScale P.u P.n₀ m ^ (0.10 * delta) ≤ 1 / (4 * Cb) := le_of_lt hlt
    calc Cb * stageScale P.u P.n₀ m ^ (0.10 * delta) ≤ Cb * (1 / (4 * Cb)) :=
          mul_le_mul_of_nonneg_left h' hCbpos.le
      _ = 1 / 4 := by field_simp
  have hSB0' := stageBounds_mono_C0 (le_max_left C₀S (4 / cP0 ^ 2 + 1)) hSB0
  have hSBh : ∀ k s rk, P.n₀ ≤ k → k ≤ m → BoundaryHist P.n₀ P.u E (ρf E) Cb k s rk →
      StageBounds d m P.n₀ k P.u (cP0 / 2) (2 * CP0) (cL0 / 2) (2 * CL0) C₀ s rk :=
    fun k s rk h1 h2 hh => hNh m P.n₀ P.u E (ρf E) k s rk hNh' hn1 hm h2 h1 hu hsmall hSB0' hK0 hh
  have hhist0 := boundaryHist_initial P.n₀ P.u E (ρf E) Cb cP0 CP0 cL0 CL0 C₀S hdamp0 hSB0
  -- the scratch defaults and the initial label
  let lab : BirthLabel (Torus d m) := ⟨0, BirthType.tile, site₀ d m⟩
  let rec₀ := initialRecord P.n₀ P.u E (ρf E) (sweepTheta P.u m (P.n₀ + 1))
    (sweepScale P.u m (P.n₀ + 1)) lab
  let ts₀ : TileScratch d m := initScratch rec₀
  let cl₀ : ClearScratch d m := clearInitScratch 0 P.u (site₀ d m) rec₀
  obtain ⟨F⟩ := hpkg3 P.n₀ m hNc' hm P.u hu E (ρf E) P rfl rfl hSBh ts₀ cl₀ lab
  refine ⟨boxInvariantK_of_box P ts₀ cl₀ E (ρf E) Cg Cb CA cA PAc (cP0 / 2) (2 * CP0) (cL0 / 2)
    (2 * CL0) C₀ (2 * CP0) (cP0 / 2) (cP0 / 2 / 2) c lab F.Xg F.Xc hnm hu0 F.hXg0 F.hXg hSBh hcAP hCAP ?_ F.hXcE ?_
    (fun j y h1 h2 => if hjc : j ≤ m / 2 then
        boxCL_clearOpZ P ts₀ cl₀ E (ρf E) Cb CA cA PAc (cP0 / 2) (2 * CP0) F.Xg F.Xc j y h1 hjc
          (F.hDone j y h1 hjc) (F.hXcC j y h1 hjc)
      else (boxCL_clearId P ts₀ cl₀ E (ρf E) Cb CA cA PAc (cP0 / 2) (2 * CP0) F.Xg F.Xc j y hjc
          (fun r => F.hXcId j r h1 (by omega) h2)).toZ _ _ _ _ _ _ _)
    F.hbound ?_ ?_ hdamp0 hhist0 (initialPhysical_proof d m P.n₀ P.u E (ρf E) lab)
    (fun n x k ω htv hx hrun hh => hRTV m P ts₀ cl₀ ω n x k hx htv hrun hh)
    (fun ω => hAT m P ts₀ cl₀ E (ρf E) lab ω hn1 hm hu), ρf E, hdamp0, rfl, rfl, rfl⟩
  · -- sweep ends of digit stages
    intro j h1 h2 x hx hdx hsb
    exact hkeepU rfl rfl hu hn1 h1 h2 (by omega) hCA1 hcApos hPAc
      ((hsw j h1 (by omega)).trans_le httse) x hx hdx hsb
  · -- the final sweep end
    intro x hx hab
    exact hfinU rfl rfl hu hnm.le ((hsw (m + 1) (by omega) le_rfl).trans_le httfs) x hx
      (fun hab' => hSBh m x.endpoint x.r hnm.le le_rfl (hx hab').hist) hab
  · -- stage operations
    intro j h1 h2 x D hK hab
    exact hst' P E (ρf E) j x D hu h1 ((hss (j - 1) (by omega)).trans_le httst) hK hab
  · -- sweep starts
    intro j h1 h2 z hSB hdz hpz
    have hSB' : StageBounds d m P.n₀ (j + 1 - 1) P.u (cP0 / 2) (2 * CP0) (cL0 / 2) (2 * CL0) C₀
        z.endpoint z.r := by
      rw [Nat.add_sub_cancel]; exact hSB
    have hsj := hsw (j + 1) (by omega) (by omega)
    obtain ⟨hA1, hA3⟩ := ha Cg hCaCg m P.n₀ P.u P (j + 1) z rfl rfl hu (by omega) (by omega)
      (hsj.trans_le htta) hSB' hdz (hfacts (j + 1)).energy_eq (hfacts (j + 1)).b_eq
      (hfacts (j + 1)).site_eq
    have hA2 := hdc Cg hCdCg m P.n₀ P.u E P (j + 1) z rfl rfl hu (by omega) (by omega)
      (hsj.trans_le httd) hSB' hdz hpz (hfacts (j + 1)).dist_eq
    exact ⟨planClauses_of_cover P (j + 1) (hfacts (j + 1)) hCCg hCg1,
      hbridge Cg P (j + 1) z hA1 hA2, hA3⟩

end AndersonAC.AgentS78
