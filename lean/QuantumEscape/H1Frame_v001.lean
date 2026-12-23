-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Reserve_v001
public import QuantumEscape.H1Dual_v001
@[expose] public section
/- Appendix G. Adapted from Yao Xu, cadamcat/anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. See source notices. -/
open MeasureTheory Filter AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw)
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace IV
variable {d m : ℕ}

theorem frame_pos (F : Factors) : 0 < F.low ∧ 0 < F.high ∧ 0 < F.lo ∧ 0 < F.hi := by
  have hp := F.hp
  have hP := F.hp.trans_le F.hP
  have hl := F.hl
  have hL := F.hL
  have hU := F.hU
  unfold Factors.low Factors.high Factors.lo Factors.hi
  exact ⟨div_pos (lt_min hl (by positivity)) (by norm_num),
    hU.trans_le (le_max_left _ _),div_pos (lt_min hl (by positivity)) (by norm_num),
    mul_pos (by norm_num) (hL.trans_le (le_max_right _ _))⟩

def Reserve [AndersonAC.S78.Ratio] (F : Factors) (P : TilePlan d m) (x z : RunRecord d m) : Prop :=
  let t := stageScale P.u m m
  let h := AndersonAC.S78.dampHeight m P.u
  IsDampedEndpoint z.endpoint x.r h ∧ z.endpoint.active = x.endpoint.active ∧
  (∀ y, neutral x.endpoint.active y →
    let target := stageTarget x.endpoint x.r t h x.endpoint.active y
    (1 - F.A * t ^ (0.10 * delta)) * target ≤ Xof z.endpoint x.r h y ∧
      Xof z.endpoint x.r h y ≤ (1 + F.A * t ^ (0.10 * delta)) * target) ∧
  ∀ i ∈ z.endpoint.active, ‖z.endpoint.g i i - x.r i‖ ≤ 4 * F.A * h ^ (0.42 * delta)

theorem last_of_reserve [AndersonAC.S78.Ratio] {F : Factors} {P : TilePlan d m} (hm : 0 < m)
    (hu : P.u ∈ Set.Ioc (1/4:ℝ) 1) (x z : RunRecord d m)
    (hs : stageModel F P m x) (hr : z.r = x.r) (hb : Reserve F P x z)
    (he : F.A * stageScale P.u m m ^ (0.10 * delta) ≤ 1/2) : lastForm F P x z := by
  let h := AndersonAC.S78.dampHeight m P.u
  have ht := stageScale_pos' hu m m
  have hu0 : 0 < P.u := lt_trans (by norm_num) hu.1
  have hp : 0 < h := dampHeight_pos hu0 m
  have hθ : 1/4 ≤ h / stageScale P.u m m ∧ h / stageScale P.u m m ≤ 4/7 := by
    have := sweepTheta_range hu0 (Nat.succ_pos m) (le_refl (m+1))
    rwa [sweepTheta_final] at this
  have ha := F.hA
  obtain ⟨hD,hact,haff,-⟩ := hb
  obtain ⟨hk,hw,hv⟩ := finalSpatial (Cb := F.A) hm hu F.hp F.hl F.hL.le F.hU.le h hp
    x.endpoint z.endpoint x.r hs.1 ⟨hact,haff⟩ hD hθ.1
    (hθ.2.trans (by norm_num)) (by positivity) he
  exact ⟨⟨hp,hθ⟩,he,hact,hr,hD,hk,haff,hw,hv⟩

/-- The telescoped comparison at a stage `k`, as `hist_reference` gives it. -/
def HistRef [AndersonAC.S78.Ratio] (B p₀ P₀ : ℝ) (P : TilePlan d m) (E : ℝ) (ρ : ℂ)
    (s : Endpoint (Torus d m)) (rk : Torus d m → ℂ) : Prop :=
  let t₀ := stageScale P.u P.n₀ m
  let t := stageScale P.u m m
  (p₀ ≤ ρ.im ∧ ρ.im ≤ P₀) ∧ (∀ i, ‖rk i - ρ‖ ≤ B * t₀ ^ (0.35 * delta)) ∧
  ∀ y, neutral s.active y →
    ((1 - B * t₀ ^ (0.10 * delta)) * refForm d m E t₀ ρ (t / t₀) y ≤ Xof s rk t y ∧
      Xof s rk t y ≤ (1 + 2 * (B * t₀ ^ (0.10 * delta))) * refForm d m E t₀ ρ (t / t₀) y) ∧
    ((1 - B * t₀ ^ (0.10 * delta)) * ((∑ i, y i ^ 2) / ρ.im ^ 2) ≤
        ∑ i ∈ s.active, y i ^ 2 / (rk i).im ^ 2 ∧
      ∑ i ∈ s.active, y i ^ 2 / (rk i).im ^ 2 ≤
        (1 + 2 * (B * t₀ ^ (0.10 * delta))) * ((∑ i, y i ^ 2) / ρ.im ^ 2))

/-- The last sweep is one more affine step. -/
theorem reference_of_reserve [AndersonAC.S78.Ratio] {F : Factors} {P : TilePlan d m} {E B : ℝ} {ρ : ℂ}
    (hn : P.n₀ ≤ m) (hu : P.u ∈ Set.Ioc (1/4:ℝ) 1) (x z : RunRecord d m)
    (hB : 1 ≤ B) (hFB : 2 * (B + F.A) + 4 * F.A ≤ F.B)
    (hs : F.B * stageScale P.u P.n₀ m ^ (0.10 * delta) ≤ 1/2)
    (hb : Reserve F P x z) (hh : HistRef B F.p F.P P E ρ x.endpoint x.r) :
    reference F P E ρ x z := by
  let t₀ := stageScale P.u P.n₀ m
  let t := stageScale P.u m m
  let h := AndersonAC.S78.dampHeight m P.u
  have hu0 : 0 < P.u := lt_trans (by norm_num) hu.1
  have ht₀ : 0 < t₀ := stageScale_pos' hu P.n₀ m
  have ht : 0 < t := stageScale_pos' hu m m
  have hhp : 0 < h := dampHeight_pos hu0 m
  have hθ : 1/4 ≤ h/t ∧ h/t ≤ 4/7 := by
    have := sweepTheta_range hu0 (Nat.succ_pos m) (le_refl (m+1))
    rwa [sweepTheta_final] at this
  have hA := F.hA
  obtain ⟨_,hact,haff,hlag⟩ := hb
  obtain ⟨hρ,hreset,hform⟩ := hh
  have hpow : 0 ≤ t₀ ^ (0.10 * delta) := Real.rpow_nonneg ht₀.le _
  have hpow' : t ^ (0.10 * delta) ≤ t₀ ^ (0.10 * delta) :=
    Real.rpow_le_rpow ht.le (stageScale_anti hu m hn) (by norm_num [delta])
  have ha0 : 0 ≤ B * t₀ ^ (0.10 * delta) := by positivity
  have hε0 : 0 ≤ F.A * t ^ (0.10 * delta) :=
    mul_nonneg hA.le (Real.rpow_nonneg ht.le _)
  have hε : F.A * t ^ (0.10 * delta) ≤ F.A * t₀ ^ (0.10 * delta) :=
    mul_le_mul_of_nonneg_left hpow' hA.le
  have hsum : 2 * (B * t₀ ^ (0.10 * delta) + F.A * t₀ ^ (0.10 * delta)) ≤
      F.B * t₀ ^ (0.10 * delta) := by
    have := mul_le_mul_of_nonneg_right (show 2 * (B + F.A) ≤ F.B by linarith) hpow
    calc _ = 2 * (B + F.A) * t₀ ^ (0.10 * delta) := by ring
      _ ≤ _ := this
  have hs' : F.B * t₀ ^ (0.10 * delta) ≤ 1/2 := hs
  have hAt : 0 ≤ F.A * t₀ ^ (0.10 * delta) := by positivity
  refine ⟨hρ,hs,?_,?_,?_⟩
  · intro i hi
    exact (hlag i hi).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hhp.le _))
  · intro i
    exact (hreset i).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht₀.le _))
  · intro y hy
    rw [hact] at hy
    obtain ⟨hX,hS⟩ := hform y hy
    have hX₀ : 0 ≤ inverseEnergy Finset.univ
        (endpointEnergy (initialEndpoint d m E t₀ ρ) (fun _ => ρ) t₀) y :=
      inverseEnergy_nonneg_zero _ _ (endpointEnergy_zero _ _ _) y
    have hS₀ : 0 ≤ (∑ i, y i ^ 2) / ρ.im ^ 2 :=
      div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
    have hτ0 : 0 ≤ t/t₀ := by positivity
    have hτ1 : t/t₀ ≤ 1 := (div_le_one ht₀).mpr (stageScale_anti hu m hn)
    have hfin := ref_step (by linarith [hθ.1] : 0 ≤ h/t) (by linarith [hθ.2]) hτ0 hX₀ hS₀ hτ1 hε0
      (by linarith) ha0 (by linarith) hX hS (haff y hy)
    have hτ : h/t * (t/t₀) = h/t₀ := by field_simp
    rw [hτ] at hfin
    have href : 0 ≤ refForm d m E t₀ ρ (h/t₀) y := by
      have h1 : 0 ≤ h/t₀ := by positivity
      have h2 : 0 ≤ 1 - h/t₀ := by
        rw [← hτ]
        nlinarith [hθ.1, hθ.2]
      unfold refForm
      positivity
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith) href).trans hfin.1,
      hfin.2.trans (mul_le_mul_of_nonneg_right (by linarith) href)⟩

theorem stage_of_bounds [AndersonAC.S78.Ratio] {F : Factors} {P : TilePlan d m} (hu : P.u ∈ Set.Ioc (1/4:ℝ) 1)
    (k : ℕ) (x : RunRecord d m)
    (h : StageBounds d m P.n₀ k P.u F.p F.P F.l F.L F.U x.endpoint x.r)
    (hd : IsDampedEndpoint x.endpoint x.r (stageScale P.u k m)) : stageModel F P k x := by
  exact ⟨h,hd,stageDual hu x.endpoint x.r hd (active_nonempty_of_count x.endpoint h.2.2.2.2.1)
    F.hp F.hl F.hL.le F.hU h⟩
end IV
