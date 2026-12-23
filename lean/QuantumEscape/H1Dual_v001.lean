-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Target_v001
@[expose] public section
/- Appendix G. Adapted from Yao Xu, cadamcat/anderson-ac-lean4,
   27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. See source notices. -/
open MeasureTheory Filter AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw)
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace AndersonAC.AgentS78
open AndersonAC.S78
open AndersonAC.S45 (splitPorts initialPorts reserves)
open scoped Matrix.Norms.L2Operator
variable {d m : ℕ}

theorem stageDual [AndersonAC.S78.Ratio] {d m n₀ n : ℕ} {u cP CP cL CL C₀ : ℝ}
    (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1) (s : Endpoint (Torus d m)) (r : Torus d m → ℂ)
    (hD : IsDampedEndpoint s r (stageScale u n m)) (hne : s.active.Nonempty)
    (hcP : 0 < cP) (hcL : 0 < cL) (hCL : 0 ≤ CL) (hC₀ : 0 < C₀)
    (hSB : StageBounds d m n₀ n u cP CP cL CL C₀ s r) :
    ∀ y, neutral s.active y →
      (min cL (1 / (2 * (CP * CP))) / 2) * IV.dualModel s (stageScale u n₀ m * stageScale u n m) y ≤
        Xof s r (stageScale u n m) y ∧
      Xof s r (stageScale u n m) y ≤
        max C₀ CL * IV.dualModel s (stageScale u n₀ m * stageScale u n m) y := by
  classical
  set t := stageScale u n m with ht
  have htpos : 0 < t := stageScale_pos' hu n m
  have hbpos : 0 < stageScale u n₀ m * t := mul_pos (stageScale_pos' hu n₀ m) htpos
  unfold StageBounds at hSB
  dsimp only at hSB
  obtain ⟨hdiag, -, -, hker, -, -, hcomp⟩ := hSB
  have hp : ∀ i ∈ s.active, 0 ≤ (r i).im := fun i hi => hcP.le.trans (hdiag i hi).2.1
  have hCP : 0 < CP := hcP.trans_le ((hdiag _ hne.choose_spec).2.1.trans (hdiag _ hne.choose_spec).2.2.1)
  -- row bound K = CP²
  set e : s.active ≃ s.active := Equiv.refl _ with he
  obtain ⟨hsym, hward⟩ := ward_of_damped s r t htpos.le hD e
  have hzero := hD.2.1
  have hsymm : ∀ i j, ‖normalizedInverse s t i j‖ = ‖normalizedInverse s t j i‖ := by
    intro i j
    by_cases hi : i ∈ s.active
    · by_cases hj : j ∈ s.active
      · have hgs : s.g j i = s.g i j := congrFun (congrFun hsym ⟨i, hi⟩) ⟨j, hj⟩
        simp only [normalizedInverse, Matrix.smul_apply, smul_eq_mul, norm_mul]
        rw [hgs]
      · simp [normalizedInverse, hzero i j (Or.inr hj), hzero j i (Or.inl hj)]
    · simp [normalizedInverse, hzero i j (Or.inl hi), hzero j i (Or.inr hi)]
  have hrow : ∀ i ∈ s.active, (r i).im * ∑ j ∈ s.active, (r j).im * ‖normalizedInverse s t i j‖ ^ 2 ≤
      CP * CP := by
    intro i hi
    have hw := S45_ward_row (toS45 s r e) t hward ⟨i, hi⟩
    have hsum : ∑ j ∈ s.active, (r j).im * ‖normalizedInverse s t i j‖ ^ 2 = (r i).im := by
      rw [← Finset.sum_coe_sort s.active]
      refine Eq.trans ?_ (hw.symm.trans ?_)
      · rfl
      · simp only [AndersonAC.S45.State.q, toS45, he, Equiv.refl_apply]
        rw [(hdiag i hi).1]
    rw [hsum]
    have := (hdiag i hi).2.2.1
    nlinarith [hp i hi]
  have hK : 0 < CP * CP := mul_pos hCP hCP
  have hEle : ∀ f, endpointEnergy s r t f ≤ 2 * (CP * CP) * ∑ i ∈ s.active, f i ^ 2 := fun f =>
    wardEnergy_le_rows _ _ _ hp hsymm _ hrow f
  have hnn : ∀ f, 0 ≤ endpointEnergy s r t f := fun f => wardEnergy_nonneg _ _ hp _ f
  have hfr : AndersonAC.SolS78.FiniteRealForm s.active (endpointEnergy s r t) :=
    wardEnergy_finiteRealForm _ _ _
  have hΛ0 : ∀ y, 0 ≤ inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y := fun y =>
    inverseEnergy_nonneg_zero _ _ (by simp [gradientEnergy]) y
  have hW : ∀ y, neutral s.active y →
      (min cL (1 / (2 * (CP * CP))) / 2) * ((∑ i ∈ s.active, y i ^ 2) + (stageScale u n₀ m * t) *
          inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y) ≤
        inverseEnergy s.active (endpointEnergy s r t) y ∧
      inverseEnergy s.active (endpointEnergy s r t) y ≤
        max C₀ CL * ((∑ i ∈ s.active, y i ^ 2) + (stageScale u n₀ m * t) *
          inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y) := by
    intro y hy
    obtain ⟨c1, c2, -⟩ := hcomp y hy
    have hb := (AndersonAC.SolS78.finiteFormInput_proof _ s.active _ hfr hnn hker).1 y hy
    have hl2 := inverseEnergy_ge_l2 s.active _ (CP * CP) hK hEle y hb
    have hl2' : (1 / (2 * (CP * CP))) * (∑ i ∈ s.active, y i ^ 2) ≤
        inverseEnergy s.active (endpointEnergy s r t) y := by
      rw [one_div_mul_eq_div]; exact hl2
    exact wstar_comparison s.active _ _ y _ cL C₀ CL _ hbpos.le (hΛ0 y) hcL (by positivity)
      (by linarith [c1]) (by linarith [c2]) hl2' hC₀.le hCL
  exact hW

theorem finalSpatial [AndersonAC.S78.Ratio] {n₀ : ℕ} {u cP CP cL CL C₀ Cb : ℝ} (hm : 0 < m)
    (hu : u ∈ Set.Ioc (1 / 4 : ℝ) 1) (hcP : 0 < cP) (hcL : 0 < cL) (hCL : 0 ≤ CL)
    (hC₀ : 0 ≤ C₀) (height : ℝ) (hht : 0 < height) (old sw : Endpoint (Torus d m)) (r : Torus d m → ℂ)
    (hSB : StageBounds d m n₀ m u cP CP cL CL C₀ old r)
    (hsw : sw.active = old.active ∧ ∀ y, neutral old.active y →
      (1 - Cb * stageScale u m m ^ (0.10 * delta)) * stageTarget old r (stageScale u m m) height old.active y ≤
        Xof sw r height y ∧ Xof sw r height y ≤
      (1 + Cb * stageScale u m m ^ (0.10 * delta)) * stageTarget old r (stageScale u m m) height old.active y)
    (hDs : IsDampedEndpoint sw r (height))
    (hθ1 : 1 / 4 ≤ height / stageScale u m m)
    (hθ2 : height / stageScale u m m ≤ 5 / 8)
    (hε0 : 0 ≤ Cb * stageScale u m m ^ (0.10 * delta))
    (hε : Cb * stageScale u m m ^ (0.10 * delta) ≤ 1 / 2) :
    constantKernel sw.active (endpointEnergy sw r height) ∧
    (∀ y, neutral sw.active y →
      min cL (3 / (8 * CP ^ 2)) / 2 * IV.dualModel sw (stageScale u n₀ m * height) y ≤ Xof sw r height y ∧
      Xof sw r height y ≤ 3 / 2 * max (C₀ + 1 / cP ^ 2) CL * IV.dualModel sw (stageScale u n₀ m * height) y) ∧
    ∀ f, (3 / 2 * max (C₀ + 1 / cP ^ 2) CL)⁻¹ *
        spatialEnergy (nnGraph d m) sw.active (stageScale u n₀ m * height) f ≤
        endpointEnergy sw r (height) f ∧
      endpointEnergy sw r (height) f ≤
        (min cL (3 / (8 * CP ^ 2)) / 2)⁻¹ *
          spatialEnergy (nnGraph d m) sw.active (stageScale u n₀ m * height) f := by
  classical
  set t := stageScale u m m with ht_def
  set t' := height with ht'_def
  set θ := t' / t with hθ_def
  have ht : 0 < t := stageScale_pos' hu _ m
  have ht' : 0 < t' := hht
  have hs0 : 0 < stageScale u n₀ m := stageScale_pos' hu n₀ m
  have hb' : 0 < stageScale u n₀ m * t := mul_pos hs0 ht
  have hθb : θ * (stageScale u n₀ m * t) = stageScale u n₀ m * t' := by
    rw [hθ_def]; field_simp
  unfold StageBounds at hSB
  dsimp only at hSB
  obtain ⟨hdiag, -, -, -, hcount, -, hcomp⟩ := hSB
  have hact := hsw.1
  have hne : sw.active.Nonempty := by
    rw [hact]; exact active_nonempty_of_count old hcount
  have hCP : 0 < CP := by
    obtain ⟨i, hi⟩ := hne
    rw [hact] at hi
    exact hcP.trans_le ((hdiag i hi).2.1.trans (hdiag i hi).2.2.1)
  have hΛ0 : ∀ y, 0 ≤ inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y := fun y =>
    inverseEnergy_nonneg_zero _ _ (by simp [gradientEnergy]) y
  set cc := min cL (3 / (8 * CP ^ 2)) / 2 with hcc
  set CC := 3 / 2 * max (C₀ + 1 / cP ^ 2) CL with hCC
  have hcc0 : 0 < cc := by
    have : 0 < min cL (3 / (8 * CP ^ 2)) := lt_min hcL (by positivity)
    rw [hcc]; linarith
  have hCC0 : 0 < CC := by
    have : 0 < max (C₀ + 1 / cP ^ 2) CL :=
      lt_of_lt_of_le (by positivity) (le_max_left _ _)
    rw [hCC]; positivity
  have hW : ∀ y, neutral sw.active y →
      cc * ((∑ i ∈ sw.active, y i ^ 2) + (stageScale u n₀ m * t') *
          inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y) ≤
        inverseEnergy sw.active (endpointEnergy sw r t') y ∧
      inverseEnergy sw.active (endpointEnergy sw r t') y ≤
        CC * ((∑ i ∈ sw.active, y i ^ 2) + (stageScale u n₀ m * t') *
          inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y) := by
    intro y hy
    have hy' : neutral old.active y := by rwa [← hact]
    obtain ⟨c1, c2, -⟩ := hcomp y hy'
    have haff := hsw.2 y hy'
    unfold stageTarget at haff
    have H := post_sweep_wstar old.active (Xof old r t) (Xof sw r t')
      (inverseEnergy Finset.univ (gradientEnergy (nnGraph d m))) (fun i => (r i).im) y θ
      (Cb * t ^ (0.10 * delta)) (stageScale u n₀ m * t) cP CP cL CL C₀ hθ1 hθ2 hε0 hε hb'.le
      (hΛ0 y) hcP hcL hCL hC₀ (fun i hi => ⟨(hdiag i hi).2.1, (hdiag i hi).2.2.1⟩) c1 c2 haff
    rw [hθb, ← hact] at H
    exact H
  have hp : ∀ i ∈ sw.active, 0 ≤ (r i).im := fun i hi => by
    rw [hact] at hi; exact hcP.le.trans (hdiag i hi).2.1
  have hker : constantKernel sw.active (endpointEnergy sw r t') := by
    refine constantKernel_of_dual_lower sw.active (fun i => (r i).im) (normalizedInverse sw t')
      (fun y => (∑ i ∈ sw.active, y i ^ 2) + (stageScale u n₀ m * t') *
        inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y) cc hcc0 (fun y _ => ?_)
      (fun y hy => (hW y hy).1)
    have := mul_nonneg (mul_pos hs0 ht').le (hΛ0 y)
    linarith
  refine ⟨hker,hW,?_⟩
  exact initial_comparison hm sw r t' ht' hDs hne hp hker _ cc CC (mul_pos hs0 ht') hcc0 hCC0 hW


end AndersonAC.AgentS78
