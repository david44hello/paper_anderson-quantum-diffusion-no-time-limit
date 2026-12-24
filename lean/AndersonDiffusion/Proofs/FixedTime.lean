-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.PhysicalLimit
public import AndersonDiffusion.Proofs.ShortTime
public import AndersonDiffusion.Proofs.LaplaceRecovery
public import AndersonDiffusion.Proofs.Convergence

/-!
# Equicontinuity in time, Step 2 of the proof of Theorem 1.1

The Laplace limits (4.4) at the given frequency and at zero control the average phase gap. The
bounds of Lemma 4.4(4) and (5) then bound the change of the characteristic function on a time
interval `[1, 1+δ]`, uniformly for all large `n`.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace FixedTime
open Fields PhysicalLimit HeatProfile Set

variable {g T : ℕ → ℝ} {e₂ : ℝ} {F : ℝ → ℂ}

def frequency (g T : ℕ → ℝ) (ξ : Vec d) (n : ℕ) := (g n / √(T n)) • ξ

def error (g T : ℕ → ℝ) (e₂ : ℝ) (F : ℝ → ℂ) (ξ : Vec d)
    (n : ℕ) (τ : ℝ) (ω : Disorder d) :=
  charZ (g n) F (τ * T n) (frequency g T ξ n) ω - (profile d e₂ F ξ τ : ℂ)

def averageGap (g T : ℕ → ℝ) (F : ℝ → ℂ) (ξ : Vec d) (α : ℝ) (n : ℕ) :=
  α / T n * ∫ u in Ioi (0:ℝ), Real.exp (-(α / T n * u)) *
    gap (g n) F (frequency g T ξ n) u

def laplaceConvergence (d : ℕ) (g T : ℕ → ℝ) (e₂ : ℝ) (F : ℝ → ℂ) :=
  ∀ (ξ : Vec d) (α : ℝ), 0 < α →
    Tendsto (fun n => ∫ ω, ‖∫ τ in Ioi (0:ℝ), (Real.exp (-(α * τ)) : ℂ) *
        error g T e₂ F ξ n τ ω‖ ∂disorder d) atTop (𝓝 0)

theorem freq_limit (hg : Tendsto g atTop (𝓝 0)) (ht : Tendsto T atTop atTop) (ξ : Vec d) :
    Tendsto (fun n => ‖frequency g T ξ n‖) atTop (𝓝 0) := by
  have hd := hg.div_atTop (Real.tendsto_sqrt_atTop.comp ht)
  simpa only [frequency, Function.comp_def, zero_smul, norm_zero] using
    (hd.smul (tendsto_const_nhds (x := ξ))).norm

theorem bound_mass (hF : IsTestFunction F) {M : ℝ} (hm : 0 ≤ M)
    (hw : ∀ (g t : ℝ) (ω : Disorder d), ‖wave g F t ω‖ ≤ M) (g : ℝ) :
    √(avgMass d g F) ≤ M := by
  refine Real.sqrt_le_iff.mpr ⟨hm, ?_⟩
  have hi := (wave_mem d g 0 hF).integrable_sq
  simp_rw [wave_norm_eq] at hi
  unfold avgMass
  calc
    _ ≤ ∫ _ : Disorder d, M ^ 2 ∂disorder d := by
      apply integral_mono hi (integrable_const _)
      intro ω
      have h := hw g 0 ω
      rw [wave_norm_eq] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h _
    _ = _ := by simp

theorem char_increment (hF : IsTestFunction F) (ξ : Vec d) {α M : ℝ}
    (ha : 0 < α) (hm : 0 ≤ M) (hw : ∀ (g t : ℝ) (ω : Disorder d), ‖wave g F t ω‖ ≤ M)
    {n : ℕ} (ht : 0 < T n) {τ : ℝ} (hτ : τ ∈ Icc 1 (1 + 1/α)) :
    (∫ ω, ‖charZ (g n) F (τ*T n) (frequency g T ξ n) ω -
      charZ (g n) F (1*T n) (frequency g T ξ n) ω‖ ∂disorder d) ≤
      M * (4 * Real.exp 1 * √(averageGap g T F ξ α n) +
       4 * (2 * √d * fourierWeight F) * ‖frequency g T ξ n‖) := by
  let s := τ*T n - T n
  have hs : s ∈ Icc 0 (T n / α) := by
    refine ⟨sub_nonneg.mpr (le_mul_of_one_le_left ht.le hτ.1), ?_⟩
    have h := mul_le_mul_of_nonneg_right hτ.2 ht.le
    rw [add_mul, one_mul, one_div, inv_mul_eq_div] at h
    exact sub_le_iff_le_add'.mpr h
  let k := frequency g T ξ n
  have hch := lemma_4_4_4_proof F hF (g n) k s (T n)
  rw [show T n + s = τ*T n from add_sub_cancel _ _] at hch
  rw [one_mul]
  apply hch.trans
  have hp := lemma_4_4_5_proof F hF (g n) k (T n / α) s (by positivity) hs
  have hr : 2 * (1 / (2 * (T n / α))) = α / T n := by field_simp
  simp_rw [hr] at hp
  exact mul_le_mul (bound_mass hF hm hw _) hp (psi_nonneg _ _ _ _) hm

theorem char_uniform (hshell : ShellRegularity d e₂) (hF : IsFilter d e₂ F)
    (hg : Tendsto g atTop (𝓝 0)) (ht : Tendsto T atTop atTop)
    (hlap : laplaceConvergence d g T e₂ F)
    (ξ : Vec d) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ τ ∈ Icc 1 (1 + δ),
    (∫ ω, ‖charZ (g n) F (τ*T n) (frequency g T ξ n) ω -
      charZ (g n) F (1*T n) (frequency g T ξ n) ω‖ ∂disorder d) ≤ ε := by
  obtain ⟨M,hm,hw⟩ := uniform_wave_bound d hF.toIsTestFunction
  let m := ∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E
  let L := fun α => m - target d e₂ F ξ α
  have hL : Tendsto L atTop (𝓝 0) := by
    have h := (tendsto_laplace_integral hshell hF ξ).const_sub m
    rw [show m - (∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E) = 0 from sub_self _] at h
    exact h
  have hB : Tendsto (fun α => M * (4 * Real.exp 1 * √(L α))) atTop (𝓝 0) := by
    simpa using (hL.sqrt.const_mul (4 * Real.exp 1)).const_mul M
  obtain ⟨α,ha,hsmall⟩ := ((eventually_gt_atTop (0:ℝ)).and (hB.eventually (gt_mem_nhds he))).exists
  have hgap : Tendsto (averageGap g T F ξ α) atTop (𝓝 (L α)) :=
    LaplaceGap.tendsto_laplace_gap hshell hF g T ht hlap ξ α ha
  have hb : Tendsto (fun n => M * (4 * Real.exp 1 * √(averageGap g T F ξ α n) +
      4 * (2 * √d * fourierWeight F) * ‖frequency g T ξ n‖)) atTop
      (𝓝 (M * (4 * Real.exp 1 * √(L α)))) := by
    simpa using ((hgap.sqrt.const_mul (4 * Real.exp 1)).add
      ((freq_limit hg ht ξ).const_mul (4 * (2 * √d * fourierWeight F)))).const_mul M
  refine ⟨1/α, by positivity, ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hb.eventually (gt_mem_nhds hsmall)]
    with n hn hb'
  exact fun τ hτ => (char_increment hF.toIsTestFunction ξ ha hm hw hn hτ).trans hb'.le

end FixedTime
end AndersonDiffusion
