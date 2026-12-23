-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.DampedWalk
public import AndersonDiffusion.Walk.Limit
public import AndersonDiffusion.Walk.RowScale
public import AndersonDiffusion.Bridge.TorusMean
public import AndersonDiffusion.Shells.Regularity

/-!
# Proposition 3.4(2): the rows of the true resolvent on the lattice

`row_limit_of_damped` proves the limit (3.11) from the output `DampedWalk` of the construction. The
error of one row at one scale is bounded in `Walk.RowScale`, and the value of the walk converges by
Proposition 3.3.
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open MeasureTheory Filter Topology
open OAI.Anderson (sideLength)

variable {d : ℕ}

theorem band_closure_compact (d : ℕ) (e₂ : ℝ) : IsCompact (closure (band d e₂)) := by
  refine Bornology.IsBounded.isCompact_closure ?_
  unfold band
  split_ifs
  · exact Metric.isBounded_Ioo _ _
  · exact Metric.isBounded_Ioo _ _

/-- The boundary value of the free resolvent on the band lies in a compact part of the upper half-plane. -/
theorem boundary_bounds (hd : 3 ≤ d) {e₂ : ℝ} (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (p₀ P₀ : ℝ) (hp₀ : 0 < p₀) :
    ∃ p P : ℝ, 0 < p ∧ p ≤ P ∧ p ≤ p₀ ∧ P₀ ≤ P ∧
      ∀ E ∈ closure (band d e₂), p ≤ (rFree d E).im ∧ ‖rFree d E‖ ≤ P := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨hbc, hbim, -, -⟩ := Shells.free_boundary (d := d) hd2
  obtain ⟨-, hρ, -, -⟩ := Shells.energy_density (d := d) hd2
  have hKU := Shells.band_subset_bottom hd he₂
  have hK := band_closure_compact d e₂
  have hc := hbc.mono hKU
  obtain ⟨P₁, hP₁⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨p₁, hp₁, hb⟩ : ∃ p₁ > 0, ∀ E ∈ closure (band d e₂), p₁ ≤ (rFree d E).im := by
    rcases (closure (band d e₂)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun E hE => by rw [h] at hE; exact hE.elim⟩
    · obtain ⟨E₀, hE₀, hmin⟩ := hK.exists_isMinOn h (Complex.continuous_im.comp_continuousOn hc)
      refine ⟨(rFree d E₀).im, ?_, fun E hE => hmin hE⟩
      rw [hbim E₀ (hKU hE₀)]
      exact mul_pos Real.pi_pos (hρ E₀ (hKU hE₀))
  refine ⟨min p₀ p₁, max (max P₀ P₁) (min p₀ p₁), lt_min hp₀ hp₁, le_max_right _ _, min_le_left _ _,
    (le_max_left _ _).trans (le_max_left _ _), fun E hE => ⟨(min_le_right _ _).trans (hb E hE), ?_⟩⟩
  exact (hP₁ E hE).trans ((le_max_right _ _).trans (le_max_left _ _))

/-- For `ε > 0` all error terms together are at most `ε` for a small parameter `ε₁ > 0`. -/
theorem exists_small (C c ε₀ ε : ℝ) (hε₀ : 0 < ε₀) (hε : 0 < ε) :
    ∃ ε₁ > 0, ε₁ ≤ ε₀ ∧ C * (√(2 * ε₁) + 2 * ε₁) + ε₁ + c * ε₁ + 2 * ε₁ ≤ ε := by
  have hcont : Continuous fun e : ℝ => C * (√(2 * e) + 2 * e) + e + c * e + 2 * e := by fun_prop
  have h0 : Tendsto (fun e : ℝ => C * (√(2 * e) + 2 * e) + e + c * e + 2 * e) (𝓝[>] 0) (𝓝 0) := by
    have h := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  have h1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Set.Ioc 0 ε₀ := Ioc_mem_nhdsGT hε₀
  obtain ⟨e, he, he1⟩ := ((h0.eventually (Iic_mem_nhds hε)).and h1).exists
  exact ⟨e, he1.1, he1.2, he⟩

/-- If the height `η` is small and `L ≥ η⁻¹⁰`, then the number `m` with `L = 4^{20m}` is large. -/
theorem scale_large {m M₀ : ℕ} {η : ℝ} (hη : 0 < η) (hη₀ : η < ((4 : ℝ) ^ (2 * M₀))⁻¹)
    (hL : η⁻¹ ^ 10 ≤ (sideLength m : ℝ)) : M₀ ≤ m := by
  by_contra h
  have h1 : (4 : ℝ) ^ (2 * M₀) < η⁻¹ := (lt_inv_comm₀ hη (by positivity)).1 hη₀
  have h2 : ((4 : ℝ) ^ (2 * M₀)) ^ 10 < η⁻¹ ^ 10 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  have h3 : (sideLength m : ℝ) = (4 : ℝ) ^ (20 * m) := by
    unfold sideLength
    push_cast
    rfl
  rw [h3] at hL
  rw [← pow_mul] at h2
  have h4 : (4 : ℝ) ^ (20 * m) ≤ (4 : ℝ) ^ (2 * M₀ * 10) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

/-- For `0 < η ≤ 1`, `0 < p ≤ s` and `L ≥ η⁻¹⁰` the error of the change of the frequency by `2π / L` is at
most `ε` if `η ≤ ε p³ / (32π(d + 1))`. -/
theorem change_small {η p s ε L : ℝ} {d : ℕ} (hη : 0 < η) (hη1 : η ≤ 1) (hp : 0 < p) (hs : p ≤ s)
    (hL : η⁻¹ ^ 10 ≤ L) (hε : η ≤ ε * p ^ 3 / (32 * Real.pi * (d + 1))) :
    η * (2 * Real.pi / L * (16 * d / (η * s) ^ 3)) ≤ ε := by
  have hpi := Real.pi_pos
  have hs0 : 0 < s := hp.trans_le hs
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h1 : 1 / L ≤ η ^ 10 := by
    rw [div_le_iff₀ hL0]
    calc (1 : ℝ) = η ^ 10 * η⁻¹ ^ 10 := by rw [← mul_pow, mul_inv_cancel₀ hη.ne', one_pow]
      _ ≤ η ^ 10 * L := mul_le_mul_of_nonneg_left hL (by positivity)
  have h2 : 1 / s ^ 3 ≤ 1 / p ^ 3 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hs 3)
  have h3 : η ^ 8 ≤ η := by
    calc η ^ 8 = η ^ 7 * η := by ring
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right (pow_le_one₀ hη.le hη1) hη.le
      _ = η := one_mul _
  calc η * (2 * Real.pi / L * (16 * d / (η * s) ^ 3)) =
        32 * Real.pi * d * (1 / L) * (1 / s ^ 3) / η ^ 2 := by field_simp; ring
    _ ≤ 32 * Real.pi * d * η ^ 10 * (1 / p ^ 3) / η ^ 2 := by gcongr
    _ = 32 * Real.pi * d * η ^ 8 / p ^ 3 := by field_simp
    _ ≤ 32 * Real.pi * (d + 1) * η / p ^ 3 := by
        gcongr
        linarith
    _ ≤ ε := by
        rw [le_div_iff₀ (by positivity)] at hε
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- The coordinates of the frequency in (3.11) are at most one for small `g`. -/
theorem frequency_small {g η s α α₀ P B κ : ℝ} {ξ : Vec d} (hg : 0 < g) (hgκ : g ≤ κ) (hη1 : η ≤ 1)
    (hs : 0 ≤ s) (hsP : s ≤ P) (hα₀ : 0 < α₀) (hα : α₀ ≤ α) (hξ : ‖ξ‖ ≤ B)
    (hκ : κ * (√(2 * P / α₀) * |B|) ≤ 1) (j : Fin d) : |g * √(2 * η * s / α) * ξ j| ≤ 1 := by
  have hα0 : 0 < α := hα₀.trans_le hα
  have h1 : √(2 * η * s / α) ≤ √(2 * P / α₀) := by
    refine Real.sqrt_le_sqrt (div_le_div₀ (by linarith) ?_ hα₀ hα)
    nlinarith
  have h2 : |ξ j| ≤ |B| := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le ξ j).trans (hξ.trans (le_abs_self B))
  rw [abs_mul, abs_mul, abs_of_pos hg, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  refine le_trans ?_ hκ
  exact mul_le_mul hgκ (mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (hg.le.trans hgκ)

/-- The limit (3.11), that is the proposition `PhysicalRowLimit`, from the output `DampedWalk` of
the construction. -/
theorem row_limit_of_damped (d : ℕ) (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hwalk : DampedWalk d e₂) : PhysicalRowLimit d e₂ := by
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨p₀, P₀, a, hp₀, -, ha, hdamped⟩ := hwalk
  obtain ⟨hbc, hbim, -, hbv⟩ := Shells.free_boundary (d := d) hd2
  obtain ⟨-, hρ, -, -⟩ := Shells.energy_density (d := d) hd2
  obtain ⟨-, hσ0, hσ⟩ := Shells.velocity_density (d := d) hd2
  have hKU := Shells.band_subset_bottom hd he₂
  obtain ⟨p, P, hp, hpP, hpp₀, hPP₀, hb⟩ := boundary_bounds hd he₂ p₀ P₀ hp₀
  obtain ⟨C, hC, ε₀, hε₀, hrow⟩ := torus_row_bound d p P hp hpP
  have hP0 : 0 < P := hp.trans_le hpP
  have hpi := Real.pi_pos
  intro ε hε B α₀ α₁ hα₀
  obtain ⟨ε₁, hε₁, hε₁₀, hsmall⟩ := exists_small C (1 / p ^ 2 + 1) ε₀ ε hε₀ hε
  obtain ⟨κ₁, hκ₁, hlimit⟩ := walk_limit hd1 (Shells.bottom d) isOpen_Ioo (closure (band d e₂))
    (band_closure_compact d e₂) hKU (rho0 d) (Shells.velocityDensity d) hρ hσ (fun E hE => (hσ0 E hE).le) (rFree d)
    hbc hbim hbv p P hp B α₀ α₁ hα₀ ε₁ hε₁
  obtain ⟨κ₂, hκ₂, hscale⟩ := hdamped ε₁ hε₁
  obtain ⟨err, herr, hcomp⟩ := Bridge.torus_lattice_mean hd1 (a * p) (mul_pos ha hp)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (herr.eventually (Iic_mem_nhds (mul_pos hε₁ hp)))
  obtain ⟨κ, hκ, hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩ : ∃ κ > 0, κ ≤ 1 ∧ κ ≤ κ₁ ∧ κ ≤ κ₂ ∧
      κ ≤ ((4 : ℝ) ^ (2 * M₀))⁻¹ ∧ κ ≤ ε₁ * p ^ 3 / (32 * Real.pi * (d + 1)) ∧ κ ≤ P⁻¹ ∧
      κ ≤ (√(2 * P / α₀) * |B| + 1)⁻¹ := by
    refine ⟨min 1 (min κ₁ (min κ₂ (min ((4 : ℝ) ^ (2 * M₀))⁻¹ (min (ε₁ * p ^ 3 / (32 * Real.pi * (d + 1)))
      (min P⁻¹ (√(2 * P / α₀) * |B| + 1)⁻¹))))), ?_, ?_⟩
    · have : 0 < √(2 * P / α₀) * |B| + 1 := by positivity
      simp only [gt_iff_lt, lt_min_iff]
      exact ⟨one_pos, hκ₁, hκ₂, by positivity, by positivity, by positivity, by positivity⟩
    · have h := le_refl (min 1 (min κ₁ (min κ₂ (min ((4 : ℝ) ^ (2 * M₀))⁻¹ (min (ε₁ * p ^ 3 / (32 * Real.pi * (d + 1)))
        (min P⁻¹ (√(2 * P / α₀) * |B| + 1)⁻¹))))))
      simpa only [le_min_iff] using h
  refine ⟨κ, hκ, ?_⟩
  intro g η E α ξ hg hgκ hη hηg hE hξ hα hα₁
  have hEK : E ∈ closure (band d e₂) := subset_closure hE
  obtain ⟨hζ, hζP⟩ := hb E hEK
  have hg1 : g ≤ 1 := hgκ.le.trans hk1
  have hg2 : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
  have hηκ : η < κ := hηg.trans_le (mul_le_of_le_one_right hκ.le hg2)
  have hη1 : η ≤ 1 := hηκ.le.trans hk1
  have hζ0 : 0 < (rFree d E).im := hp.trans_le hζ
  have hζP' : (rFree d E).im ≤ P := (Complex.im_le_norm _).trans hζP
  have hzim : ((E : ℂ) + η * rFree d E).im = η * (rFree d E).im := by simp
  have hz1 : η * (rFree d E).im ≤ 1 := by
    calc η * (rFree d E).im ≤ P⁻¹ * P := mul_le_mul (hηκ.le.trans hk6) hζP' hζ0.le (by positivity)
      _ = 1 := inv_mul_cancel₀ hP0.ne'
  obtain ⟨m, hm, ham, hL, Ω, _, μ, V, A, r, Good, r₀, hμ, hV, hmap, hGood, hbad, hA, hfix, hr₀, hr₀P, hloss, hpoint⟩ :=
    hscale g η E hg (hgκ.trans_le hk3) hη (hηg.trans_le (mul_le_mul_of_nonneg_right hk3 (sq_nonneg g))) hE
  have hmM : M₀ ≤ m := scale_large hη (hηκ.trans_le hk4) hL
  have hL2 : 2 ≤ sideLength m := by
    unfold sideLength
    calc 2 ≤ 4 ^ 1 := by norm_num
      _ ≤ 4 ^ (20 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨k, hk⟩ := exists_grid hL2 (fun j => g * √(2 * η * (rFree d E).im / α) * ξ j)
    (frequency_small hg hgκ.le hη1 hζ0.le hζP' hα₀ hα hξ (by
      have h0 : 0 ≤ √(2 * P / α₀) * |B| := by positivity
      calc κ * (√(2 * P / α₀) * |B|) ≤ (√(2 * P / α₀) * |B| + 1)⁻¹ * (√(2 * P / α₀) * |B| + 1) :=
            mul_le_mul hk7 (by linarith) h0 (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)))
  obtain ⟨hwalk1, hwalk2⟩ := hlimit (sideLength m) g η E α (g ^ 2 / 3 + η) r₀ ξ k hg (hgκ.trans_le hk2) hη
    (hηg.trans_le (mul_le_mul_of_nonneg_right hk2 (sq_nonneg g))) hEK hξ hα hα₁ rfl hL hfix (hpp₀.trans hr₀)
    (hr₀P.trans hPP₀) hk
  rw [← Shells.drude_eq hd2 (hKU hEK)] at hwalk1
  have hα0 : 0 < α := hα₀.trans_le hα
  have hD : 0 ≤ drude d E := by
    rw [Shells.drude_eq hd2 (hKU hEK)]
    have := hσ0 E (hKU hEK)
    positivity
  set c : ℝ := 1 / (1 + drude d E * ‖ξ‖ ^ 2 / α) with hc
  have hc1 : |c| ≤ 1 := by
    have h : 0 ≤ drude d E * ‖ξ‖ ^ 2 / α := by positivity
    rw [hc, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  have htorus := hrow m g ε₁ η E c r₀ (rFree d E) k Ω μ V A r Good hε₁ hε₁₀ hη hη1 (hpp₀.trans hr₀) (hr₀P.trans hPP₀)
    hζ hζP hwalk2 hc1 hwalk1 hfix hV hmap hGood hbad hA (hloss _ (mul_pos hη hζ0))
    (hpoint.mono fun ω h hω => (h hω).mono hpp₀ hPP₀)
  have hcompare := hcomp m hm g ⟨hg.le, hg1⟩ (E + η * rFree d E) (by
      rw [hzim]
      calc a * p / 4 ^ m = a / 4 ^ m * p := by ring
        _ ≤ η * (rFree d E).im := mul_le_mul ham hζ hp.le hη.le) (by rwa [hzim])
    (fun x => Complex.exp (Complex.I * (dotSite (gridVec k) x : ℂ))) (norm_phase_le (gridVec k))
    (((rFree d E).im : ℂ) * (c : ℂ))
  have hsum (U : OAI.Anderson.TorusConfiguration d m) : ‖Bridge.torusSum g (E + η * rFree d E)
      (fun x => Complex.exp (Complex.I * (dotSite (gridVec k) x : ℂ))) U - ((rFree d E).im : ℂ) * (c : ℂ)‖ =
      (rFree d E).im * ‖phaseRow η (η * rFree d E) k (shiftedPotential g E U) 0 - (c : ℂ)‖ := by
    rw [torusSum_phase, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hζ0.le]
  simp_rw [hsum] at hcompare
  rw [integral_const_mul] at hcompare
  have hlattice := lattice_row_bound hd0 g E hη hζ0 hz1 (k := (g * √(2 * η * (rFree d E).im / α)) • ξ) (k' := gridVec k)
    (δ := 2 * Real.pi / (sideLength m : ℝ)) (by positivity) (fun j => by simpa [gridVec] using hk j) (c : ℂ)
  have hchange := change_small (d := d) hη hη1 hp hζ hL (hηκ.le.trans hk5)
  have herrm : (rFree d E).im⁻¹ * err m ≤ ε₁ := by
    rw [inv_mul_le_iff₀ hζ0]
    calc err m ≤ ε₁ * p := hM₀ m hmM
      _ ≤ (rFree d E).im * ε₁ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hζ hε₁.le
  have hmid := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.1 (abs_le.1 hcompare).2) (inv_nonneg.2 hζ0.le)
  rw [mul_add, inv_mul_cancel_left₀ hζ0.ne'] at hmid
  refine le_trans hlattice ?_
  linarith

end AndersonDiffusion.Walk
