-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Main
public import AndersonDiffusion.Proofs.Spatial

/-!
# Three consequences of the main theorems

* The remark after Theorem 1.1: a bound for all small `g` and all `T ≥ M g⁻²`. Otherwise some sequence would contradict
  the theorem.
* The first sentence of Theorem 1.2(1): at small disorder `g > 0` every fixed quantile is of order `√T`. The limits
  (1.8) and (1.9) say that
  almost no mass is at distances much smaller or much larger than `√T`. So a quantile of the Euclidean distance `|x|` at
  a fixed level strictly between 0 and 1 lies between two constant multiples of `√T`.
* The remark after Theorem 1.2: at small disorder `g > 0` the averaged mean-square displacement of the packet is
  `o(T²)`.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- **The remark after Theorem 1.1.** Let `d ≥ 3` and `0 < e₂ < 1/100`. For every nonzero filter, every
bounded continuous real `f` and every `ε > 0` there are `g' > 0` and `M > 0` such that the expectation in
(1.6) is below `ε` for all `g ∈ (0, g')` and all `T ≥ M g⁻²`. -/
theorem theorem_1_1_uniform (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (F : ℝ → ℂ)
    (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) (f : Vec d → ℝ) (hf : Continuous f) (hb : ∃ C, ∀ y, |f y| ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g' > 0, ∃ M > 0, ∀ g T : ℝ, 0 < g → g < g' → M * (g ^ 2)⁻¹ ≤ T →
      ∫ ω, |∫ y, f y ∂quenchedLaw g F T ω - ∫ y, f y ∂limitLaw d e₂ F| ∂disorder d < ε := by
  by_contra! hno
  have hseq : ∀ n : ℕ, ∃ g T : ℝ, 0 < g ∧ g < 1 / ((n : ℝ) + 1) ∧ ((n : ℝ) + 1) * (g ^ 2)⁻¹ ≤ T ∧
      ε ≤ ∫ ω, |∫ y, f y ∂quenchedLaw g F T ω - ∫ y, f y ∂limitLaw d e₂ F| ∂disorder d := fun n =>
    hno _ (by positivity) _ (by positivity)
  choose g T hgpos hgsmall hT hlarge using hseq
  have hg : Tendsto g atTop (𝓝 0) :=
    squeeze_zero (fun n => (hgpos n).le) (fun n => (hgsmall n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hTg : Tendsto (fun n => T n * g n ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have h := mul_le_mul_of_nonneg_right (hT n) (sq_nonneg (g n))
    rw [inv_mul_cancel_right₀ (pow_ne_zero 2 (hgpos n).ne')] at h
    linarith
  have hlim := (((theorem_1_1 hd e₂ he₂ F hF hF0 g T hgpos hg hTg).2.2 f hf hb).2.1).eventually (gt_mem_nhds hε)
  obtain ⟨n, hn⟩ := hlim.exists
  exact absurd hn (not_lt.2 (hlarge n))

/-- `m` is a quantile of the Euclidean distance `|x|` at the level `q` for the weights `p`: the mass of `{|x| < m}` is
at most `q`, and the mass of `{|x| ≤ m}` is at least `q`. -/
def IsDistanceQuantile (p : Site d → ℝ) (q m : ℝ) : Prop :=
  siteMass p {x | ‖sitePoint x‖ < m} ≤ q ∧ q ≤ siteMass p {x | ‖sitePoint x‖ ≤ m}

theorem IsLaw.siteMass_mono {p : Site d → ℝ} (hp : IsLaw p) {D D' : Set (Site d)} (h : D ⊆ D') :
    siteMass p D ≤ siteMass p D' :=
  (hp.2.summable.indicator D).tsum_le_tsum
    (fun x => Set.indicator_le_indicator_of_subset h (fun y => hp.1 y) x) (hp.2.summable.indicator D')

theorem IsLaw.siteMass_add_compl {p : Site d → ℝ} (hp : IsLaw p) (D : Set (Site d)) :
    siteMass p D + siteMass p Dᶜ = 1 := by
  unfold siteMass
  rw [← (hp.2.summable.indicator D).tsum_add (hp.2.summable.indicator Dᶜ), ← hp.2.tsum_eq]
  exact tsum_congr fun x => congrFun (Set.indicator_self_add_compl D p) x

/-- For a probability law on the sites: if the mass outside of the distances from `r` to `R` is less than `q`
and less than `1 - q`, then every quantile at the level `q` lies between `r` and `R`. -/
theorem IsDistanceQuantile.mem_Icc {p : Site d → ℝ} (hp : IsLaw p) {q m r R ε : ℝ}
    (hout : siteMass p {x | ‖sitePoint x‖ ∉ Set.Icc r R} ≤ ε) (hq : ε < q) (hq' : ε < 1 - q)
    (hm : IsDistanceQuantile p q m) : m ∈ Set.Icc r R := by
  constructor
  · by_contra hlt
    have h := hp.siteMass_mono (D := {x | ‖sitePoint x‖ ≤ m}) (D' := {x | ‖sitePoint x‖ ∉ Set.Icc r R})
      fun x (hx : ‖sitePoint x‖ ≤ m) hmem => hlt (hmem.1.trans hx)
    linarith [hm.2]
  · by_contra hlt
    have h := hp.siteMass_mono (D := {x | ‖sitePoint x‖ < m}ᶜ) (D' := {x | ‖sitePoint x‖ ∉ Set.Icc r R})
      fun x hx hmem => hx (hmem.2.trans_lt (not_le.1 hlt))
    linarith [hm.1, hp.siteMass_add_compl {x | ‖sitePoint x‖ < m}]

theorem finite_distance_le (r : ℝ) : {x : Site d | ‖sitePoint x‖ ≤ r}.Finite :=
  ((isCompact_closedBall (0 : Site d) r).finite_of_discrete).subset fun x (hx : ‖sitePoint x‖ ≤ r) => by
    simpa using (Spatial.norm_le_norm_sitePoint x).trans hx

/-- Every probability law on the sites has a quantile of the distance at every level strictly between 0 and 1. -/
theorem IsLaw.exists_quantile {p : Site d → ℝ} (hp : IsLaw p) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ m, IsDistanceQuantile p q m := by
  -- a finite set of sites has more mass than `q`, so a ball has
  obtain ⟨s, hs⟩ := (hp.2.eventually (lt_mem_nhds hq.2)).exists
  have hne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact absurd hs (by simpa using hq.1.le)
  obtain ⟨x₁, -, hx₁⟩ := s.exists_max_image (fun x => ‖sitePoint x‖) hne
  have hbig : q ≤ siteMass p {x | ‖sitePoint x‖ ≤ ‖sitePoint x₁‖} := by
    refine hs.le.trans (le_trans (le_of_eq ?_) ((hp.2.summable.indicator _).sum_le_tsum s
      fun x _ => Set.indicator_nonneg (fun y _ => hp.1 y) x))
    exact Finset.sum_congr rfl fun x hx =>
      (Set.indicator_of_mem (s := {y | ‖sitePoint y‖ ≤ ‖sitePoint x₁‖}) (hx₁ x hx) p).symm
  -- the smallest such ball
  let A : Set (Site d) := {x | ‖sitePoint x‖ ≤ ‖sitePoint x₁‖ ∧ q ≤ siteMass p {y | ‖sitePoint y‖ ≤ ‖sitePoint x‖}}
  have hA : A.Finite := (finite_distance_le ‖sitePoint x₁‖).subset fun x hx => hx.1
  obtain ⟨x₀, hx₀, hmin⟩ := hA.exists_minimalFor (fun x => ‖sitePoint x‖) A ⟨x₁, le_rfl, hbig⟩
  refine ⟨‖sitePoint x₀‖, ?_, hx₀.2⟩
  rcases Set.eq_empty_or_nonempty {x : Site d | ‖sitePoint x‖ < ‖sitePoint x₀‖} with hempty | hnonempty
  · rw [hempty]
    simpa [siteMass] using hq.1.le
  have hfin : {x : Site d | ‖sitePoint x‖ < ‖sitePoint x₀‖}.Finite :=
    (finite_distance_le ‖sitePoint x₀‖).subset fun x (hx : _ < _) => hx.le
  obtain ⟨x₂, hx₂, hmax⟩ := hfin.exists_maximalFor (fun x => ‖sitePoint x‖) _ hnonempty
  have hle : ∀ x : Site d, ‖sitePoint x‖ < ‖sitePoint x₀‖ → ‖sitePoint x‖ ≤ ‖sitePoint x₂‖ := fun x hx =>
    (le_total ‖sitePoint x‖ ‖sitePoint x₂‖).elim id fun h => hmax hx h
  refine (hp.siteMass_mono fun x hx => hle x hx).trans (not_lt.1 fun hlt => ?_)
  have hmem : x₂ ∈ A := ⟨(le_of_lt hx₂).trans hx₀.1, hlt.le⟩
  exact absurd (hmin hmem (le_of_lt hx₂)) (not_le.2 hx₂)

/-- **Theorem 1.2(1), first sentence.** Let `d ≥ 3` and `0 < e₂ < 1/100`. There is a threshold `gd > 0` such
that for `0 < g < gd`, for every nonzero filter and every level `q` strictly between 0 and 1, all quantiles at
the level `q` of the Abel average with `η = 1/T` and of the Cesàro average over `[0,T]` lie between `a √T` and
`a⁻¹ √T` for all large `T`, with a number `a > 0` that does not depend on `T`. Quantiles exist by
`IsLaw.exists_quantile`. -/
theorem theorem_1_2_1_quantiles (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) :
    ∃ gd > 0, ∀ g, 0 < g → g < gd → ∀ F : ℝ → ℂ, IsFilter d e₂ F → F ≠ 0 → ∀ q ∈ Set.Ioo (0 : ℝ) 1,
      ∃ a > 0, ∀ᶠ T in atTop,
        (∀ m, IsDistanceQuantile (abelLaw (d := d) g F T⁻¹) q m → m ∈ Set.Icc (a * √T) (a⁻¹ * √T)) ∧
          ∀ m, IsDistanceQuantile (cesaroLaw (d := d) g F T) q m → m ∈ Set.Icc (a * √T) (a⁻¹ * √T) := by
  obtain ⟨gd, hgd, c, hc, hmain⟩ := theorem_1_2_corollary_6_1 hd e₂ he₂
  refine ⟨gd, hgd, fun g hg hlt F hF hF0 q hq => ?_⟩
  obtain ⟨⟨-, habelLaw, hcesaroLaw⟩, ⟨habel, hcesaro⟩, -⟩ := (hmain g hg hlt).1 F hF hF0
  have hε : 0 < min q (1 - q) / 2 := half_pos (lt_min hq.1 (sub_pos.2 hq.2))
  have hεq : min q (1 - q) / 2 < q := by linarith [min_le_left q (1 - q)]
  have hεq' : min q (1 - q) / 2 < 1 - q := by linarith [min_le_right q (1 - q)]
  obtain ⟨a₁, ha₁, h₁⟩ := habel _ hε
  obtain ⟨a₂, ha₂, h₂⟩ := hcesaro _ hε
  have ha : 0 < min a₁ a₂ / 2 := half_pos (lt_min ha₁ ha₂)
  refine ⟨min a₁ a₂ / 2, ha, ?_⟩
  have h₁' := tendsto_inv_atTop_nhdsGT_zero.eventually (h₁ _ ha (by linarith [min_le_left a₁ a₂]))
  have h₂' := h₂ _ ha (by linarith [min_le_right a₁ a₂])
  filter_upwards [h₁', h₂', eventually_gt_atTop (0 : ℝ)] with T hT₁ hT₂ hT
  have hroot : 0 < √T := Real.sqrt_pos.2 hT
  have hset : ∀ x : Site d, ‖sitePoint x‖ / √T ∈ Set.Icc (min a₁ a₂ / 2) (min a₁ a₂ / 2)⁻¹ ↔
      ‖sitePoint x‖ ∈ Set.Icc (min a₁ a₂ / 2 * √T) ((min a₁ a₂ / 2)⁻¹ * √T) := fun x => by
    rw [Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hroot, div_le_iff₀ hroot]
  have hset' : ∀ x : Site d, √T⁻¹ * ‖sitePoint x‖ = ‖sitePoint x‖ / √T := fun x => by
    rw [Real.sqrt_inv, inv_mul_eq_div]
  simp only [hset', hset] at hT₁
  simp only [hset] at hT₂
  exact ⟨fun m hm => hm.mem_Icc (habelLaw _ (inv_pos.2 hT)) hT₁ hεq hεq',
    fun m hm => hm.mem_Icc (hcesaroLaw T hT) hT₂ hεq hεq'⟩

/-- For a test function `F` and at every time `T > 0` the second moment of the packet in the direction `l` is
finite for every disorder `ω`, and it is integrable in `ω`. -/
theorem second_moment_exists (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F) (l : Fin d) (T : ℝ) (hT : 0 < T) :
    (∀ ω : Disorder d, Summable fun x : Site d => (x l : ℝ) ^ 2 * ‖wave g F T ω x‖ ^ 2) ∧
      Integrable (fun ω : Disorder d => ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F T ω x‖ ^ 2) (disorder d) := by
  obtain ⟨K, hK, h⟩ := drude_second_vs_mean g F hF l
  refine ⟨fun ω => (h ω T).2.1, Integrable.of_bound (Measurable.tsum fun x =>
    ((drude_wave_measurable g T hF x).norm.pow_const 2).const_mul _).aestronglyMeasurable
      (T ^ 2 * (K / T * (4 * K + K / T) + (2 * K) ^ 2)) (.of_forall fun ω => ?_)⟩
  have hmean : ‖drudeMean (hamiltonian g ω) l (filterOp F (hamiltonian g ω) (delta 0)) T‖ ^ 2 ≤ (2 * K) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) ((drude_norm_mean_le (hamiltonian_isSelfAdjoint g ω) l _ T).trans
      (by linarith [(h ω T).1])) 2
  have hclose := (abs_le.1 ((h ω T).2.2 hT)).2
  rw [Real.norm_of_nonneg (tsum_nonneg fun x => by positivity)]
  have hsum : (T ^ 2)⁻¹ * ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F T ω x‖ ^ 2 ≤
      K / T * (4 * K + K / T) + (2 * K) ^ 2 := by linarith
  rwa [inv_mul_le_iff₀ (pow_pos hT 2)] at hsum

/-- **The remark after Theorem 1.2.** Let `d ≥ 3` and `0 < e₂ < 1/100`. There is a threshold `gd > 0` such
that for `0 < g < gd` and for every filter the averaged mean-square displacement of the packet is `o(T²)`: the
second moments in the `d` coordinate directions, divided by `T²`, tend to zero. So no part of the packet moves
ballistically. The sums over the sites converge and the integrals over the disorder exist for every `T > 0`.
The factor `1/m_λ` of the paper does not depend on `T` and is left out. -/
theorem remark_1_2_no_ballistic (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) :
    ∃ gd > 0, ∀ g, 0 < g → g < gd → ∀ F : ℝ → ℂ, IsFilter d e₂ F →
      (∀ (l : Fin d) (T : ℝ), 0 < T →
        (∀ ω : Disorder d, Summable fun x : Site d => (x l : ℝ) ^ 2 * ‖wave g F T ω x‖ ^ 2) ∧
          Integrable (fun ω : Disorder d => ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F T ω x‖ ^ 2) (disorder d)) ∧
      Tendsto (fun T : ℝ => (T ^ 2)⁻¹ * ∑ l : Fin d, ∫ ω, ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F T ω x‖ ^ 2
        ∂disorder d) atTop (𝓝 0) := by
  obtain ⟨gd, hgd, c, hc, hmain⟩ := theorem_1_2_corollary_6_1 hd e₂ he₂
  refine ⟨gd, hgd, fun g hg hlt F hF => ⟨second_moment_exists g F hF.toIsTestFunction, ?_⟩⟩
  have hdir : ∀ l : Fin d, Tendsto (fun T : ℝ => (T ^ 2)⁻¹ *
      ∫ ω, ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F T ω x‖ ^ 2 ∂disorder d) atTop (𝓝 0) := fun l => by
    obtain ⟨-, ⟨m, hm, -⟩, hzero⟩ := (hmain g hg hlt).2.1 l
    have hlim := eq_7_2_ballistic g F hF.toIsTestFunction l m hm
    have hint : ∫ p in {p : ℝ × ℝ | p.1 = p.2}, ‖F p.2‖ ^ 2 ∂m = 0 := by
      refine setIntegral_eq_zero_of_ae_eq_zero ?_
      have hnull : ∀ᵐ p ∂m, ¬(p.1 = p.2 ∧ p.2 ∈ band d e₂) := by
        rw [ae_iff]
        simpa only [not_not] using hzero m hm
      filter_upwards [hnull] with p hp hdiag
      have hF0 : F p.2 = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hp ⟨hdiag, hF.support hmem⟩
      simp [hF0]
    rwa [hint] at hlim
  simpa [Finset.mul_sum] using tendsto_finset_sum Finset.univ fun l _ => hdir l

end AndersonDiffusion
