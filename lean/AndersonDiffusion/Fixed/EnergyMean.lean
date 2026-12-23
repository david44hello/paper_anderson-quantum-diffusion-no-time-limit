-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Bridge.TorusMean
public import AndersonDiffusion.Fixed.TorusBound
public import AndersonDiffusion.Proofs.Spatial
public import QuantumEscape.UnitRatio_v001

/-!
# Proposition 5.4: the limit (5.1) for the dampings `u/4^m`

The bound on the torus is carried to the lattice and integrated over a compact part of the band.
The result is (5.1) along the values `η = u/4^m`. The constants are chosen in the order `ε`, level
`M`, late loss `θ`, constant `C`, split `h`, radius `a`, volume `m`.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Fixed

open MeasureTheory Filter Topology Set
open OAI.Anderson (Torus sideLength torusLaw)
open AndersonAC.SolS9Inf (rootRepresentative)

variable {d : ℕ}

theorem eta_eq (g : ℝ) (m : ℕ) : IV.eta g m = IV.u g * (1 / 4) ^ m := by
  rw [IV.eta_unit]
  rw [div_pow, one_pow, one_div, div_eq_mul_inv]

theorem eta_tendsto (g : ℝ) : Tendsto (IV.eta g) atTop (𝓝 0) := by
  simp_rw [funext (eta_eq g)]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul (IV.u g)

theorem rate_tendsto {g : ℝ} (hg : 0 < g) (d : ℕ) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun m => IV.rate d m q 1 / IV.eta g m) atTop (𝓝 0) := by
  have hu : 0 < IV.u g := by unfold IV.u; positivity
  have h := (AndersonAC.SolS78.abort_bound_tendsto_proof (d + 1) q 1 hq zero_le_one).div_const (IV.u g)
  rw [zero_div] at h
  refine squeeze_zero (fun m => ?_) (fun m => ?_) h
  · have := IV.eta_pos hg m
    unfold IV.rate
    positivity
  · change _ ≤ IV.rate (d + 1) m q 1 / IV.u g
    rw [IV.eta_unit]
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (IV.pay d m q 1 zero_le_one) hu.le

/-- Every small positive rate lies between two consecutive heights. -/
theorem choose_scale {g : ℝ} (hg : 0 < g) (m₁ : ℕ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ m ≥ m₁, IV.eta g m ≤ η ∧ η ≤ 4 * IV.eta g m := by
  have hpos := IV.eta_pos hg m₁
  filter_upwards [Ioo_mem_nhdsGT hpos] with η hη
  have hex : ∃ m, IV.eta g m ≤ η := ((eta_tendsto g).eventually (ge_mem_nhds hη.1)).exists
  classical
  have hu : 0 < IV.u g := by unfold IV.u; positivity
  have hanti : ∀ k ≤ m₁, IV.eta g m₁ ≤ IV.eta g k := fun k hk => by
    rw [eta_eq, eta_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk) hu.le
  have hlarge : m₁ < Nat.find hex := by
    by_contra h
    exact absurd ((hanti _ (not_lt.1 h)).trans (Nat.find_spec hex)) (not_le.2 hη.2)
  refine ⟨Nat.find hex, hlarge.le, Nat.find_spec hex, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
  have h := Nat.find_min hex (show k < Nat.find hex by omega)
  rw [hk, eta_eq, pow_succ]
  rw [eta_eq] at h
  linarith

/-- A set `D` of lattice sites near or far from the origin on the scale `s⁻½`, for `s > 0`: if the Euclidean
norm of each site of `D` is below `a s⁻½` or above `(2a)⁻¹ s⁻½`, then for each site of `D` all coordinates are
at most `⌊a s⁻½⌋` in absolute value, or one of them is at least `(2ad)⁻¹ s⁻½`. -/
theorem site_split (hd : 1 ≤ d) {s a : ℝ} (hs : 0 < s) {D : Set (Site d)}
    (hD : ∀ x ∈ D, √s * ‖sitePoint x‖ < a ∨ (2 * a)⁻¹ < √s * ‖sitePoint x‖) (x : Site d) (hx : x ∈ D) :
    (∀ l, |(x l : ℝ)| ≤ (⌊a / √s⌋₊ : ℕ)) ∨ ∃ l, (2 * a * d * √s)⁻¹ ≤ |(x l : ℝ)| := by
  have hq : 0 < √s := Real.sqrt_pos.2 hs
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rcases hD x hx with h | h
  · refine Or.inl fun l => ?_
    have h1 : |(x l : ℝ)| ≤ a / √s := by
      rw [le_div_iff₀ hq]
      have h2 : |(x l : ℝ)| ≤ ‖sitePoint x‖ := by
        rw [← Int.norm_eq_abs]
        exact (norm_le_pi_norm x l).trans (Spatial.norm_le_norm_sitePoint x)
      nlinarith
    have h3 : |(x l : ℝ)| = ((x l).natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h3] at h1 ⊢
    exact_mod_cast Nat.le_floor h1
  · right
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨l, hl⟩ := Finite.exists_max fun l => ‖x l‖
    refine ⟨l, ?_⟩
    rw [← Int.norm_eq_abs]
    refine le_trans ?_ ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hl)
    have h1 := Spatial.norm_sitePoint_le x
    have h2 : (2 * a)⁻¹ ≤ √s * (d * ‖x‖) := h.le.trans (mul_le_mul_of_nonneg_left h1 hq.le)
    calc (2 * a * d * √s)⁻¹ = (2 * a)⁻¹ * (d * √s)⁻¹ := by rw [← mul_inv]; ring
      _ ≤ √s * (d * ‖x‖) * (d * √s)⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ‖x‖ := by field_simp

/-- The volume beats the near radius. -/
theorem volume_small (hd : 1 ≤ d) {g a : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    (⌊a / √(IV.eta g m)⌋₊ : ℝ) ≤ sideLength m ∧
      (⌊a / √(IV.eta g m)⌋₊ : ℝ) ^ d * ((sideLength m : ℝ) ^ d)⁻¹ ≤ 4 * (1 / 4) ^ m := by
  set s := IV.eta g m with hsdef
  have hs : 0 < s := IV.eta_pos hg m
  have hu := IV.u_range hg hg1
  have hs1 : s ≤ 1 := by
    rw [hsdef, eta_eq]
    calc IV.u g * (1 / 4) ^ m ≤ 1 * 1 :=
          mul_le_mul hu.2 (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have h1 : (⌊a / √s⌋₊ : ℝ) ≤ 4 * 4 ^ m := by
    calc (⌊a / √s⌋₊ : ℝ) ≤ a / √s := Nat.floor_le (by positivity)
      _ ≤ 1 / s := by
          apply div_le_div₀ zero_le_one ha1 hs
          exact Real.le_sqrt_of_sq_le (by nlinarith)
      _ ≤ 4 * 4 ^ m := by
          rw [div_le_iff₀ hs, hsdef]
          rw [IV.eta_unit]
          have : (0 : ℝ) < 4 ^ m := by positivity
          field_simp
          linarith [hu.1]
  have hL : (sideLength m : ℝ) = 4 ^ (20 * m) := by unfold sideLength; push_cast; rfl
  have hL0 : (0 : ℝ) < sideLength m := by rw [hL]; positivity
  have h2 : (4 : ℝ) * 4 ^ m ≤ (4 * (1 / 4) ^ m) * sideLength m := by
    rw [hL, show 20 * m = m + (m + 18 * m) by ring, pow_add, pow_add]
    have e : ((1 : ℝ) / 4) ^ m * 4 ^ m = 1 := by rw [← mul_pow]; norm_num
    have h3 : (1 : ℝ) ≤ 4 ^ (18 * m) := one_le_pow₀ (by norm_num)
    have h4 : (0 : ℝ) < 4 ^ m := by positivity
    calc (4 : ℝ) * 4 ^ m = 4 * (((1 : ℝ) / 4) ^ m * 4 ^ m) * 4 ^ m := by rw [e, mul_one]
      _ ≤ 4 * (((1 : ℝ) / 4) ^ m * 4 ^ m) * 4 ^ m * 4 ^ (18 * m) := le_mul_of_one_le_right (by positivity) h3
      _ = _ := by ring
  have h5 : (4 : ℝ) * (1 / 4) ^ m ≤ 1 := by
    calc (4 : ℝ) * (1 / 4) ^ m ≤ 4 * (1 / 4) ^ 1 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm) (by norm_num)
      _ = 1 := by norm_num
  have h6 : (⌊a / √s⌋₊ : ℝ) / sideLength m ≤ 4 * (1 / 4) ^ m := by
    rw [div_le_iff₀ hL0]
    exact h1.trans h2
  refine ⟨(div_le_one hL0).1 (h6.trans h5), ?_⟩
  rw [← div_eq_mul_inv, ← div_pow]
  exact (pow_le_of_le_one (by positivity) (h6.trans h5) (by omega)).trans h6

/-- **The limit (5.1) for `η = u/4^m`.** At small disorder the integral over a compact interval in the band of the mean
of `η |G(E+iη)_{x0}|²` is small on the sites that are near or far from the origin on the scale `η^(-1/2)`. -/
theorem energy_mean (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) :
    ∃ gd > 0, gd ≤ 1 ∧ ∀ g : ℝ, 0 < g → g < gd → ∀ a₁ b₁ : ℝ, a₁ < b₁ → Icc a₁ b₁ ⊆ band d e₂ → ∀ ε > 0,
      ∃ a₀ > 0, ∀ a : ℝ, 0 < a → a < a₀ → ∀ᶠ m : ℕ in atTop, ∀ D : Set (Site d),
        (∀ x ∈ D, √(IV.eta g m) * ‖sitePoint x‖ < a ∨ (2 * a)⁻¹ < √(IV.eta g m) * ‖sitePoint x‖) →
        ∫ E in Icc a₁ b₁, ∫ ω, IV.eta g m * ∑' x : Site d, D.indicator
          (fun y => ‖green (hamiltonian g ω) (E + IV.eta g m * Complex.I) y 0‖ ^ 2) x ∂disorder d ≤ ε := by
  obtain ⟨g₁, hg₁, hg₁1, HT⟩ := torus_bound d hd e₂ he₂
  obtain ⟨g₂, hg₂, HA⟩ := Bridge.band_ac hd he₂
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, (min_le_left _ _).trans hg₁1, ?_⟩
  intro g hg hgd a₁ b₁ hab hband ε hε
  have hg1 : g ≤ 1 := (hgd.trans_le ((min_le_left _ _).trans hg₁1)).le
  obtain ⟨κ, q, hκ, hq, HT⟩ := HT g hg (hgd.trans_le (min_le_left _ _))
  have hac := HA g hg (hgd.trans_le (min_le_right _ _))
  have hu := IV.u_range hg hg1
  have hpos : ∀ m, 0 < IV.eta g m := IV.eta_pos hg
  have hlim := eta_tendsto g
  obtain ⟨err, herr, hcomp⟩ := Bridge.torus_lattice_mean (d := d) (by omega) (1 / 4) (by norm_num)
  have hcomp : Comparison d err := hcomp
  have hpi := Real.pi_pos
  set len : ℝ := b₁ - a₁ with hlen
  have hlen0 : 0 < len := sub_pos.2 hab
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  -- the choice of the constants
  obtain ⟨M, hM, hexc⟩ := excess_energy (d := d) g (OAI.Anderson.energyWindow d e₂)
    (OAI.Anderson.energyWindow_open d e₂) a₁ b₁ hband hac (IV.eta g) hpos hlim (ε / 48) (by positivity)
  set θ : ℝ := ε / (48 * M * len) with hθ
  obtain ⟨C, hC, m₀, HT⟩ := HT θ (by positivity)
  set h : ℝ := min (1 / 2) (ε / (6 * Real.pi * C)) with hh
  have hh0 : 0 < h := lt_min (by norm_num) (by positivity)
  have hh1 : h < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hhC : C * h * Real.pi ≤ ε / 6 := by
    calc C * h * Real.pi ≤ C * (ε / (6 * Real.pi * C)) * Real.pi := by gcongr; exact min_le_right _ _
      _ = ε / 6 := by field_simp
  set X : ℝ := C * (2 * d) ^ 2 + C / h ^ 2 with hX
  have hX0 : 0 < X := by positivity
  refine ⟨min 1 (ε / (6 * len * X)), lt_min one_pos (by positivity), fun a ha haa => ?_⟩
  have ha1 : a ≤ 1 := (haa.trans_le (min_le_left _ _)).le
  have haX : len * (X * a ^ 2) ≤ ε / 6 := by
    calc len * (X * a ^ 2) ≤ len * (X * a) := by gcongr; nlinarith
      _ ≤ len * (X * (ε / (6 * len * X))) := by gcongr; exact (haa.trans_le (min_le_right _ _)).le
      _ = ε / 6 := by field_simp
  -- the terms that vanish with the volume
  let T : ℕ → ℝ := fun m => (9 + C * h) * err m + (C + C * (2 * d * a) ^ 2) * IV.eta g m +
    C / h ^ 2 * (IV.eta g m ^ κ + 4 * (1 / 4) ^ m) + IV.rate d m q 1 / IV.eta g m
  have hT : Tendsto T atTop (𝓝 0) := by
    have t1 : Tendsto (fun m => IV.eta g m ^ κ) atTop (𝓝 0) := by
      have := hlim.rpow_const (p := κ) (Or.inr hκ.le)
      rwa [Real.zero_rpow hκ.ne'] at this
    have t2 : Tendsto (fun m : ℕ => 4 * (1 / 4 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul 4
    have t := (((herr.const_mul (9 + C * h)).add (hlim.const_mul (C + C * (2 * d * a) ^ 2))).add
      ((t1.add t2).const_mul (C / h ^ 2))).add (rate_tendsto hg d hq)
    simp only [mul_zero, add_zero] at t
    exact t
  have hTε : ∀ᶠ m in atTop, len * T m ≤ ε / 6 := by
    have := (hT.const_mul len).eventually (ge_mem_nhds (show len * 0 < ε / 6 by rw [mul_zero]; positivity))
    exact this
  have hsh : ∀ᶠ m in atTop, IV.eta g m ≤ h := hlim.eventually (ge_mem_nhds hh0)
  have hsa : ∀ᶠ m in atTop, IV.eta g m ≤ a ^ 2 := hlim.eventually (ge_mem_nhds (by positivity))
  filter_upwards [hexc, hTε, hsh, hsa, eventually_ge_atTop (max m₀ 1)] with m hexc hTm hsh hsa hm D hD
  have hm0 : m₀ ≤ m := (le_max_left _ _).trans hm
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  set s := IV.eta g m with hsdef
  have hs : 0 < s := hpos m
  have hs4 : (1 / 4 : ℝ) / 4 ^ m ≤ s := by
    rw [hsdef]
    rw [IV.eta_unit]
    exact div_le_div_of_nonneg_right hu.1.le (by positivity)
  have hs1 : s ≤ 1 := hsh.trans hh1.le
  have hsh4 : (1 / 4 : ℝ) / 4 ^ m ≤ s / h := hs4.trans (by rw [le_div_iff₀ hh0]; nlinarith)
  have hsh1 : s / h ≤ 1 := (div_le_one hh0).2 hsh
  have hsh0 : 0 < s / h := by positivity
  have hq0 : 0 < √s := Real.sqrt_pos.2 hs
  set ρ : ℕ := ⌊a / √s⌋₊ with hρ
  set ρ' : ℝ := (2 * a * d * √s)⁻¹ with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hρ1 : 1 ≤ ρ := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hq0, one_mul]
    calc √s ≤ √(a ^ 2) := Real.sqrt_le_sqrt hsa
      _ = a := Real.sqrt_sq ha.le
  obtain ⟨hρL, hρN⟩ := volume_small (d := d) (by omega) hg hg1 ha ha1 hm1
  have hρL' : ρ ≤ sideLength m := by exact_mod_cast hρL
  let w : Site d → ℝ := D.indicator fun _ => 1
  have hw0 : ∀ x, 0 ≤ w x := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have hw1 : ∀ x, w x ≤ 1 := fun x => indicator_le_self' (fun _ _ => zero_le_one) x
  have hW : ∀ q : Torus d m, w (rootRepresentative q) ≠ 0 →
      (∀ l, |((q l).valMinAbs : ℝ)| ≤ ρ) ∨ ∃ l, ρ' ≤ |((q l).valMinAbs : ℝ)| := fun q hq =>
    site_split (by omega) hs hD (rootRepresentative q) (by
      by_contra hn
      exact hq (indicator_of_notMem hn _))
  -- the bound at one energy
  let e₁ : ℝ → ℝ := fun E => ∫ ω, max 0 (latticeIm g E s ω - M) ∂disorder d
  let e₃ : ℝ → ℝ := fun E => ∫ ω, latticeIm g E (s / h) ω ∂disorder d
  have hpoint : ∀ E ∈ Icc a₁ b₁, ∫ ω, s * ∑' x : Site d, D.indicator
      (fun y => ‖green (hamiltonian g ω) (E + s * Complex.I) y 0‖ ^ 2) x ∂disorder d ≤
      8 * e₁ E + C * h * e₃ E + (8 * (M * θ) + X * a ^ 2 + T m) := by
    intro E hE
    have hwin : E ∈ IV.window d e₂ := hband hE
    have h1 := lattice_le_torus hcomp hm1 ⟨hg.le, hg1⟩ E hs4 hs1 hw0 hw1
    have h2 := HT m hm0 E hwin h hh0 hh1 ρ hρ1 hρL' ρ' hρ'0 (fun q => w (rootRepresentative q))
      (fun q => hw0 _) (fun q => hw1 _) hW M hM.le
    have h3 := torus_excess_le hcomp hm1 ⟨hg.le, hg1⟩ E M hs4 hs1
    have h4 := torusIm_le_lattice hcomp hm1 ⟨hg.le, hg1⟩ E hsh4 hsh1
    have h4' := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ C * h)
    have e : (fun ω : Disorder d => s * ∑' x : Site d, D.indicator
        (fun y => ‖green (hamiltonian g ω) (E + s * Complex.I) y 0‖ ^ 2) x) =
        fun ω => s * ∑' x, w x * ‖green (hamiltonian g ω) (E + s * Complex.I) x 0‖ ^ 2 := by
      funext ω
      congr 1
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ D
      · simp only [w, indicator_of_mem hx, one_mul]
      · simp only [w, indicator_of_notMem hx, zero_mul]
    rw [e]
    have c1 : C / ρ' ^ 2 * (1 + 1 / s) = C * (2 * d) ^ 2 * a ^ 2 + C * (2 * d * a) ^ 2 * s := by
      have hsq : √s ^ 2 = s := Real.sq_sqrt hs.le
      rw [hρ', inv_pow, div_inv_eq_mul, mul_pow _ (√s), hsq]
      field_simp
      ring
    have c2 : s * (ρ : ℝ) ^ 2 ≤ a ^ 2 := by
      have hsq : √s ^ 2 = s := Real.sq_sqrt hs.le
      have hr : (ρ : ℝ) ≤ a / √s := Nat.floor_le (by positivity)
      calc s * (ρ : ℝ) ^ 2 ≤ s * (a / √s) ^ 2 := by gcongr
        _ = a ^ 2 := by rw [div_pow, hsq]; field_simp
    have c3 : C / h ^ 2 * (s ^ κ + s * (ρ : ℝ) ^ 2 + (ρ : ℝ) ^ d * ((sideLength m : ℝ) ^ d)⁻¹) ≤
        C / h ^ 2 * a ^ 2 + C / h ^ 2 * (s ^ κ + 4 * (1 / 4) ^ m) := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    change _ ≤ 8 * (∫ ω, max 0 (latticeIm g E s ω - M) ∂disorder d) +
      C * h * (∫ ω, latticeIm g E (s / h) ω ∂disorder d) + (8 * (M * θ) + X * a ^ 2 +
        ((9 + C * h) * err m + (C + C * (2 * d * a) ^ 2) * s + C / h ^ 2 * (s ^ κ + 4 * (1 / 4) ^ m) +
          IV.rate d m q 1 / s))
    rw [c1] at h2
    rw [hX]
    linarith
  -- the integral
  have i1 : IntegrableOn (fun E => 8 * e₁ E) (Icc a₁ b₁) := (excess_integrable g a₁ b₁ hM.le hs).const_mul 8
  have i3 : IntegrableOn (fun E => C * h * e₃ E) (Icc a₁ b₁) :=
    (latticeIm_mean_integrable g a₁ b₁ hsh0).const_mul (C * h)
  have ic : IntegrableOn (fun _ : ℝ => 8 * (M * θ) + X * a ^ 2 + T m) (Icc a₁ b₁) := integrable_const _
  have i13 : IntegrableOn (fun E => 8 * e₁ E + C * h * e₃ E) (Icc a₁ b₁) := i1.add i3
  have hle : ∫ E in Icc a₁ b₁, ∫ ω, s * ∑' x : Site d, D.indicator
      (fun y => ‖green (hamiltonian g ω) (E + s * Complex.I) y 0‖ ^ 2) x ∂disorder d ≤
      ∫ E in Icc a₁ b₁, (8 * e₁ E + C * h * e₃ E + (8 * (M * θ) + X * a ^ 2 + T m)) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun E => ?_) (i13.add ic) ?_
    · exact integral_nonneg fun ω => mul_nonneg hs.le (tsum_nonneg fun x =>
        indicator_nonneg (fun _ _ => by positivity) x)
    · exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall hpoint)
  refine hle.trans ?_
  have c1 : ∫ E in Icc a₁ b₁, 8 * e₁ E = 8 * ∫ E in Icc a₁ b₁, e₁ E := integral_const_mul _ _
  have c3 : ∫ E in Icc a₁ b₁, C * h * e₃ E = C * h * ∫ E in Icc a₁ b₁, e₃ E := integral_const_mul _ _
  have hvol : (volume : Measure ℝ).real (Icc a₁ b₁) = len := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal hlen0.le]
  rw [integral_add i13 ic, integral_add i1 i3, c1, c3, setIntegral_const, hvol, smul_eq_mul]
  have b1 : ∫ E in Icc a₁ b₁, e₁ E ≤ ε / 48 := hexc
  have b3 : C * h * ∫ E in Icc a₁ b₁, e₃ E ≤ C * h * Real.pi :=
    mul_le_mul_of_nonneg_left (latticeIm_mean_energy g a₁ b₁ hsh0) (by positivity)
  have b4 : len * (8 * (M * θ)) = ε / 6 := by rw [hθ]; field_simp; norm_num
  have b5 : len * (8 * (M * θ) + X * a ^ 2 + T m) = len * (8 * (M * θ)) + len * (X * a ^ 2) + len * T m := by ring
  rw [b5, b4]
  linarith

end AndersonDiffusion.Fixed
