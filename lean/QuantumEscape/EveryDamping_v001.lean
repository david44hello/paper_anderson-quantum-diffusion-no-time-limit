-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import QuantumEscape.H1Joint_v001
public import QuantumEscape.IVWeightJoint_v001
@[expose] public section
/- The multiscale construction for every damping (Proposition 2.1, Lemma 2.2 and Lemma 3.2(1) of the paper).
   The run is Yao Xu's, cadamcat/anderson-ac-lean4 27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0,
   with Bassett's additions, see the source notices. Changes: the damping is `eta = kappa u / 4^m` with `kappa`
   in `[1/3, 4/3]`, the volume satisfies only `n0 + 1 <= m`, and the lag, the sum of the resets and the reference
   form are carried along the run. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (RandomSources sourcesLaw)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace IV

/-- Every damping up to `s_{n0}/3 = l^2/9` occurs, with a volume `m >= n0 + 1`. -/
theorem every_eta {l η : ℝ} (hl : 0 < l) (hη : 0 < η) (hs : η ≤ l ^ 2 / 9) :
    ∃ (m : ℕ) (R : Ratio), n0 l + 1 ≤ m ∧ @eta R l m = η := by
  have hu : 0 < u l := by unfold u; positivity
  have hfirst : u l = l ^ 2 / 3 * 4 ^ n0 l := rfl
  have hy : (4 : ℝ) ^ n0 l ≤ u l / (3 * η) := by
    rw [le_div_iff₀ (by positivity), hfirst]
    have h4 : (0 : ℝ) < 4 ^ n0 l := by positivity
    nlinarith
  have hy1 : 1 ≤ u l / (3 * η) := le_trans (one_le_pow₀ (by norm_num)) hy
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near hy1 (by norm_num : (1 : ℝ) < 4)
  have hpos : (0 : ℝ) < 4 ^ (n + 1) := by positivity
  have hlo : 1 / 3 ≤ η * 4 ^ (n + 1) / u l := by
    rw [div_lt_iff₀ (by positivity)] at h2
    rw [le_div_iff₀ hu]
    linarith
  have hhi : η * 4 ^ (n + 1) / u l ≤ 4 / 3 := by
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hu, pow_succ]
    linarith
  refine ⟨n + 1, ⟨η * 4 ^ (n + 1) / u l, hlo, hhi⟩, ?_, ?_⟩
  · have : n0 l < n + 1 := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp (hy.trans_lt h2)
    omega
  · change η * 4 ^ (n + 1) / u l * (u l / 4 ^ (n + 1)) = η
    field_simp

/-- In the old case `kappa = 1` and for `u > 0` the damping is `u / 4^m`, and the last ratio is one half. -/
theorem unit_ratio (m : ℕ) {v : ℝ} (hv : 0 < v) :
    @dampHeight unitRatio m v = OAI.Anderson.scaleHeight m v ∧
      @dampHeight unitRatio m v / @stageScale unitRatio v m m = 1 / 2 ∧
      ∀ j, @stageScale unitRatio v j m = v / 4 ^ j + v / 4 ^ m := by
  have hk : @Ratio.kappa unitRatio = 1 := rfl
  have hpos : 0 < v / (4 : ℝ) ^ m := by positivity
  refine ⟨?_, ?_, fun j => ?_⟩
  · unfold dampHeight OAI.Anderson.scaleHeight
    rw [hk, one_mul]
  · unfold dampHeight stageScale
    rw [hk, one_mul]
    field_simp
    norm_num
  · unfold stageScale
    rw [hk, one_mul]

/-- At `kappa = 1` the last form is literally the old one: `h = u / 4^m = t/2`, with the weights one half. -/
theorem last_form_unit {d m : ℕ} (F : Factors) :
    letI : Ratio := unitRatio
    ∀ (P : TilePlan d m) (x z : RunRecord d m), 0 < P.u → lastForm F P x z →
      let t := P.u / 4 ^ m + P.u / 4 ^ m
      let h := OAI.Anderson.scaleHeight m P.u
      let b := (P.u / 4 ^ P.n₀ + P.u / 4 ^ m) * h
      let D := endpointEnergy z.endpoint x.r h
      let err := F.A * t ^ (0.10 * delta)
      h = t/2 ∧ err ≤ 1/2 ∧
      z.endpoint.active = x.endpoint.active ∧ z.r = x.r ∧
      IsDampedEndpoint z.endpoint x.r h ∧
      constantKernel z.endpoint.active D ∧
      (∀ y, neutral x.endpoint.active y →
        let target := (1/2 : ℝ) * Xof x.endpoint x.r t y +
          (1/2 : ℝ) * ∑ i ∈ x.endpoint.active, y i ^ 2 / (x.r i).im ^ 2
        (1 - err) * target ≤ Xof z.endpoint x.r h y ∧
          Xof z.endpoint x.r h y ≤ (1 + err) * target) ∧
      (∀ y, neutral z.endpoint.active y →
        F.lo * dualModel z.endpoint b y ≤ Xof z.endpoint x.r h y ∧
        Xof z.endpoint x.r h y ≤ F.hi * dualModel z.endpoint b y) ∧
      ∀ f, F.hi⁻¹ * spatialEnergy (nnGraph d m) z.endpoint.active b f ≤ D f ∧
        D f ≤ F.lo⁻¹ * spatialEnergy (nnGraph d m) z.endpoint.active b f := by
  intro P x z hu hl
  letI : Ratio := unitRatio
  obtain ⟨hdamp, hhalf, hscale⟩ := unit_ratio m hu
  unfold lastForm at hl
  dsimp only at hl
  rw [hhalf, hdamp] at hl
  rw [hscale m, hscale P.n₀] at hl
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hl
  refine ⟨?_, h2, h3, h4, h5, h6, fun y hy => ?_, h8, h9⟩
  · unfold OAI.Anderson.scaleHeight
    ring
  · have h := h7 y hy
    rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num] at h
    exact h

/-- **The construction for every damping.** All constants come first. Then, for every power `r` and every
`ε > 0`, small disorder `l`, and uniformly in the ratio `kappa` in `[1/3, 4/3]`, the energy and `m >= n0 + 1`:
one plan, one run and one completion event `S` with
* the coupling, the damping `eta = kappa u / 4^m`, the true law of the potential, and `P(S^c)/eta < ε`,
* the exposure rules of the history, the trial and pending bounds, the clearing and cutoff facts,
* `R.Analytic F`: stage bounds at every live stage, the affine step of the last sweep with its ratio,
  and the true Schur identity on `S`,
* `R.Reference F`: the lag `|g_ii - r_i| <= B eta^(0.42 δ)`, the resets `|r_i - ρ| <= B t0^(0.35 δ)`, and
  `(1 - B t0^(0.10 δ)) X_ref <= X <= (1 + B t0^(0.10 δ)) X_ref` with
  `X_ref = tau X_init + (1 - tau) p_init^{-2}`, `tau = eta / t0`,
* the first exposure: the mean weight of a lost site is at most `ε l^r`, for every `t > 0`. -/
def EveryDamping (d : ℕ) (e : ℝ) : Prop :=
  ∃ F : Factors, ∃ c ch C : ℝ, 0 < c ∧ 0 < ch ∧ 1 ≤ C ∧ ∃ q : ℝ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ r : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ [Ratio], ∀ l : ℝ, 0 < l → l < δ →
    ∀ E ∈ window d e, ∀ m : ℕ, n0 l + 1 ≤ m →
    OAI.Anderson.scaleCoupling (n0 l) (u l) = l ∧
    dampHeight m (u l) = eta l m ∧
    0 < eta l m ∧ eta l m ≤ l ^ 2 / 9 ∧ stageScale (u l) (n0 l) m = l ^ 2 / 3 + eta l m ∧
    u l ∈ Set.Ioc (1/4 : ℝ) 1 ∧ 1 ≤ n0 l ∧
    (∃ P : TilePlan d m, P.n₀ = n0 l ∧ P.u = u l ∧
      ∀ j, StageCoverFacts K ((4 : ℝ)^6 * K) P.u P.n₀ j (P.cover j)) ∧
    ∀ P : TilePlan d m, P.n₀ = n0 l → P.u = u l →
    (∀ j, StageCoverFacts K ((4 : ℝ)^6 * K) P.u P.n₀ j (P.cover j)) →
    (sourcesLaw (Torus d m) (tileOrderSize P)).map trueConfig = OAI.Anderson.torusLaw d m ∧
    ∃ ρ : ℂ, damping P E ρ ∧
      let R : Trace d m := ⟨P,E,ρ⟩
      let S := completed P E ρ
      MeasurableSet S ∧ R.μ.real Sᶜ ≤ rate d m q 1 ∧ R.μ.real Sᶜ / eta l m < ε ∧
      (∀ n, ∀ᵐ ω ∂R.μ, R.time n ω ≠ ⊤) ∧ R.Exposure ∧ R.Used ∧ R.PartTwo c ch C ∧
      R.Analytic F ∧ R.Reference F ∧ R.Weighted l ∧
      (∀ t : ℝ, 0 < t → ∀ i, Integrable (R.perSite l t i) R.μ ∧
        (∫ ω, R.perSite l t i ω ∂R.μ) ≤ ε * l ^ r) ∧
      R.Removed l r ε ∧
      (m / 2 ≤ n0 l → ∀ ω ∈ S, (R.outcome ω).endpoint.active = Finset.univ) ∧
      (4 * n0 l ≤ m → P.n₀ + 1 ≤ m / 2) ∧ (∀ᵐ ω ∂R.μ, ∀ i, ω ∈ R.began (P.n₀+1) i)

/-- Another form of Proposition 2.1, Lemma 2.2 and Lemma 3.2(1), at small disorder, for energies in the open band and
for every damping `η ≤ λ²/9`. The share of the terminal sites is bounded in the mean. -/
theorem exact_every_damping (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    EveryDamping d e := by
  obtain ⟨F,c,ch,C,hc,hch,hC,q,hq,K,hK,h⟩ := exact_every_inputs d hd e he
  refine ⟨F,c,ch,C,hc,hch,hC,q,hq,K,hK,fun r ε hε => ?_⟩
  obtain ⟨δ,hδ,H⟩ := h ε hε
  obtain ⟨b,hb,hsum⟩ := Trace.sum_small d r hK hc hch hε
  refine ⟨min δ b,lt_min hδ hb,?_⟩
  intro _ l hl hlt E hE m hm
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := H l hl (hlt.trans_le (min_le_left _ _)) E hE m hm
  have hη : eta l m ≤ l ^ 2 / 9 := by
    have hu : 0 < u l := by unfold u; positivity
    have hterm := kappa_term_le_next hu hm
    have hfirst : u l / 4 ^ n0 l = l ^ 2 / 3 := by unfold u; field_simp
    rw [hfirst] at hterm
    exact hterm.trans_eq (by ring)
  refine ⟨h1,h2,h3,hη,(physical_scale hl hm).1,h4,h5,h6,fun P hp hu hf => ?_⟩
  obtain ⟨hlaw,ρ,hρ,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11⟩ := h7 P hp hu hf
  refine ⟨hlaw,ρ,hρ,?_⟩
  let R : Trace d m := ⟨P,E,ρ⟩
  have hw : R.Weighted l := R.weighted hl h4.1 hp
  have hu4 : 1/4 < R.P.u := by change 1/4 < P.u; rw [hu]; exact h4.1
  have hnm : R.P.n₀ ≤ m := by change P.n₀ ≤ m; omega
  have hcost : ∑ j ∈ Finset.Ioc R.P.n₀ (m/2), Trace.cost d K c ch j ≤ ε * l ^ r := by
    change ∑ j ∈ Finset.Ioc P.n₀ (m/2), Trace.cost d K c ch j ≤ ε * l ^ r
    rw [hp]
    exact hsum l hl (hlt.trans_le (min_le_right _ _)) (m/2)
  refine ⟨g1,g2,g3,g4,g5,g6,g7,g8,g9,hw,?_,R.removed hd hK hu4 hf g7.1 g7.2.1 g1 hnm hw hcost,?_,g10,g11⟩
  · intro t ht i
    have hloss := R.single_loss hd hK hu4 hf g7.1 g7.2.1 g1 hnm hw t ht i
    exact ⟨hloss.1,hloss.2.trans hcost⟩
  · intro hsmall ω hω
    exact Finset.eq_univ_iff_forall.mpr fun i =>
      R.no_loss (by change m/2 ≤ P.n₀; omega) hnm ω hω.1 i

end IV
