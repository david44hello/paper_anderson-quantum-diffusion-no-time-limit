-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module
public import AndersonDiffusion.ActiveTails.Shape
public import AndersonDiffusion.ActiveTails.Lag
public import QuantumEscape.H1Modes_v001

/-!
# Lemma 5.3: the far and the near tail of the active matrix

`S = η g` is the matrix on the active sites, where `g` is the damped resolvent after the last
sweep. `active_tails` proves the bounds (5.4) and (5.5) almost surely on the event that the
construction succeeds, at the dampings `η = u / 4^m` with `m ≥ 4 n₀`. The construction is the one of
Yao Xu's library anderson-ac-lean4 (Apache License 2.0).
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open AndersonAC.S2 (sourcesLaw)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace IV
variable {d m : ℕ}

/-- The bound (5.4) in every coordinate direction, with the constant `C / t_{n₀}` in place of
`C_λ`. -/
def Trace.FarTail (R : Trace d m) (l C : ℝ) : Prop :=
  ∀ᵐ ω ∂R.μ, ω ∈ completed R.P R.E R.ρ → ∀ k : Fin d,
    let z := (R.outcome ω).endpoint
    (1 / eta l m) * ∑ i ∈ z.active, ∑ j ∈ z.active,
        (|(i k - j k).valMinAbs| : ℝ) ^ 2 * ‖activeS (eta l m) z i j‖ ^ 2 ≤
      C * (Fintype.card (Torus d m) : ℝ) / (stageScale (u l) (n0 l) m * eta l m)

/-- The bound (5.5) for every set of at most `r^d` sites, where `r ≥ 1` is real. -/
def Trace.NearTail (R : Trace d m) (l C κ : ℝ) : Prop :=
  ∀ᵐ ω ∂R.μ, ω ∈ completed R.P R.E R.ρ → ∀ (Q : Finset (Torus d m)) (r : ℝ), 1 ≤ r →
    (Q.card : ℝ) ≤ r ^ d →
    let z := (R.outcome ω).endpoint
    (1 / eta l m) * ∑ i ∈ z.active ∩ Q, ∑ j ∈ z.active ∩ Q, ‖activeS (eta l m) z i j‖ ^ 2 ≤
      C * r ^ d * (eta l m ^ κ + eta l m * r ^ 2 + r ^ d / (Fintype.card (Torus d m) : ℝ))

/-- The bound (5.5) as in the paper: for every torus cube of side `r`, `1 ≤ r ≤ L/2`. -/
def Trace.CubeTail (R : Trace d m) (l C κ : ℝ) : Prop :=
  ∀ᵐ ω ∂R.μ, ω ∈ completed R.P R.E R.ρ → ∀ (a : Torus d m) (r : ℕ), 1 ≤ r →
    2 * r ≤ OAI.Anderson.sideLength m →
    let z := (R.outcome ω).endpoint
    let Q := cubeAt a r
    (1 / eta l m) * ∑ i ∈ z.active ∩ Q, ∑ j ∈ z.active ∩ Q, ‖activeS (eta l m) z i j‖ ^ 2 ≤
      C * (r : ℝ) ^ d * (eta l m ^ κ + eta l m * (r : ℝ) ^ 2 +
        (r : ℝ) ^ d / (Fintype.card (Torus d m) : ℝ))

theorem Trace.cube_of_near {R : Trace d m} {l C κ : ℝ} (h : R.NearTail l C κ) :
    R.CubeTail l C κ := by
  filter_upwards [h] with ω hω
  intro hs a r hr hr2
  refine hω hs (cubeAt a r) r (by exact_mod_cast hr) (le_of_eq ?_)
  rw [cubeAt_card a r (by omega)]
  push_cast; rfl

theorem Trace.farTail {R : Trace d m} {F : Factors} {l : ℝ} (hl : 0 < l) (hm : 4 * n0 l ≤ m)
    (hn : 1 ≤ n0 l) (h₁ : R.P.n₀ = n0 l) (h₂ : R.P.u = u l) (ha : R.Analytic F) :
    R.FarTail l (Real.pi ^ 2 / (F.p ^ 2 * F.lo)) := by
  obtain ⟨hs,ht,hsm⟩ := physical_scale hl (show n0 l + 1 ≤ m by omega)
  obtain ⟨-,-,-,hmo⟩ := Trace.modes hl (show n0 l + 1 ≤ m by omega) h₁ h₂ ha
  filter_upwards [ha.1, hmo] with ω hexc hω
  intro hgood k
  obtain ⟨hst,hlast,-,-⟩ := (ha.2 ω hexc).2 hgood
  obtain ⟨-,-,hact,hr,-⟩ := hlast
  have hdiag := hst.1.1
  have hp : ∀ i ∈ (R.outcome ω).endpoint.active, F.p ≤ ((R.outcome ω).r i).im := by
    intro i hi
    rw [hr]
    rw [hact] at hi
    exact (hdiag i hi).2.1
  have hD := (hω hgood (lowest (L := OAI.Anderson.sideLength m) k)).2
  have h := far_shape (by omega) (R.outcome ω).endpoint (R.outcome ω).r F.hp (frame_pos F).2.2.1 hl
    ht hs hsm hp k hD
  simp only [sq_abs]
  exact h

theorem Trace.nearTail {R : Trace d m} {F : Factors} {l CA C₁ : ℝ} (hm : 0 < m)
    (hu : u l ∈ Set.Ioc (1/4 : ℝ) 1) (h₂ : R.P.u = u l) (hη : 0 < eta l m)
    (hCA : 0 < CA) (hC₁ : 0 < C₁)
    (hch : ∀ y : Torus d m → ℝ, ∑ i, y i = 0 → ∀ r M : ℝ, 1 ≤ r → 0 ≤ M →
      ∑ i, |y i| ≤ M * r ^ d → ∑ i, y i ^ 2 ≤ M * r ^ d →
        inverseEnergy Finset.univ (gradientEnergy (nnGraph d m)) y ≤ C₁ * ((M ^ 2 + M) * r ^ (d+2)))
    (ha : R.Analytic F) (hlg : R.Lagged CA) :
    R.NearTail l (nearConst F.p F.P F.L F.A CA C₁) nearRate := by
  have hone : eta l m = u l / 4 ^ m := by
    unfold eta
    rw [show (Ratio.kappa : ℝ) = 1 from rfl, one_mul]
  have hη1 : 2 * eta l m ≤ 1 := by
    have h4 : (4:ℝ) ≤ 4 ^ m := by
      calc (4:ℝ) = 4 ^ 1 := (pow_one _).symm
        _ ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hm
    rw [hone, mul_div_assoc', div_le_one (by positivity)]
    linarith [hu.2]
  filter_upwards [ha.1] with ω hexc
  intro hgood Q s hs hQ
  obtain ⟨hst,hlast,-,-⟩ := (ha.2 ω hexc).2 hgood
  obtain ⟨hh,herr,hact,hr,hD,hker,haff,-,-⟩ := last_form_unit F R.P _ _ (by rw [h₂]; exact lt_trans (by norm_num) hu.1) hlast
  have hst2 := (unit_ratio m (show 0 < R.P.u by rw [h₂]; exact lt_trans (by norm_num) hu.1)).2.2 m
  rw [← hst2] at herr haff
  have hl := hlg ω hexc hgood
  have hsc : OAI.Anderson.scaleHeight m R.P.u = eta l m := by rw [h₂, hone]; rfl
  rw [hsc] at hh hD hker haff hl
  refine near_shape hch (R.boundary m ω).endpoint (R.outcome ω).endpoint (R.boundary m ω).r
    F.hp F.hP F.hL F.hA hCA hC₁ hη hη1 (by linarith) hst.1 hact hD hker herr
    (fun y hy => (haff y hy).2) hl Q s hs hQ

/-- What Section 5 uses of the construction at the dampings `u / 4^m`, `m ≥ 4 n₀`: the facts of
`LagInputs` and both tails of the active matrix, for the same run. The constants do not depend on
the disorder strength, the energy and the volume. -/
def TailInputs (d : ℕ) (e : ℝ) : Prop :=
  ∃ F : Factors, ∃ CA Cf Cn κ : ℝ, 0 < CA ∧ 0 < Cf ∧ 0 < Cn ∧ 0 < κ ∧
  ∃ c ch C : ℝ, 0 < c ∧ 0 < ch ∧ 1 ≤ C ∧ ∃ q : ℝ, 0 < q ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ, 0 < l → l < δ →
    ∀ E ∈ window d e, ∀ m : ℕ, 4 * n0 l ≤ m →
    OAI.Anderson.scaleCoupling (n0 l) (u l) = l ∧
    OAI.Anderson.scaleHeight m (u l) = eta l m ∧
    0 < eta l m ∧ u l ∈ Set.Ioc (1/4 : ℝ) 1 ∧ 1 ≤ n0 l ∧
    (∃ P : TilePlan d m, P.n₀ = n0 l ∧ P.u = u l ∧
      ∀ j, StageCoverFacts K ((4 : ℝ)^6 * K) P.u P.n₀ j (P.cover j)) ∧
    ∀ P : TilePlan d m, P.n₀ = n0 l → P.u = u l →
    (∀ j, StageCoverFacts K ((4 : ℝ)^6 * K) P.u P.n₀ j (P.cover j)) →
    (sourcesLaw (Torus d m) (tileOrderSize P)).map trueConfig = OAI.Anderson.torusLaw d m ∧
    ∃ ρ : ℂ, damping P E ρ ∧
      let R : Trace d m := ⟨P,E,ρ⟩
      let S := completed P E ρ
      MeasurableSet S ∧ R.μ.real Sᶜ ≤ rate d m q 1 ∧ R.μ.real Sᶜ / eta l m < ε ∧
      (∀ n, ∀ᵐ ω ∂R.μ, R.time n ω ≠ ⊤) ∧ R.Exposure ∧ R.Used ∧ R.PartTwo c ch C ∧ R.Analytic F ∧
      R.Lagged CA ∧ R.FarTail l Cf ∧ R.NearTail l Cn κ ∧ R.CubeTail l Cn κ ∧
      P.n₀ + 1 ≤ m / 2 ∧ (∀ᵐ ω ∂R.μ, ∀ i, ω ∈ R.began (P.n₀+1) i)

/-- **Lemma 5.3** (far and near tail of the active matrix), together with the other facts on the
construction that Section 5 uses: at small disorder, for `η = u/4^m` with `m ≥ 4 n₀`, almost surely on the
completed event. -/
theorem active_tails (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    TailInputs d e := by
  obtain ⟨F,CA,hCA,c,ch,C,hc,hch,hC,q,hq,K,hK,h⟩ := exact_lag_inputs d hd e he
  obtain ⟨C₁,hC₁,hcharge⟩ := charge_cube (d := d) hd
  have hlo := (frame_pos F).2.2.1
  have hp := F.hp
  refine ⟨F,CA,Real.pi ^ 2 / (F.p ^ 2 * F.lo),nearConst F.p F.P F.L F.A CA C₁,nearRate,hCA,
    by have := Real.pi_pos; positivity,nearConst_pos F.hp F.hP F.hL F.hA hCA hC₁,nearRate_pos,
    c,ch,C,hc,hch,hC,q,hq,K,hK,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro l hl hlt E hE m hm
  obtain ⟨hcoupling,hη,hpos,hu,hn,hPlan,hR⟩ := H l hl hlt E hE m hm
  refine ⟨hcoupling,hη,hpos,hu,hn,hPlan,?_⟩
  intro P hn₀ hPu hf
  obtain ⟨hLaw,ρ,hρ,hmS,hb,hr,hfin,hx,hused,h2,ha,hlg,hj,hs⟩ := hR P hn₀ hPu hf
  have hm0 : 0 < m := by omega
  have hnear := Trace.nearTail (R := ⟨P,E,ρ⟩) hm0 hu hPu hpos hCA hC₁ (hcharge m hm0) ha hlg
  exact ⟨hLaw,ρ,hρ,hmS,hb,hr,hfin,hx,hused,h2,ha,hlg,
    Trace.farTail (R := ⟨P,E,ρ⟩) hl hm hn hn₀ hPu ha,hnear,Trace.cube_of_near hnear,hj,hs⟩

end IV
