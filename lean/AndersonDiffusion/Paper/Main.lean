-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Paper.Statements
public import AndersonDiffusion.Bridge.DampedOutput
public import AndersonDiffusion.Bridge.PointSource
public import AndersonDiffusion.Fixed.Quantiles
public import AndersonDiffusion.Shells.Regularity
public import AndersonDiffusion.Walk.RowLimit

/-!
# The main theorems of the paper

Theorem 1.1, Theorem 1.2 and Corollary 6.1, for the Anderson Hamiltonian `hamiltonian g ω = H₀ + g V_ω` on
`ℓ²(ℤᵈ)`, `d ≥ 3`, with independent potentials that are uniform on `[-1,1]`. The disorder strength `λ` of
the paper is written `g`, and `e₂` is the constant `ε₀ ∈ (0, 1/100)` of the band `I₃`. There are no other hypotheses.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal

variable {d : ℕ}

/-- For a test function `F` with positive averaged mass the three averaged position laws are probability laws:
at every time, for every rate `η > 0`, and for every `T > 0`. -/
theorem isLaw_averages {g : ℝ} {F : ℝ → ℂ} (hF : IsTestFunction F) (hmass : 0 < avgMass d g F) :
    (∀ t, IsLaw (avgLaw (d := d) g F t)) ∧ (∀ η > 0, IsLaw (abelLaw (d := d) g F η)) ∧
      ∀ T > 0, IsLaw (cesaroLaw (d := d) g F T) := by
  refine ⟨fun t => ⟨convergence_avgLaw_nonneg g t, Averaged.avgLaw_hasSum hF hmass t⟩,
    fun η hη => ⟨convergence_abelLaw_nonneg g η hη, ?_⟩,
    fun T hT => ⟨convergence_cesaroLaw_nonneg g T hT, Averaged.cesaroLaw_hasSum hF hmass hT⟩⟩
  have hsum := convergence_abel_char g hF.smooth.continuous η hη (fun _ : Site d => 1) fun _ => by simp
  have hone : 2 * η * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * η * t)) = 1 := by
    have hexp := integral_exp_mul_Ioi (a := -(2 * η)) (by linarith) 0
    simp only [mul_zero, Real.exp_zero] at hexp
    simp only [neg_mul] at hexp
    rw [hexp]
    field_simp
  simpa only [one_mul, (Averaged.avgLaw_hasSum hF hmass _).tsum_eq, mul_one, hone] using hsum

/-- **Theorem 1.1** (quenched quantum diffusion with no upper limit on the time). Let `d ≥ 3` and `0 < e₂ < 1/100`, and
let `F ≠ 0` be a smooth function with compact support in the open band `I_d`. Let `g n > 0` with `g n → 0`, and let
`T n` be real times with `T n * g n ^ 2 → ∞`. The Gaussian mixture `limitLaw d e₂ F` with the density (1.5) is a
probability law, and for all large `n` the position law `quenchedLaw (g n) F (T n) ω` of the filtered wavepacket is one
for every `ω`. For every bounded continuous real `f` the integrals `∫ f d(quenchedLaw)` are measurable in `ω`, the
expectation (1.6) tends to zero, and the integrals converge in probability to `∫ f d(limitLaw)`. -/
theorem theorem_1_1 (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (F : ℝ → ℂ)
    (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) (g T : ℕ → ℝ) (hgpos : ∀ n, 0 < g n)
    (hg : Tendsto g atTop (𝓝 0)) (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop) :
    IsProbabilityMeasure (limitLaw d e₂ F) ∧
      (∀ᶠ n in atTop, ∀ ω : Disorder d, IsProbabilityMeasure (quenchedLaw (g n) F (T n) ω)) ∧
      ∀ f : Vec d → ℝ, Continuous f → (∃ C, ∀ y, |f y| ≤ C) →
        (∀ n, Measurable fun ω : Disorder d => ∫ y, f y ∂quenchedLaw (g n) F (T n) ω) ∧
        Tendsto (fun n => ∫ ω, |∫ y, f y ∂quenchedLaw (g n) F (T n) ω -
            ∫ y, f y ∂limitLaw d e₂ F| ∂disorder d) atTop (𝓝 0) ∧
          TendstoInMeasure (disorder d) (fun n ω => ∫ y, f y ∂quenchedLaw (g n) F (T n) ω) atTop
            fun _ => ∫ y, f y ∂limitLaw d e₂ F := by
  obtain ⟨hlaw, hprob, hconv⟩ := thm_1_1 hd e₂ he₂ (Shells.shell_regularity hd e₂ he₂)
    (Walk.row_limit_of_damped d hd e₂ he₂ (Bridge.damped_walk d hd e₂ he₂)) F hF hF0 g T hgpos hg hT
  refine ⟨hlaw, hprob, fun f hf hbound => ⟨fun n => ?_, hconv f hf hbound⟩⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := (⟨quenchedLaw (g n) F (T n),
    PacketLaw.measurable_quenchedLaw (g n) (T n) hF.toIsTestFunction⟩ :
      ProbabilityTheory.Kernel (Disorder d) (Vec d)))).measurable

/-- **Theorem 1.2 and Corollary 6.1** (transport at a fixed disorder strength). Let `d ≥ 3` and `0 < e₂ < 1/100`. There
are a threshold `gd > 0` and a constant `c > 0`, which depend only on `d` and `e₂`, such that the following holds for
every `g` with `0 < g < gd`. A filter is a smooth function `F ≠ 0` with compact support in the open band `I_d`.
* For every filter the averaged position law `avgLaw` is a probability law at every time, `abelLaw` at every rate
  `η > 0`, and `cesaroLaw` for every `T > 0`.
* (1) For every filter the Abel averages and the Cesàro averages of the position law have diffusive quantiles, (1.8) and
  (1.9).
* (2) For every filter the averaged position laws at deterministic times are tight on the scale `√T`. There are
  `0 < c₁ < C₁` and `c₀ > 0`, which may depend on `g` and `F`, such that for all large `T` a fraction at least `c₀` of
  the mass is at distances between `c₁ √T` and `C₁ √T` (in the maximum norm), and the second moment (with the Euclidean
  norm) is at least `c₀ c₁² T`.
* (3) In every direction `l` the conductivity is at least `c g⁻²` on the whole band for all small `η > 0`, (1.10). The
  current--current spectral measure exists, is unique and gives no mass to the diagonal over the band, (1.11).
* (Corollary 6.1) There is a `c' > 0` such that the disorder-averaged second moment of a particle that starts at the
  origin is at least `c' T` for all large `T`. -/
theorem theorem_1_2_corollary_6_1 (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) :
    ∃ gd > 0, ∃ c > 0, ∀ g, 0 < g → g < gd →
      (∀ F : ℝ → ℂ, IsFilter d e₂ F → F ≠ 0 →
        ((∀ t, IsLaw (avgLaw (d := d) g F t)) ∧ (∀ η > 0, IsLaw (abelLaw (d := d) g F η)) ∧
          ∀ T > 0, IsLaw (cesaroLaw (d := d) g F T)) ∧
        (AbelQuantiles d g F ∧ CesaroQuantiles d g F) ∧
        (∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ᶠ T in atTop,
          siteMass (avgLaw (d := d) g F T) {x | R * √T < ‖x‖} ≤ ε) ∧
        ∃ c₁ C₁ c₀ : ℝ, 0 < c₁ ∧ c₁ < C₁ ∧ 0 < c₀ ∧ ∀ᶠ T in atTop,
          c₀ ≤ siteMass (avgLaw (d := d) g F T) {x | c₁ * √T ≤ ‖x‖ ∧ ‖x‖ ≤ C₁ * √T} ∧
            ENNReal.ofReal (c₀ * c₁ ^ 2 * T) ≤
              ∑' x : Site d, ENNReal.ofReal (‖sitePoint x‖ ^ 2 * avgLaw g F T x)) ∧
      (∀ l : Fin d,
        (∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ E ∈ band d e₂, c * (g ^ 2)⁻¹ ≤ conductivity g η l E) ∧
        (∃! m : Measure (ℝ × ℝ), IsCurrentMeasure (d := d) g l m) ∧
        ∀ m : Measure (ℝ × ℝ), IsCurrentMeasure (d := d) g l m → m {p | p.1 = p.2 ∧ p.2 ∈ band d e₂} = 0) ∧
      ∃ c' > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ENNReal.ofReal (c' * T) ≤ ∫⁻ ω, ∑' x : Site d,
        ENNReal.ofReal (‖sitePoint x‖ ^ 2 * ‖evol (hamiltonian g ω) T (delta 0) x‖ ^ 2) ∂disorder d := by
  obtain ⟨gq, hgq, hquant⟩ := Fixed.abel_quantiles d hd e₂ he₂
  obtain ⟨c, hc, gc, hgc, hcond⟩ := thm_1_2_3_conductivity hd e₂ he₂ (Shells.shell_regularity hd e₂ he₂)
    (Walk.row_limit_of_damped d hd e₂ he₂ (Bridge.damped_walk d hd e₂ he₂))
  obtain ⟨gp, hgp, hpoint⟩ := Bridge.point_source_proof hd
  refine ⟨min gq (min gc gp), lt_min hgq (lt_min hgc hgp), c, hc, fun g hg hlt => ?_⟩
  have hltq : g < gq := hlt.trans_le (min_le_left _ _)
  have hltc : g < gc := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hltp : g < gp := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun F hF hF0 => ?_, fun l => ⟨hcond g hg hltc l, current_measure_existsUnique g l, fun m hm =>
    thm_1_2_3_drude e₂ g l m hm (hquant g hg hltq)⟩, hpoint g hg hltp⟩
  have habel := hquant g hg hltq F hF hF0
  have hmass := mass_positive hd e₂ he₂ g F hF hF0
  exact ⟨isLaw_averages hF.toIsTestFunction hmass, ⟨habel, thm_1_2_1_cesaro g F hF.toIsTestFunction habel⟩,
    thm_1_2_2 hd e₂ he₂ g F hF hF0 habel⟩

end AndersonDiffusion
