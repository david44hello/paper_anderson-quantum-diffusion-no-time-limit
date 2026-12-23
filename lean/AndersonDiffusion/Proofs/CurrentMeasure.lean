-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Laws
public import AndersonDiffusion.Proofs.Basic
public import AndersonDiffusion.Proofs.Random
public import AndersonDiffusion.Proofs.Trace
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.PartitionOfUnity

/-!
# The current--current spectral measure of Section 1.1 exists and is unique

Write `S(f,h) = 𝒯(f(H) v_l h(H) v_l)` for the current--current correlation of two functions.

Existence: for a partition of unity `(uᵢ)` on the spectral interval `[-M,M]`, with centres `aᵢ`,
the weights `S(uᵢ,uⱼ)` are nonnegative, since the cyclicity of the trace turns them into
`𝔼‖√uⱼ(H) v_l √uᵢ(H) e₀‖²`. The atomic measure with the mass `S(uᵢ,uⱼ)` at `(aᵢ,aⱼ)` integrates
`f(a) h(b)` to `S(∑ᵢ f(aᵢ) uᵢ, ∑ⱼ h(aⱼ) uⱼ)`, which is close to `S(f,h)` for a fine partition. The
measures of bounded mass on the compact square `[-M,M]²` are weakly compact, so a limit point along
one ultrafilter has the required integrals for all `f` and `h`.

Uniqueness: `currentmeasure_integral_bounded` extends the identities from continuous functions with
compact support to bounded continuous functions, by cutoffs and dominated convergence. Finite
measures on a product are determined by the integrals of these products.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction

variable {d : ℕ}

/-! ## The trace per unit volume of bounded random operators -/

theorem currentmeasure_trace_integrable {A : Disorder d → Op d} (hA : IsBoundedRandom A) :
    Integrable (fun ω => ⟪delta 0, A ω (delta 0)⟫_ℂ) (disorder d) := by
  obtain ⟨hm, C, hC⟩ := hA
  simp_rw [inner_delta_left]
  refine Integrable.of_bound (hm 0 0).aestronglyMeasurable C (.of_forall fun ω => ?_)
  refine (norm_apply_le _ _).trans (((A ω).le_opNorm _).trans ?_)
  rw [norm_delta, mul_one]
  exact hC ω

theorem currentmeasure_trace_add {A B : Disorder d → Op d} (hA : IsBoundedRandom A)
    (hB : IsBoundedRandom B) :
    traceVol (fun ω => A ω + B ω) = traceVol A + traceVol B := by
  unfold traceVol
  rw [← integral_add (currentmeasure_trace_integrable hA) (currentmeasure_trace_integrable hB)]
  congr 1
  funext ω
  rw [add_apply, inner_add_right]

theorem currentmeasure_trace_smul (c : ℂ) (B : Disorder d → Op d) :
    traceVol (fun ω => c • B ω) = c * traceVol B := by
  unfold traceVol
  rw [← integral_const_mul]
  congr 1
  funext ω
  rw [smul_apply, inner_smul_right]

theorem currentmeasure_trace_norm_le {A : Disorder d → Op d} {C : ℝ} (hC : ∀ ω, ‖A ω‖ ≤ C) :
    ‖traceVol A‖ ≤ C := by
  unfold traceVol
  refine (norm_integral_le_of_norm_le_const (C := C) (.of_forall fun ω => ?_)).trans_eq (by simp)
  rw [inner_delta_left]
  refine (norm_apply_le _ _).trans (((A ω).le_opNorm _).trans ?_)
  rw [norm_delta, mul_one]
  exact hC ω

/-! ## The current--current correlation of two functions -/

/-- The current--current correlation `S(f,h) = 𝒯(f(H) v_l h(H) v_l)`. -/
noncomputable def currentmeasureForm (g : ℝ) (l : Fin d) (f h : ℝ → ℂ) : ℂ :=
  traceVol fun ω : Disorder d => filterOp f (hamiltonian g ω) * velocityOp l *
    (filterOp h (hamiltonian g ω) * velocityOp l)

section Form

variable (g : ℝ) (l : Fin d)

theorem currentmeasure_random {f h : ℝ → ℂ} (hf : Continuous f) (hh : Continuous h) :
    IsBoundedRandom fun ω : Disorder d => filterOp f (hamiltonian g ω) * velocityOp l *
      (filterOp h (hamiltonian g ω) * velocityOp l) :=
  (random_mul (random_mul (random_filterOp d g hf) (random_velocityOp l))
    (random_mul (random_filterOp d g hh) (random_velocityOp l))).1

/-- The correlation is symmetric, by the cyclicity of the trace. -/
theorem currentmeasure_symm {f h : ℝ → ℂ} (hf : Continuous f) (hh : Continuous h) :
    currentmeasureForm g l f h = currentmeasureForm g l h f := by
  have hA := random_mul (random_filterOp d g hf) (random_velocityOp l)
  have hB := random_mul (random_filterOp d g hh) (random_velocityOp l)
  exact trace_cyclic_proof _ _ hA.1 hB.1 hA.2 hB.2

theorem currentmeasure_add_left {f₁ f₂ h : ℝ → ℂ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hh : Continuous h) :
    currentmeasureForm g l (fun x => f₁ x + f₂ x) h =
      currentmeasureForm g l f₁ h + currentmeasureForm g l f₂ h := by
  unfold currentmeasureForm
  rw [← currentmeasure_trace_add (currentmeasure_random g l hf₁ hh)
    (currentmeasure_random g l hf₂ hh)]
  congr 1
  funext ω
  rw [filterOp_add (hamiltonian_isSelfAdjoint g ω) hf₁ hf₂, add_mul, add_mul]

theorem currentmeasure_mul_left (c : ℂ) {f : ℝ → ℂ} (h : ℝ → ℂ) (hf : Continuous f) :
    currentmeasureForm g l (fun x => c * f x) h = c * currentmeasureForm g l f h := by
  unfold currentmeasureForm
  rw [← currentmeasure_trace_smul]
  congr 1
  funext ω
  rw [filterOp_const_mul (hamiltonian_isSelfAdjoint g ω) c hf, smul_mul_assoc, smul_mul_assoc]

theorem currentmeasure_continuous_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) {u : ι → ℝ → ℂ}
    (hu : ∀ i, Continuous (u i)) : Continuous fun x => ∑ i ∈ s, c i * u i x :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (hu i)

theorem currentmeasure_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℂ) {u : ι → ℝ → ℂ}
    {h : ℝ → ℂ} (hu : ∀ i, Continuous (u i)) (hh : Continuous h) :
    currentmeasureForm g l (fun x => ∑ i ∈ s, c i * u i x) h =
      ∑ i ∈ s, c i * currentmeasureForm g l (u i) h := by
  induction s using Finset.cons_induction with
  | empty =>
    have h0 := currentmeasure_mul_left g l 0 h (f := fun _ => 0) continuous_const
    simpa using h0
  | cons i s hi ih =>
    have h1 : Continuous fun x => c i * u i x := continuous_const.mul (hu i)
    simp only [Finset.sum_cons]
    rw [currentmeasure_add_left g l h1 (currentmeasure_continuous_sum s c hu) hh, ih,
      currentmeasure_mul_left g l _ _ (hu i)]

theorem currentmeasure_sum_right {ι : Type*} (s : Finset ι) (c : ι → ℂ) {u : ι → ℝ → ℂ}
    {h : ℝ → ℂ} (hu : ∀ i, Continuous (u i)) (hh : Continuous h) :
    currentmeasureForm g l h (fun x => ∑ i ∈ s, c i * u i x) =
      ∑ i ∈ s, c i * currentmeasureForm g l h (u i) := by
  rw [currentmeasure_symm g l hh (currentmeasure_continuous_sum s c hu),
    currentmeasure_sum_left g l s c hu hh]
  exact Finset.sum_congr rfl fun i _ => by rw [currentmeasure_symm g l (hu i) hh]

variable {g} {M : ℝ}

/-- The correlation is bounded by the supremum norms over the spectral interval. -/
theorem currentmeasure_norm_le (hM : 2 * d + |g| ≤ M) (f h : ℝ → ℂ) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hf : ∀ x ∈ Set.Icc (-M) M, ‖f x‖ ≤ A) (hh : ∀ x ∈ Set.Icc (-M) M, ‖h x‖ ≤ B) :
    ‖currentmeasureForm g l f h‖ ≤ A * B * ‖(velocityOp l : Op d)‖ ^ 2 := by
  refine currentmeasure_trace_norm_le fun ω => ?_
  have hH := hamiltonian_isSelfAdjoint g ω
  have hN := (norm_hamiltonian_le g ω).trans hM
  have h1 := norm_filterOp_le hH f hN hA hf
  have h2 := norm_filterOp_le hH h hN hB hh
  have h3 : ‖filterOp f (hamiltonian g ω) * velocityOp l‖ ≤ A * ‖(velocityOp l : Op d)‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have h4 : ‖filterOp h (hamiltonian g ω) * velocityOp l‖ ≤ B * ‖(velocityOp l : Op d)‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  refine (norm_mul_le _ _).trans ((mul_le_mul h3 h4 (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

theorem currentmeasure_congr (hM : 2 * d + |g| ≤ M) {f f' h h' : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Icc (-M) M, f x = f' x) (hh : ∀ x ∈ Set.Icc (-M) M, h x = h' x) :
    currentmeasureForm g l f h = currentmeasureForm g l f' h' := by
  unfold currentmeasureForm
  congr 1
  funext ω
  have hN := (norm_hamiltonian_le g ω).trans hM
  rw [filterOp_congr (hamiltonian_isSelfAdjoint g ω) hN hf,
    filterOp_congr (hamiltonian_isSelfAdjoint g ω) hN hh]

/-- The correlation depends continuously on both functions. -/
theorem currentmeasure_sub_le (hM : 2 * d + |g| ≤ M) {f f' h h' : ℝ → ℂ} (hf : Continuous f)
    (hf' : Continuous f') (hh : Continuous h) (hh' : Continuous h') {A ε : ℝ} (hA : 0 ≤ A)
    (hε : 0 ≤ ε) (hfA : ∀ x ∈ Set.Icc (-M) M, ‖f x‖ ≤ A) (hhA : ∀ x ∈ Set.Icc (-M) M, ‖h x‖ ≤ A)
    (hff : ∀ x ∈ Set.Icc (-M) M, ‖f' x - f x‖ ≤ ε) (hhh : ∀ x ∈ Set.Icc (-M) M, ‖h' x - h x‖ ≤ ε) :
    ‖currentmeasureForm g l f' h' - currentmeasureForm g l f h‖ ≤
      ε * (2 * A + ε) * ‖(velocityOp l : Op d)‖ ^ 2 := by
  have hfd : Continuous fun x => f' x - f x := hf'.sub hf
  have hhd : Continuous fun x => h' x - h x := hh'.sub hh
  have e1 : currentmeasureForm g l f' h' =
      currentmeasureForm g l (fun x => f' x - f x) h' + currentmeasureForm g l f h' := by
    rw [← currentmeasure_add_left g l hfd hf hh']
    simp only [sub_add_cancel]
  have e2 : currentmeasureForm g l f h' =
      currentmeasureForm g l f (fun x => h' x - h x) + currentmeasureForm g l f h := by
    rw [currentmeasure_symm g l hf hh', currentmeasure_symm g l hf hhd,
      currentmeasure_symm g l hf hh, ← currentmeasure_add_left g l hhd hh hf]
    simp only [sub_add_cancel]
  have hh'A : ∀ x ∈ Set.Icc (-M) M, ‖h' x‖ ≤ ε + A := fun x hx => by
    have := norm_add_le (h' x - h x) (h x)
    rw [sub_add_cancel] at this
    exact this.trans (add_le_add (hhh x hx) (hhA x hx))
  have b1 := currentmeasure_norm_le l hM (fun x => f' x - f x) h' hε (add_nonneg hε hA) hff hh'A
  have b2 := currentmeasure_norm_le l hM f (fun x => h' x - h x) hA hε hfA hhh
  have e3 : currentmeasureForm g l f' h' - currentmeasureForm g l f h =
      currentmeasureForm g l (fun x => f' x - f x) h' +
        currentmeasureForm g l f (fun x => h' x - h x) := by
    rw [e1, e2]; ring
  rw [e3]
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans_eq ?_)
  ring

end Form

/-! ## Positivity -/

private theorem currentmeasure_star_velocity (l : Fin d) :
    star (velocityOp l : Op d) = velocityOp l := by
  have h1 := star_shiftOp (unitSite l)
  have h2 := star_shiftOp (-unitSite l)
  rw [neg_neg] at h2
  rw [ContinuousLinearMap.star_eq_adjoint] at h1 h2 ⊢
  unfold velocityOp
  rw [map_smulₛₗ, map_sub, h1, h2, map_neg, Complex.conj_I, neg_neg]
  module

/-- The correlation of two continuous nonnegative functions is nonnegative. The proof writes it as `𝔼‖√w(H)
v_l √u(H) e₀‖²`. -/
theorem currentmeasure_nonneg (g : ℝ) (l : Fin d) {u w : ℝ → ℝ} (hu : Continuous u)
    (hw : Continuous w) (hu0 : ∀ x, 0 ≤ u x) (hw0 : ∀ x, 0 ≤ w x) :
    ∃ r : ℝ≥0, currentmeasureForm g l (fun x => (u x : ℂ)) (fun x => (w x : ℂ)) = (r : ℂ) := by
  set p : ℝ → ℂ := fun x => (√(u x) : ℂ) with hp
  set q : ℝ → ℂ := fun x => (√(w x) : ℂ) with hq
  have hpc : Continuous p := Complex.continuous_ofReal.comp hu.sqrt
  have hqc : Continuous q := Complex.continuous_ofReal.comp hw.sqrt
  have hpp : (fun x => (u x : ℂ)) = fun x => p x * p x := by
    funext x
    rw [hp, ← Complex.ofReal_mul, Real.mul_self_sqrt (hu0 x)]
  have hqq : (fun x => (w x : ℂ)) = fun x => q x * q x := by
    funext x
    rw [hq, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 x)]
  have hps : ∀ ω : Disorder d, star (filterOp p (hamiltonian g ω)) =
      filterOp p (hamiltonian g ω) := fun ω => by
    rw [star_filterOp (hamiltonian_isSelfAdjoint g ω)]
    simp only [hp, Complex.conj_ofReal]
  have hqs : ∀ ω : Disorder d, star (filterOp q (hamiltonian g ω)) =
      filterOp q (hamiltonian g ω) := fun ω => by
    rw [star_filterOp (hamiltonian_isSelfAdjoint g ω)]
    simp only [hq, Complex.conj_ofReal]
  have hP := random_filterOp d g hpc
  have hQ := random_filterOp d g hqc
  have hV := random_velocityOp l
  have hR := random_mul (random_mul hP hV) (random_mul hQ (random_mul hQ hV))
  have hcyc := trace_cyclic_proof _ _ hP.1 hR.1 hP.2 hR.2
  have hform : currentmeasureForm g l (fun x => (u x : ℂ)) (fun x => (w x : ℂ)) =
      traceVol fun ω : Disorder d =>
        star (filterOp q (hamiltonian g ω) * velocityOp l * filterOp p (hamiltonian g ω)) *
          (filterOp q (hamiltonian g ω) * velocityOp l * filterOp p (hamiltonian g ω)) := by
    rw [hpp, hqq]
    unfold currentmeasureForm
    refine Eq.trans ?_ (hcyc.trans ?_)
    · congr 1
      funext ω
      rw [filterOp_mul (hamiltonian_isSelfAdjoint g ω) hpc hpc,
        filterOp_mul (hamiltonian_isSelfAdjoint g ω) hqc hqc]
      simp only [mul_assoc]
    · congr 1
      funext ω
      simp only [star_mul, hps, hqs, currentmeasure_star_velocity, mul_assoc]
  refine ⟨⟨∫ ω, ‖(filterOp q (hamiltonian g ω) * velocityOp l *
    filterOp p (hamiltonian g ω)) (delta 0)‖ ^ 2 ∂disorder d,
      integral_nonneg fun ω => sq_nonneg _⟩, ?_⟩
  rw [hform, Fields.trace_star_mul]
  rfl

/-! ## The atomic measures of a partition of unity -/

/-- A finite partition of unity on `[-M,M]` with the mesh `ρ`. -/
theorem currentmeasure_partition (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (n : ℕ) (a : Fin n → Set.Icc (-M) M) (u : Fin n → ℝ → ℝ), (∀ i, Continuous (u i)) ∧
      (∀ i x, 0 ≤ u i x) ∧ (∀ x ∈ Set.Icc (-M) M, ∑ i, u i x = 1) ∧
        ∀ i x, u i x ≠ 0 → |(a i : ℝ) - x| < ρ := by
  obtain ⟨t, htK, htf, htc⟩ := (isCompact_Icc (a := -M) (b := M)).finite_cover_balls hρ
  have : Fintype t := htf.fintype
  let e := Fintype.equivFin t
  let a : Fin (Fintype.card t) → Set.Icc (-M) M := fun i => ⟨(e.symm i).1, htK (e.symm i).2⟩
  have hcov : Set.Icc (-M) M ⊆ ⋃ i, Metric.ball (a i : ℝ) ρ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (htc hx)
    refine Set.mem_iUnion.2 ⟨e ⟨y, hy⟩, ?_⟩
    simpa [a] using hxy
  obtain ⟨u, hus, hu1, hu0, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun i => Metric.isOpen_ball) (isCompact_Icc (a := -M) (b := M)) hcov
  refine ⟨_, a, fun i => u i, fun i => (u i).continuous, fun i x => (hu0 i x).1, fun x hx => ?_,
    fun i x hx => ?_⟩
  · simpa using hu1 hx
  · have h := hus i (subset_tsupport _ hx)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at h
    exact h

/-- The interpolation of `f` by a fine partition of unity is uniformly close to `f`. -/
theorem currentmeasure_interpolation {M ρ ε : ℝ} {n : ℕ} {a : Fin n → Set.Icc (-M) M}
    {u : Fin n → ℝ → ℝ} (hu0 : ∀ i x, 0 ≤ u i x) (hu1 : ∀ x ∈ Set.Icc (-M) M, ∑ i, u i x = 1)
    (hua : ∀ i x, u i x ≠ 0 → |(a i : ℝ) - x| < ρ) {f : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, |x - y| < ρ → ‖f x - f y‖ ≤ ε)
    (x : ℝ) (hx : x ∈ Set.Icc (-M) M) :
    ‖(∑ i, f (a i) * (u i x : ℂ)) - f x‖ ≤ ε := by
  have h1 : f x = ∑ i, f x * (u i x : ℂ) := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hu1 x hx, Complex.ofReal_one, mul_one]
  have h2 : (∑ i, f (a i) * (u i x : ℂ)) - f x = ∑ i, (f (a i) - f x) * (u i x : ℂ) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← h1]
  rw [h2]
  calc ‖∑ i, (f (a i) - f x) * (u i x : ℂ)‖ ≤ ∑ i, ε * u i x := by
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu0 i x)]
        by_cases h0 : u i x = 0
        · rw [h0, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (hf _ (a i).2 _ hx (hua i x h0)) (hu0 i x)
    _ = ε := by rw [← Finset.mul_sum, hu1 x hx, mul_one]

/-- For every mesh `ρ` there is an atomic measure on `[-M,M]²` whose integrals of `f(a) h(b)` are
close to the correlation `S(f,h)`, with an error controlled by the oscillation of `f` and `h`. -/
theorem currentmeasure_atomic {g : ℝ} (l : Fin d) {M : ℝ} (hM : 2 * d + |g| ≤ M) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ μ : FiniteMeasure (Set.Icc (-M) M × Set.Icc (-M) M), ∀ f h : ℝ → ℂ, Continuous f →
      Continuous h → ∀ A ε : ℝ, 0 ≤ A → 0 ≤ ε → (∀ x ∈ Set.Icc (-M) M, ‖f x‖ ≤ A) →
      (∀ x ∈ Set.Icc (-M) M, ‖h x‖ ≤ A) →
      (∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, |x - y| < ρ → ‖f x - f y‖ ≤ ε) →
      (∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, |x - y| < ρ → ‖h x - h y‖ ≤ ε) →
      ‖∫ p, f p.1 * h p.2 ∂(μ : Measure (Set.Icc (-M) M × Set.Icc (-M) M)) -
        currentmeasureForm g l f h‖ ≤ ε * (2 * A + ε) * ‖(velocityOp l : Op d)‖ ^ 2 := by
  obtain ⟨n, a, u, huc, hu0, hu1, hua⟩ := currentmeasure_partition M hρ
  choose r hr using fun i j => currentmeasure_nonneg g l (huc i) (huc j) (hu0 i) (hu0 j)
  let ν : Measure (Set.Icc (-M) M × Set.Icc (-M) M) :=
    ∑ i, ∑ j, r i j • Measure.dirac (a i, a j)
  have hν : IsFiniteMeasure ν := by infer_instance
  refine ⟨⟨ν, hν⟩, fun f h hf hh A ε hA hε hfA hhA hfo hho => ?_⟩
  have huC : ∀ i, Continuous fun x => (u i x : ℂ) := fun i =>
    Complex.continuous_ofReal.comp (huc i)
  have hint : ∫ p, f p.1 * h p.2 ∂ν = currentmeasureForm g l
      (fun x => ∑ i, f (a i) * (u i x : ℂ)) (fun x => ∑ i, h (a i) * (u i x : ℂ)) := by
    have hF : Continuous fun x => ∑ j, h (a j) * (u j x : ℂ) :=
      currentmeasure_continuous_sum _ _ huC
    have hi : ∀ i j, Integrable (fun p : Set.Icc (-M) M × Set.Icc (-M) M => f p.1 * h p.2)
        (r i j • Measure.dirac (a i, a j)) := fun i j =>
      (integrable_dirac enorm_lt_top).smul_measure_nnreal
    rw [currentmeasure_sum_left g l _ _ huC hF, integral_finsetSum_measure fun i _ =>
      integrable_finsetSum_measure.2 fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum_measure fun j _ => hi i j, currentmeasure_sum_right g l _ _ huC (huC i),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul_nnreal_measure, integral_dirac, hr i j, NNReal.smul_def, Complex.real_smul]
    ring
  change ‖∫ p, f p.1 * h p.2 ∂ν - _‖ ≤ _
  rw [hint]
  exact currentmeasure_sub_le l hM hf (currentmeasure_continuous_sum _ _ huC) hh
    (currentmeasure_continuous_sum _ _ huC) hA hε hfA hhA
    (currentmeasure_interpolation hu0 hu1 hua hfo) (currentmeasure_interpolation hu0 hu1 hua hho)

/-! ## Existence -/

/-- The atomic measures of finer and finer partitions recover the correlation `S(f,h)`. -/
theorem currentmeasure_atomic_tendsto {g : ℝ} (l : Fin d) {M : ℝ}
    {μ : ℕ → FiniteMeasure (Set.Icc (-M) M × Set.Icc (-M) M)}
    (hμ : ∀ n : ℕ, ∀ f h : ℝ → ℂ, Continuous f →
      Continuous h → ∀ A ε : ℝ, 0 ≤ A → 0 ≤ ε → (∀ x ∈ Set.Icc (-M) M, ‖f x‖ ≤ A) →
      (∀ x ∈ Set.Icc (-M) M, ‖h x‖ ≤ A) →
      (∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, |x - y| < 1 / ((n : ℝ) + 1) →
        ‖f x - f y‖ ≤ ε) →
      (∀ x ∈ Set.Icc (-M) M, ∀ y ∈ Set.Icc (-M) M, |x - y| < 1 / ((n : ℝ) + 1) →
        ‖h x - h y‖ ≤ ε) →
      ‖∫ p, f p.1 * h p.2 ∂(μ n : Measure (Set.Icc (-M) M × Set.Icc (-M) M)) -
        currentmeasureForm g l f h‖ ≤ ε * (2 * A + ε) * ‖(velocityOp l : Op d)‖ ^ 2)
    {f h : ℝ → ℂ} (hf : Continuous f) (hh : Continuous h) :
    Tendsto (fun n => ∫ p, f p.1 * h p.2 ∂(μ n : Measure (Set.Icc (-M) M × Set.Icc (-M) M)))
      atTop (𝓝 (currentmeasureForm g l f h)) := by
  have hK := isCompact_Icc (a := -M) (b := M)
  obtain ⟨A₁, hA₁⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨A₂, hA₂⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  set A := max 0 (max A₁ A₂) with hAdef
  have hA : 0 ≤ A := le_max_left _ _
  have hfA : ∀ x ∈ Set.Icc (-M) M, ‖f x‖ ≤ A := fun x hx =>
    (hA₁ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hhA : ∀ x ∈ Set.Icc (-M) M, ‖h x‖ ≤ A := fun x hx =>
    (hA₂ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- the modulus of continuity on the spectral interval
  have hosc : ∀ {φ : ℝ → ℂ}, Continuous φ → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.Icc (-M) M,
      ∀ y ∈ Set.Icc (-M) M, |x - y| < 1 / ((n : ℝ) + 1) → ‖φ x - φ y‖ ≤ ε := by
    intro φ hφ ε hε
    obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuousOn_iff.1
      (hK.uniformContinuousOn_of_continuous hφ.continuousOn) ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
      with n hn x hx y hy hxy
    rw [← dist_eq_norm]
    exact (hδφ x hx y hy (by rw [Real.dist_eq]; exact hxy.trans hn)).le
  rw [Metric.tendsto_atTop]
  intro κ hκ
  have hlim : Tendsto (fun ε : ℝ => ε * (2 * A + ε) * ‖(velocityOp l : Op d)‖ ^ 2) (𝓝[>] 0)
      (𝓝 0) := by
    have hc : Continuous fun ε : ℝ => ε * (2 * A + ε) * ‖(velocityOp l : Op d)‖ ^ 2 := by
      fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  obtain ⟨ε, hεκ, hε⟩ :=
    ((hlim.eventually_lt_const hκ).and self_mem_nhdsWithin).exists
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hosc hf ε hε).and (hosc hh ε hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact (hμ n f h hf hh A ε hA (le_of_lt hε) hfA hhA (hN n hn).1 (hN n hn).2).trans_lt hεκ

/-- The existence of the current--current spectral measure. -/
theorem currentmeasure_exists (g : ℝ) (l : Fin d) :
    ∃ m : Measure (ℝ × ℝ), IsCurrentMeasure (d := d) g l m := by
  set M : ℝ := 2 * d + |g| with hMdef
  have hρ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose μ hμ using fun n : ℕ => currentmeasure_atomic (g := g) l hMdef.ge (hρ n)
  -- the masses are bounded
  set C : ℝ≥0 := ‖currentmeasureForm g l (fun _ => 1) (fun _ => 1)‖₊ with hC
  have hmass : ∀ n, (μ n).mass ≤ C := by
    intro n
    have h1 := hμ n (fun _ => 1) (fun _ => 1) continuous_const continuous_const 1 0 zero_le_one
      le_rfl (by simp) (by simp) (by simp) (by simp)
    rw [zero_mul, zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
    rw [hC, ← h1, ← NNReal.coe_le_coe, coe_nnnorm]
    simp only [mul_one, integral_const, Complex.real_smul, Complex.norm_real]
    exact le_abs_self _
  -- a weak limit along an ultrafilter
  obtain ⟨m, -, hm⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace
    (Set.Icc (-M) M × Set.Icc (-M) M) C).ultrafilter_le_nhds ((hyperfilter ℕ).map μ)
      (by
        rw [Ultrafilter.coe_map, le_principal_iff]
        exact Filter.mem_map.2 (Filter.univ_mem' hmass))
  have hlim : Tendsto μ (hyperfilter ℕ) (𝓝 m) := hm
  have hιm : Measurable fun p : Set.Icc (-M) M × Set.Icc (-M) M => ((p.1 : ℝ), (p.2 : ℝ)) := by
    fun_prop
  refine ⟨(m : Measure (Set.Icc (-M) M × Set.Icc (-M) M)).map fun p => ((p.1 : ℝ), (p.2 : ℝ)),
    inferInstance, fun f h hf _ hh _ => ?_⟩
  rw [integral_map hιm.aemeasurable (by fun_prop)]
  have hc : Continuous fun p : Set.Icc (-M) M × Set.Icc (-M) M => f p.1 * h p.2 := by fun_prop
  have h1 := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 hlim
    (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩)
  have h2 := (currentmeasure_atomic_tendsto l hμ hf hh).mono_left Nat.hyperfilter_le_atTop
  exact tendsto_nhds_unique h1 h2

/-! ## Uniqueness -/

/-- A continuous cutoff with values in `[0,1]`, equal to `1` on `[-n,n]` and to `0` outside
`[-n-1,n+1]`. -/
noncomputable def currentmeasureCutoff (n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (n + 1 - |x|))

theorem currentmeasure_cutoff_continuous (n : ℕ) : Continuous (currentmeasureCutoff n) := by
  unfold currentmeasureCutoff
  fun_prop

theorem currentmeasure_cutoff_norm_le (n : ℕ) (x : ℝ) : ‖(currentmeasureCutoff n x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, currentmeasureCutoff, Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem currentmeasure_cutoff_eq_one {n : ℕ} {x : ℝ} (hx : |x| ≤ n) :
    currentmeasureCutoff n x = 1 := by
  rw [currentmeasureCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem currentmeasure_cutoff_compact (n : ℕ) (f : ℝ → ℂ) :
    HasCompactSupport fun x => (currentmeasureCutoff n x : ℂ) * f x := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -((n : ℝ) + 1)) (b := n + 1)) fun x hx => ?_
  have h : (n : ℝ) + 1 < |x| := by
    by_contra h
    exact hx (abs_le.1 (not_lt.1 h))
  have h0 : currentmeasureCutoff n x = 0 := by
    rw [currentmeasureCutoff, max_eq_left]
    exact (min_le_right _ _).trans (by linarith)
  rw [h0, Complex.ofReal_zero, zero_mul]

/-- The identities of the current--current spectral measure hold for all bounded continuous
functions, not only for those with compact support. -/
theorem currentmeasure_integral_bounded {g : ℝ} {l : Fin d} {m : Measure (ℝ × ℝ)}
    (hm : IsCurrentMeasure (d := d) g l m) {f h : ℝ → ℂ} (hf : Continuous f) (hh : Continuous h)
    {A B : ℝ} (hA : ∀ x, ‖f x‖ ≤ A) (hB : ∀ x, ‖h x‖ ≤ B) :
    ∫ p, f p.1 * h p.2 ∂m =
      traceVol fun ω : Disorder d => filterOp f (hamiltonian g ω) * velocityOp l *
        (filterOp h (hamiltonian g ω) * velocityOp l) := by
  have := hm.finite
  have hχ : ∀ n, Continuous fun x => (currentmeasureCutoff n x : ℂ) := fun n =>
    Complex.continuous_ofReal.comp (currentmeasure_cutoff_continuous n)
  have hχf : ∀ n, Continuous fun x => (currentmeasureCutoff n x : ℂ) * f x := fun n =>
    (hχ n).mul hf
  have hχh : ∀ n, Continuous fun x => (currentmeasureCutoff n x : ℂ) * h x := fun n =>
    (hχ n).mul hh
  have hcut : ∀ {φ : ℝ → ℂ} {D : ℝ}, (∀ x, ‖φ x‖ ≤ D) → ∀ (n : ℕ) (x : ℝ),
      ‖(currentmeasureCutoff n x : ℂ) * φ x‖ ≤ D := by
    intro φ D hφ n x
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (currentmeasure_cutoff_norm_le n x)).trans (hφ x)
  have hone : ∀ x : ℝ, ∀ᶠ n : ℕ in atTop, currentmeasureCutoff n x = 1 := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    filter_upwards [eventually_ge_atTop N] with n hn
    exact currentmeasure_cutoff_eq_one (hN.trans (by exact_mod_cast hn))
  have h1 : Tendsto (fun n : ℕ => ∫ p, ((currentmeasureCutoff n p.1 : ℂ) * f p.1) *
      ((currentmeasureCutoff n p.2 : ℂ) * h p.2) ∂m) atTop (𝓝 (∫ p, f p.1 * h p.2 ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => A * B) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun p => ?_) (.of_forall fun p => ?_)
    · have h1 := (hχf n).comp (continuous_fst (X := ℝ) (Y := ℝ))
      have h2 := (hχh n).comp (continuous_snd (X := ℝ) (Y := ℝ))
      exact (h1.mul h2).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (hcut hA n _) (hcut hB n _) (norm_nonneg _) ((norm_nonneg _).trans (hA p.1))
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hone p.1, hone p.2] with n h1 h2
      rw [h1, h2, Complex.ofReal_one, one_mul, one_mul]
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * d + |g|)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [hm.integral_eq _ _ (hχf n) (currentmeasure_cutoff_compact n f) (hχh n)
    (currentmeasure_cutoff_compact n h)]
  have hn' : 2 * (d : ℝ) + |g| ≤ n := hN.trans (by exact_mod_cast hn)
  refine currentmeasure_congr l hn' (fun x hx => ?_) (fun x hx => ?_) <;>
  rw [currentmeasure_cutoff_eq_one (abs_le.2 hx), Complex.ofReal_one, one_mul]

/-- The identities determine the current--current spectral measure. -/
theorem currentmeasure_unique {g : ℝ} {l : Fin d} {m m' : Measure (ℝ × ℝ)}
    (hm : IsCurrentMeasure (d := d) g l m) (hm' : IsCurrentMeasure (d := d) g l m') : m = m' := by
  have := hm.finite
  have := hm'.finite
  refine Measure.ext_of_integral_mul_boundedContinuousFunction fun f h => ?_
  have hb : ∀ φ : ℝ →ᵇ ℝ, (Continuous fun x => (φ x : ℂ)) ∧ ∀ x, ‖(φ x : ℂ)‖ ≤ ‖φ‖ := fun φ =>
    ⟨Complex.continuous_ofReal.comp φ.continuous, fun x => by
      rw [Complex.norm_real]
      exact φ.norm_coe_le_norm x⟩
  have h1 := currentmeasure_integral_bounded hm (hb f).1 (hb h).1 (hb f).2 (hb h).2
  have h2 := currentmeasure_integral_bounded hm' (hb f).1 (hb h).1 (hb f).2 (hb h).2
  have h3 := h1.trans h2.symm
  simp only [← Complex.ofReal_mul, integral_complex_ofReal] at h3
  exact Complex.ofReal_injective h3

/-- The current--current spectral measure exists, and its identities determine it. -/
theorem current_measure_existsUnique_proof (g : ℝ) (l : Fin d) :
    ∃! m : Measure (ℝ × ℝ), IsCurrentMeasure (d := d) g l m := by
  obtain ⟨m, hm⟩ := currentmeasure_exists g l
  exact ⟨m, hm, fun m' hm' => currentmeasure_unique hm' hm⟩

end AndersonDiffusion
