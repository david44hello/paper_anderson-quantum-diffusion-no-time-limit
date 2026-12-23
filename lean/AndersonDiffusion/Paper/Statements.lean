-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Finite
public import AndersonDiffusion.Defs.Steps
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import AndersonDiffusion.Proofs.Trace
public import AndersonDiffusion.Proofs.Evolution
public import AndersonDiffusion.Proofs.Boltzmann
public import AndersonDiffusion.Proofs.Elementary
public import AndersonDiffusion.Proofs.FilterBounds
public import AndersonDiffusion.Proofs.PropagatorDecay
public import AndersonDiffusion.Proofs.SurvivorRows
public import AndersonDiffusion.Proofs.ModelRows
public import AndersonDiffusion.Proofs.Drude
public import AndersonDiffusion.Proofs.Kubo
public import AndersonDiffusion.Proofs.Comparison
public import AndersonDiffusion.Proofs.Quadratic
public import AndersonDiffusion.Proofs.Convergence
public import AndersonDiffusion.Proofs.Lorentzian
public import AndersonDiffusion.Proofs.Plancherel
public import AndersonDiffusion.Proofs.Equicontinuity
public import AndersonDiffusion.Proofs.ShortTime
public import AndersonDiffusion.Proofs.CurrentMeasure
public import AndersonDiffusion.Proofs.DeterministicTime
public import AndersonDiffusion.Proofs.Spreading
public import AndersonDiffusion.Proofs.PhysicalLimit
public import AndersonDiffusion.Proofs.BandFilter
public import AndersonDiffusion.Proofs.PositiveMass
public import AndersonDiffusion.Proofs.Quenched

/-!
# The numbered statements of the paper

Each theorem states one result or one displayed step of the paper, named by its number there, with
`g` for the disorder strength `λ`.

Some theorems have an earlier step of the proof as a hypothesis: `ShellRegularity` (Section 1.1),
`PhysicalRowLimit` (the limit (3.11)) or `AbelQuantiles` (the limit (1.8)). In the finite-volume
steps of Lemma 3.2(1) and Proposition 3.4(1) the hypothesis is a comparison of quadratic forms. All
these steps are proved in this library, and `Paper.Main` has the main theorems without such
hypotheses.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology Matrix
open scoped ENNReal InnerProductSpace ComplexOrder

variable {d : ℕ}

/-! ## The model (Section 1.1) -/

/-- The Hamiltonian (1.1): `(Hψ)(x) = -∑ⱼ (ψ(x+eⱼ) + ψ(x-eⱼ)) + g V_x ψ(x)`. -/
theorem eq_1_1_hamiltonian (g : ℝ) (ω : Disorder d) (ψ : State d) (x : Site d) :
    (hamiltonian g ω ψ) x =
      -∑ j, (ψ (x + unitSite j) + ψ (x - unitSite j)) + (g : ℂ) * (ω x : ℝ) * ψ x :=
  eq_1_1_hamiltonian_proof g ω ψ x

/-- The Hamiltonian is self-adjoint, with norm at most `2d + |g|`. -/
theorem hamiltonian_selfAdjoint (g : ℝ) (ω : Disorder d) :
    IsSelfAdjoint (hamiltonian g ω) ∧ ‖hamiltonian g ω‖ ≤ 2 * d + |g| :=
  hamiltonian_selfAdjoint_proof g ω

/-- The evolution `U_t = exp(-itH)` is a unitary group which solves the Schrödinger equation. -/
theorem evolution_group (g : ℝ) (ω : Disorder d) :
    (∀ t, evol (hamiltonian g ω) t ∈ unitary (Op d)) ∧
      (∀ s t, evol (hamiltonian g ω) (s + t) =
        evol (hamiltonian g ω) s * evol (hamiltonian g ω) t) ∧
      ∀ t, HasDerivAt (evol (hamiltonian g ω))
        (-(Complex.I • (hamiltonian g ω * evol (hamiltonian g ω) t))) t :=
  evolution_group_proof g ω

/-- For `Im z > 0` the resolvent `G(z)` is the inverse of `H - z`, with norm at most `1/Im z`. -/
theorem resolvent_inverse (g : ℝ) (ω : Disorder d) (z : ℂ) (hz : 0 < z.im) :
    resolventOp (hamiltonian g ω) z * (hamiltonian g ω - z • 1) = 1 ∧
      (hamiltonian g ω - z • 1) * resolventOp (hamiltonian g ω) z = 1 ∧
      ‖resolventOp (hamiltonian g ω) z‖ ≤ z.im⁻¹ :=
  resolvent_inverse_proof g ω z hz

/-- The bounded operator `v_l` is the commutator `i[H, X_l]` on the domain of `X_l`. -/
theorem velocity_commutator (g : ℝ) (ω : Disorder d) (l : Fin d) (ψ χ : State d)
    (hχ : ∀ x, χ x = (x l : ℂ) * ψ x) (x : Site d) :
    (velocityOp l ψ) x =
      Complex.I * ((hamiltonian g ω χ) x - (x l : ℂ) * (hamiltonian g ω ψ) x) :=
  velocity_commutator_proof g ω l ψ χ hχ x

/-- The free operator `H₀` is the multiplication by `a(q)` on the momentum cell:
`⟨e_x, f(H₀) e₀⟩ = ∫ exp(i q·x) f(a(q)) dq/(2π)ᵈ` for continuous `f`. -/
theorem free_spectral (f : ℝ → ℂ) (hf : Continuous f) (x : Site d) :
    (filterOp f (freeH d) (delta 0)) x =
      ∫ q, Complex.exp (Complex.I * (∑ j, q j * (x j : ℝ) : ℝ)) * f (dispersion q) ∂momentum d :=
  free_spectral_proof f hf x

/-! ## From the damped resolvent to the true resolvent (Section 2) -/

/-- The choice (2.1) of the stage: with `s_j = s₀ 4^{n₀ - j}`, every `η ∈ (0, s₀/3]` has
`η/s_m ∈ [1/3, 4/3]` for some `m ≥ n₀`. In the paper `s₀ = s_{n₀} = g²/3`. -/
theorem eq_2_1_schedule (s₀ η : ℝ) (n₀ : ℕ) (hη : 0 < η) (hηs : η ≤ s₀ / 3) :
    ∃ m : ℕ, n₀ ≤ m ∧ η / (s₀ / 4 ^ (m - n₀)) ∈ Set.Icc (1 / 3 : ℝ) (4 / 3) :=
  eq_2_1_schedule_proof s₀ η n₀ hη hηs

/-- The scale ratios of the sweeps, for `s, η > 0`: `(s/4 + η)/(s + η) ∈ [1/4, 7/16]` if `η ≤ s/3`, and
`η/(s + η) ∈ [1/4, 4/7]` if `η/s ∈ [1/3, 4/3]`. -/
theorem sweep_ratios (s η : ℝ) (hs : 0 < s) (hη : 0 < η) :
    (η ≤ s / 3 → (s / 4 + η) / (s + η) ∈ Set.Icc (1 / 4 : ℝ) (7 / 16)) ∧
      (η / s ∈ Set.Icc (1 / 3 : ℝ) (4 / 3) → η / (s + η) ∈ Set.Icc (1 / 4 : ℝ) (4 / 7)) :=
  sweep_ratios_proof s η hs hη

/-- The bound `ε_*(g) = C ∑_{j > n₀} 2^j exp(-4^{cj})`, with `c, c₁ > 0` and `4^{n₀} ≥ c₁/g²`, decays faster
than every power of `g` as `g ↓ 0` (Lemma 2.2). -/
theorem lemma_2_2_series_decay (C c c₁ : ℝ) (hc : 0 < c) (hc₁ : 0 < c₁) (p : ℕ)
    (n₀ : ℝ → ℕ) (hn : ∀ g, 0 < g → g < 1 → c₁ / g ^ 2 ≤ 4 ^ n₀ g) :
    (∀ n : ℕ, Summable fun j : ℕ =>
        (2 : ℝ) ^ (n + 1 + j) * Real.exp (-(4 : ℝ) ^ (c * (n + 1 + j)))) ∧
      Tendsto (fun g : ℝ => (g ^ p)⁻¹ * (C * ∑' j : ℕ,
        (2 : ℝ) ^ (n₀ g + 1 + j) * Real.exp (-(4 : ℝ) ^ (c * (n₀ g + 1 + j))))) (𝓝[>] 0) (𝓝 0) :=
  lemma_2_2_series_decay_proof C c c₁ hc hc₁ p n₀ hn

/-- The identity (2.10) for Hermitian `B`, `C` and `Im ζ > 0`:
`f_ζ(B) - f_ζ(C) = (1 - ζB)⁻¹ (B - C) (1 - ζC)⁻¹`. -/
theorem eq_2_10 {n : Type*} [Fintype n] [DecidableEq n] (ζ : ℂ) (hζ : 0 < ζ.im)
    (B C : Matrix n n ℂ) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    cayley ζ B - cayley ζ C = (1 - ζ • B)⁻¹ * (B - C) * (1 - ζ • C)⁻¹ :=
  eq_2_10_proof ζ hζ B C hB hC

/-- The bounds (2.11) for Hermitian `B`, `C` and `Im ζ > 0`, with explicit constants. -/
theorem eq_2_11 {n : Type*} [Fintype n] [DecidableEq n] (ζ : ℂ) (hζ : 0 < ζ.im)
    (B C : Matrix n n ℂ) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    hsSq (cayley ζ B - cayley ζ C) ≤ (‖ζ‖ / ζ.im) ^ 4 * hsSq (B - C) ∧
      hsSq (cayley ζ B - cayley ζ C) ≤ (2 / ζ.im) ^ 2 * (B - C).rank :=
  eq_2_11_proof ζ hζ B C hB hC

/-- The step from (2.12) to (2.13): the Cauchy--Schwarz bound for the squared entries. -/
theorem eq_2_13_step {m n : Type*} [Fintype m] [Fintype n] (M K : Matrix m n ℂ) :
    ∑ i, ∑ j, |‖M i j‖ ^ 2 - ‖K i j‖ ^ 2| ≤ √(hsSq (M - K)) * (√(hsSq M) + √(hsSq K)) :=
  eq_2_13_step_proof M K

/-! ## An explicit random walk (Section 3) -/

/-- The normalization of the symbol (3.1), if `t₀ > 0`, `Im r > 0` and `r` is the average of the propagator over
the momentum grid: `F̂₀(0) = 1`, and `F̂₀` is real, even and bounded by one. -/
theorem eq_3_1_symbol {L : ℕ} [NeZero L] (E t₀ : ℝ) (r : ℂ) (ht : 0 < t₀) (hr : 0 < r.im)
    (hfix : r = (∑ q : Fin d → ZMod L, gridPropagator E t₀ r q) / (L : ℂ) ^ d)
    (k : Fin d → ZMod L) :
    gridSymbol (d := d) (L := L) E t₀ r 0 = 1 ∧ (gridSymbol E t₀ r k).im = 0 ∧
      gridSymbol E t₀ r (-k) = gridSymbol E t₀ r k ∧ ‖gridSymbol E t₀ r k‖ ≤ 1 :=
  eq_3_1_symbol_proof E t₀ r ht hr hfix k

/-- The affine recursion behind Lemma 3.2(1): if each stage changes a nonnegative form by the
affine update with ratio `θ ∈ [0,1]` up to the factors `1 ± ε`, and the diagonal terms are `b ≥ 0` up to the
factors `1 ± ρ`, with `ε, ρ ∈ [0,1)`, then the final value is `τ X₀ + (1 - τ) b` up to the product of the factors,
with `τ` the product of the ratios. -/
theorem lemma_3_2_1_recursion (X B θ ε : ℕ → ℝ) (b ρ : ℝ) (M : ℕ) (hX : 0 ≤ X 0) (hb : 0 ≤ b)
    (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) (hθ : ∀ n, θ n ∈ Set.Icc (0 : ℝ) 1)
    (hε : ∀ n, ε n ∈ Set.Ico (0 : ℝ) 1)
    (hB : ∀ n, B n ∈ Set.Icc ((1 - ρ) * b) ((1 + ρ) * b))
    (hstep : ∀ n, X (n + 1) ∈ Set.Icc ((1 - ε n) * (θ n * X n + (1 - θ n) * B n))
      ((1 + ε n) * (θ n * X n + (1 - θ n) * B n))) :
    X M ∈ Set.Icc
      ((1 - ρ) * (∏ n ∈ Finset.range M, (1 - ε n)) *
        ((∏ n ∈ Finset.range M, θ n) * X 0 + (1 - ∏ n ∈ Finset.range M, θ n) * b))
      ((1 + ρ) * (∏ n ∈ Finset.range M, (1 + ε n)) *
        ((∏ n ∈ Finset.range M, θ n) * X 0 + (1 - ∏ n ∈ Finset.range M, θ n) * b)) :=
  lemma_3_2_1_recursion_proof X B θ ε b ρ M hX hb hρ hθ hε hB hstep

/-- Lemma 3.2(2): for `p > 0`, `τ ∈ (0,1]`, a symmetric doubly stochastic `F₀` and the neutral inverse `X₀` of
`D₀ = p²(1 - F₀)`, the reference form `τ X₀ + (1 - τ) p⁻²` is inverted on neutral charges by
`p²(1 - Q)`, where `Q = ∑_{r ≥ 1} τ(1 - τ)^{r-1} F₀^r` is symmetric and doubly stochastic. -/
theorem lemma_3_2_2 {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (F₀ X₀ : Matrix n n ℝ)
    (p τ : ℝ) (hp : 0 < p) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hsymm : F₀.IsSymm)
    (hpos : ∀ i j, 0 ≤ F₀ i j) (hrow : ∀ i, ∑ j, F₀ i j = 1)
    (hX : X₀ * (p ^ 2 • (1 - F₀)) = 1 - Matrix.of fun _ _ => (Fintype.card n : ℝ)⁻¹) :
    ∃ Q : Matrix n n ℝ,
      HasSum (fun r : ℕ => (τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) Q ∧ Q.IsSymm ∧
        (∀ i j, 0 ≤ Q i j) ∧ (∀ i, ∑ j, Q i j = 1) ∧
        (τ • X₀ + ((1 - τ) * (p ^ 2)⁻¹) • (1 - Matrix.of fun _ _ => (Fintype.card n : ℝ)⁻¹)) *
            (p ^ 2 • (1 - Q)) = 1 - Matrix.of fun _ _ => (Fintype.card n : ℝ)⁻¹ :=
  lemma_3_2_2_proof F₀ X₀ p τ hp hτ hsymm hpos hrow hX

/-- Lemma 3.2(3), for `τ ∈ (0,1]`: an eigenvector of the one-step kernel `F₀` with eigenvalue `f ∈ [-1,1]` is an
eigenvector of `p²(1 - Q)` with eigenvalue `p² m_τ(f)`; moreover `m_τ ∈ [0,2]` and (3.6) holds. -/
theorem lemma_3_2_3 {n : Type*} [Fintype n] [DecidableEq n] (F₀ Q : Matrix n n ℝ) (p τ f : ℝ)
    (ψ : n → ℂ) (hτ : τ ∈ Set.Ioc (0 : ℝ) 1) (hf : f ∈ Set.Icc (-1 : ℝ) 1)
    (hQ : HasSum (fun r : ℕ => (τ * (1 - τ) ^ r) • F₀ ^ (r + 1)) Q)
    (hψ : F₀.map Complex.ofReal *ᵥ ψ = (f : ℂ) • ψ) :
    (p ^ 2 • (1 - Q)).map Complex.ofReal *ᵥ ψ = ((p ^ 2 * mTau τ f : ℝ) : ℂ) • ψ ∧
      mTau τ f ∈ Set.Icc (0 : ℝ) 2 ∧ 1 - mTau τ f = τ * f / (1 - (1 - τ) * f) :=
  lemma_3_2_3_proof F₀ Q p τ f ψ hτ hf hQ hψ

/-- The integration by parts in Proposition 3.3: with `R(q) = (a(q) - w)⁻¹`, `Im w > 0` and
`I(k) = ∫ R(q) conj R(q - k) dq/(2π)ᵈ`, `-∂_a ∂_b I(0) = ∫ v_a v_b |R|⁴ dq/(2π)ᵈ`. -/
theorem prop_3_3_second_derivative (w : ℂ) (hw : 0 < w.im) (a b : Fin d) :
    deriv (fun s : ℝ => deriv (fun t : ℝ =>
        ∫ q, ((dispersion q : ℂ) - w)⁻¹ * (starRingEnd ℂ)
          (((dispersion (q - s • Pi.single a 1 - t • Pi.single b 1) : ℝ) : ℂ) - w)⁻¹
            ∂momentum d) 0) 0 =
      -∫ q, (((2 * Real.sin (q a)) * (2 * Real.sin (q b)) *
          ‖((dispersion q : ℂ) - w)⁻¹‖ ^ 4 : ℝ) : ℂ) ∂momentum d :=
  prop_3_3_second_derivative_proof w hw a b

/-- The two Lorentzian integrals in the proof of Proposition 3.3, for `γ > 0`. -/
theorem prop_3_3_lorentzian (γ : ℝ) (hγ : 0 < γ) :
    ∫ x : ℝ, ((x ^ 2 + γ ^ 2) ^ 2)⁻¹ = Real.pi / (2 * γ ^ 3) ∧
      ∫ x : ℝ, |x| * ((x ^ 2 + γ ^ 2) ^ 2)⁻¹ = (γ ^ 2)⁻¹ :=
  prop_3_3_lorentzian_proof γ hγ

/-- The step to (3.8): if `τ → 0⁺` and `(1 - F̂₀)/τ → D` with `D ≥ 0`, then `1 - m_τ → 1/(1 + D)`. -/
theorem eq_3_8_step {ι : Type*} {u : Filter ι} (τ f : ι → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hτpos : ∀ᶠ i in u, 0 < τ i) (hτ : Tendsto τ u (𝓝 0))
    (hf : Tendsto (fun i => (1 - f i) / τ i) u (𝓝 D)) :
    Tendsto (fun i => 1 - mTau (τ i) (f i)) u (𝓝 (1 / (1 + D))) :=
  eq_3_8_step_proof τ f D hD hτpos hτ hf

/-- The row identity (3.9): if `F p = q` for positive `p`, `q` and a matrix `F` with entries `≥ 0`, then each row
`Fᵢⱼ pⱼ/qᵢ` is a probability law, and for unimodular `χ` the Ward Laplacian satisfies `(D χ)ᵢ = pᵢ qᵢ χᵢ (1 - φᵢ)`,
`φᵢ = ∑ⱼ (Fᵢⱼ pⱼ/qᵢ) χⱼ/χᵢ`. -/
theorem eq_3_9 {n : Type*} [Fintype n] [DecidableEq n] (p q : n → ℝ) (F : Matrix n n ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hF : ∀ i j, 0 ≤ F i j) (hward : F *ᵥ p = q)
    (χ : n → ℂ) (hχ : ∀ i, ‖χ i‖ = 1) (i : n) :
    (∀ j, 0 ≤ F i j * p j / q i) ∧ ∑ j, F i j * p j / q i = 1 ∧
      ((wardForm p q F).map Complex.ofReal *ᵥ χ) i =
        (p i * q i : ℝ) * χ i * (1 - ∑ j, ((F i j * p j / q i : ℝ) : ℂ) * (χ j / χ i)) :=
  eq_3_9_proof p q F hp hq hF hward χ hχ i

/-- Proposition 3.4(1), the survivor plane-wave step, with explicit constants. On a finite set of sites let `Q` be
symmetric and doubly stochastic with only constant fixed vectors, `A` a nonempty set of active sites and `χ` a
unimodular eigenvector, `p²(1 - Q)χ = p² m χ`, `m ∈ [0,2]`. Suppose the form of the Ward Laplacian on `A`, for positive
`p`, `q = F p` and a symmetric `F` with entries `≥ 0`, lies between the multiples `(1+ε)⁻¹` and `(1-ε)⁻¹` of the form of
`p²(1 - Q)` at the harmonic extension across `Aᶜ` (its Schur complement), with `0 ≤ ε ≤ 1/2`, and `|pᵢqᵢ - p²| ≤ ρ p²`.
Then `N⁻¹ ∑_{i ∈ A} |φᵢ - (1 - m)|² ≤ 64 (ε² + |Aᶜ|/N) + 8 ρ²`. -/
theorem prop_3_4_1 {V : Type*} [Fintype V] [DecidableEq V] (Q : Matrix V V ℝ) (hsymm : Q.IsSymm)
    (hpos : ∀ x y, 0 ≤ Q x y) (hrow : ∀ x, ∑ y, Q x y = 1)
    (hker : ∀ f : V → ℝ, Q *ᵥ f = f → ∀ x y, f x = f y) (A : Finset V) (hA : A.Nonempty)
    (P m ε ρ : ℝ) (hP : 0 < P) (hm : m ∈ Set.Icc (0 : ℝ) 2) (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 2))
    (χ : V → ℂ) (hχ : ∀ x, ‖χ x‖ = 1)
    (hQχ : Q.map Complex.ofReal *ᵥ χ = ((1 - m : ℝ) : ℂ) • χ)
    (p q : A → ℝ) (F : Matrix A A ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hF : F.IsSymm) (hFpos : ∀ i j, 0 ≤ F i j) (hward : F *ᵥ p = q)
    (hpq : ∀ i, |p i * q i - P ^ 2| ≤ ρ * P ^ 2)
    (hlow : ∀ f : V → ℝ, (∀ x, x ∉ A → (Q *ᵥ f) x = f x) →
      (1 + ε)⁻¹ * (f ⬝ᵥ (P ^ 2 • (1 - Q)) *ᵥ f) ≤
        (fun i : A => f i) ⬝ᵥ wardForm p q F *ᵥ fun i : A => f i)
    (hupp : ∀ f : V → ℝ, (∀ x, x ∉ A → (Q *ᵥ f) x = f x) →
      (fun i : A => f i) ⬝ᵥ wardForm p q F *ᵥ (fun i : A => f i) ≤
        (1 - ε)⁻¹ * (f ⬝ᵥ (P ^ 2 • (1 - Q)) *ᵥ f)) :
    (Fintype.card V : ℝ)⁻¹ * ∑ i : A,
        ‖∑ j : A, ((F i j * p j / q i : ℝ) : ℂ) * (χ j / χ i) - ((1 - m : ℝ) : ℂ)‖ ^ 2 ≤
      64 * (ε ^ 2 + ((Aᶜ.card : ℝ) / Fintype.card V)) + 8 * ρ ^ 2 :=
  prop_3_4_1_proof Q hsymm hpos hrow hker A hA P m ε ρ hP hm hε χ hχ hQχ p q F hp hq hF hFpos hward hpq hlow hupp

/-- The deterministic off-diagonal decay in the proof of Proposition 3.4(2): for `Im z > 0` and
`κ₀ = min(1, Im z/(8d))`, `∑ₓ exp(2κ₀|x|₁) |G(z)_{x0}|² ≤ (2/Im z)²`, and the mass outside the
ball of radius `R` is at most `4 (Im z)⁻² exp(-2κ₀R)`. -/
theorem prop_3_4_2_decay (hd : 0 < d) (g : ℝ) (ω : Disorder d) (z : ℂ) (hz : 0 < z.im) (R : ℝ) :
    (Summable fun x : Site d => Real.exp (2 * min 1 (z.im / (8 * d)) * siteNormOne x) *
        ‖green (hamiltonian g ω) z x 0‖ ^ 2) ∧
      ∑' x : Site d, Real.exp (2 * min 1 (z.im / (8 * d)) * siteNormOne x) *
        ‖green (hamiltonian g ω) z x 0‖ ^ 2 ≤ (2 / z.im) ^ 2 ∧
      ∑' x : Site d, {x : Site d | R < siteNormOne x}.indicator
        (fun x => ‖green (hamiltonian g ω) z x 0‖ ^ 2) x ≤
          4 * (z.im ^ 2)⁻¹ * Real.exp (-(2 * min 1 (z.im / (8 * d)) * R)) :=
  prop_3_4_2_decay_proof hd g ω z hz R

/-! ## From time averages to a fixed time (Section 4) -/

/-- Lemma 4.1(1), the operator bound, for a test function `F` and `g > 0`: `‖F(H) - F(H₀)‖ ≤ C_F^{(1)} g`. -/
theorem lemma_4_1_1_operator (F : ℝ → ℂ) (hF : IsTestFunction F)
    (g : ℝ) (hg : 0 < g) (ω : Disorder d) :
    ‖filterOp F (hamiltonian g ω) - filterOp F (freeH d)‖ ≤ fourierWeight F * g :=
  lemma_4_1_1_operator_proof F hF g hg ω

/-- Lemma 4.1(1), the mass bound, for a test function `F` and `g > 0`. The free mass is written as the integral of
`|F(a(q))|²` over the momentum cell. -/
theorem lemma_4_1_1_mass (F : ℝ → ℂ) (hF : IsTestFunction F)
    (g : ℝ) (hg : 0 < g) (ω : Disorder d) :
    |‖filterOp F (hamiltonian g ω) (delta 0)‖ ^ 2 - ∫ q, ‖F (dispersion q)‖ ^ 2 ∂momentum d| ≤
      2 * supNorm F * fourierWeight F * g + fourierWeight F ^ 2 * g ^ 2 :=
  lemma_4_1_1_mass_proof F hF g hg ω

/-- Lemma 4.1(2), for a test function `F`: `‖[W_k, F(H)]‖ ≤ 2√d C_F^{(1)} |k|`. -/
theorem lemma_4_1_2 (F : ℝ → ℂ) (hF : IsTestFunction F)
    (g : ℝ) (ω : Disorder d) (k : Vec d) :
    ‖comm (phaseOp k) (filterOp F (hamiltonian g ω))‖ ≤ 2 * √d * fourierWeight F * ‖k‖ :=
  lemma_4_1_2_proof F hF g ω k

/-- The Plancherel identity (4.1) for `η > 0`, for every vector `φ` and every bounded operator `B`. -/
theorem eq_4_1_plancherel (g η : ℝ) (hη : 0 < η) (ω : Disorder d) (φ : State d) (B : Op d) :
    2 * (η : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(2 * η * t)) : ℂ) *
        ⟪evol (hamiltonian g ω) t φ, B (evol (hamiltonian g ω) t φ)⟫_ℂ =
      (η / Real.pi : ℂ) * ∫ E : ℝ,
        ⟪resolventOp (hamiltonian g ω) (E + η * Complex.I) φ,
          B (resolventOp (hamiltonian g ω) (E + η * Complex.I) φ)⟫_ℂ :=
  eq_4_1_plancherel_proof g η hη ω φ B

/-- The filter replacement (4.2) for `η > 0` and `0 < g ≤ 1`, for every multiplier `f` with `|f| ≤ 1`: the paper uses it
for the phases `exp(i k·x)` and for indicator functions. -/
theorem eq_4_2_filter_replacement (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (hd : 3 ≤ d)
    (F : ℝ → ℂ) (hF : IsFilter d e₂ F) (g η : ℝ) (hg : g ∈ Set.Ioc (0 : ℝ) 1) (hη : 0 < η)
    (ω : Disorder d) (f : Site d → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(2 * (η : ℂ) * ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(2 * η * t)) : ℂ) *
          ∑' x, f x * ((‖wave g F t ω x‖ ^ 2 : ℝ) : ℂ)) -
        ((η / Real.pi : ℂ) * ∫ E in band d e₂, ((‖F E‖ ^ 2 : ℝ) : ℂ) *
          ∑' x, f x * ((‖green (hamiltonian g ω) (E + η * Complex.I) 0 x‖ ^ 2 : ℝ) : ℂ))‖ ≤
      2 * supNorm F * √((2 * (2 * d + 2) * supNorm (deriv F) ^ 2 + 2 * supNorm F ^ 2) /
          Real.pi * η) +
        (2 * (2 * d + 2) * supNorm (deriv F) ^ 2 + 2 * supNorm F ^ 2) / Real.pi * η :=
  eq_4_2_filter_replacement_proof e₂ he₂ hd F hF g η hg hη ω f hf

/-- Lemma 4.3, the exact complex-energy alignment, for a boundary function `r` that is `C¹` with
positive imaginary part on a neighbourhood of the closure of `U`. -/
theorem lemma_4_3 (r : ℝ → ℂ) (K U O : Set ℝ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUc : IsCompact (closure U)) (hO : IsOpen O) (hUO : closure U ⊆ O)
    (hr : ContDiffOn ℝ 1 r O) (hpos : ∀ E ∈ O, 0 < (r E).im) :
    ∃ ηs > 0, ∃ C > 0, ∃ c > 0, ∀ η, 0 < η → η ≤ ηs → ∀ E' ∈ K,
      (∃! E, E ∈ U ∧ E + η * ((r E).re / (r E).im) = E') ∧
        ∀ E ∈ U, E + η * ((r E).re / (r E).im) = E' →
          (E : ℂ) + (η / (r E).im : ℝ) * r E = E' + η * Complex.I ∧ |E - E'| ≤ C * η ∧
            ∀ g : ℝ, η ≤ c * g ^ 2 → η / (r E).im ∈ Set.Ioc (0 : ℝ) (g ^ 2 / 9) :=
  lemma_4_3_proof r K U O hK hU hKU hUc hO hUO hr hpos

/-- Lemma 4.4(1), the shift invariance, for a test function `F`: `𝔼‖[W_k, U_s] U_t F(H) e₀‖² = ψ_k(s)²`. -/
theorem lemma_4_4_1 (F : ℝ → ℂ) (hF : IsTestFunction F) (g : ℝ)
    (k : Vec d) (s t : ℝ) :
    ∫ ω, ‖comm (phaseOp k) (evol (hamiltonian g ω) s) (wave g F t ω)‖ ^ 2 ∂disorder d =
      phaseSeminorm g F k s ^ 2 :=
  lemma_4_4_1_proof F hF g k s t

/-- Lemma 4.4(2), symmetry and subadditivity, for a test function `F`. -/
theorem lemma_4_4_2 (F : ℝ → ℂ) (hF : IsTestFunction F) (g : ℝ)
    (k : Vec d) (s u v : ℝ) :
    phaseSeminorm g F k (-s) = phaseSeminorm g F k s ∧
      phaseSeminorm g F k (u + v) ≤ phaseSeminorm g F k u + phaseSeminorm g F k v :=
  lemma_4_4_2_proof F hF g k s u v

/-- Lemma 4.4(3), for a test function `F`, the averaging bound `sup_{0≤s≤h} ψ_k(s) ≤ (2/h) ∫₀^{2h} ψ_k(u) du`. -/
theorem lemma_4_4_3 (F : ℝ → ℂ) (hF : IsTestFunction F) (g : ℝ)
    (k : Vec d) (h s : ℝ) (hh : 0 < h) (hs : s ∈ Set.Icc 0 h) :
    phaseSeminorm g F k s ≤ 2 / h * ∫ u in (0 : ℝ)..(2 * h), phaseSeminorm g F k u :=
  lemma_4_4_3_proof F hF g k h s hh hs

/-- Lemma 4.4(4), for a test function `F`: `𝔼|Z_{t+s,k} - Z_{t,k}| ≤ (𝔼‖F(H)e₀‖²)^{1/2} ψ_k(s)`. -/
theorem lemma_4_4_4 (F : ℝ → ℂ) (hF : IsTestFunction F) (g : ℝ)
    (k : Vec d) (s t : ℝ) :
    ∫ ω, ‖charZ g F (t + s) k ω - charZ g F t k ω‖ ∂disorder d ≤
      √(avgMass d g F) * phaseSeminorm g F k s :=
  lemma_4_4_4_proof F hF g k s t

/-- Lemma 4.4(5), the Laplace bound (4.3), for a test function `F`. -/
theorem lemma_4_4_5 (F : ℝ → ℂ) (hF : IsTestFunction F) (g : ℝ)
    (k : Vec d) (h s : ℝ) (hh : 0 < h) (hs : s ∈ Set.Icc 0 h) :
    phaseSeminorm g F k s ≤
      4 * Real.exp 1 * √(2 * (1 / (2 * h)) * ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-(2 * (1 / (2 * h)) * u)) *
            ∫ ω, ((charZ g F u 0 ω).re - (charZ g F u k ω).re) ∂disorder d) +
        4 * (2 * √d * fourierWeight F) * ‖k‖ :=
  lemma_4_4_5_proof F hF g k h s hh hs

/-- The density statement of Step 3 in the proof of Theorem 1.1: the span of the exponentials
`exp(-ατ)`, `α > 0`, is dense in `L¹([0,∞))`. -/
theorem exponentials_dense (φ : ℝ → ℝ) (hφ : IntegrableOn φ (Set.Ioi 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset ℝ) (c : ℝ → ℝ), (∀ α ∈ s, 0 < α) ∧
      ∫ t in Set.Ioi (0 : ℝ), |φ t - ∑ α ∈ s, c α * Real.exp (-(α * t))| ≤ ε :=
  exponentials_dense_proof φ hφ ε hε

/-- The truncation bound (4.5), for every probability measure on `ℝᵈ`. -/
theorem eq_4_5_truncation (μ : Measure (Vec d)) [IsProbabilityMeasure μ] (R : ℝ) (hR : 0 < R) :
    μ.real {x | R < ‖x.ofLp‖} ≤ 2 * ∑ j : Fin d, R / 4 * ∫ θ in (-(2 / R))..(2 / R),
      (1 - (∫ x, Complex.exp (Complex.I * (θ * x j : ℝ)) ∂μ).re) :=
  eq_4_5_truncation_proof μ R hR

/-- The Laplace limit (4.4) in the proof of Theorem 1.1, with the regularity of the energy shells
and the limit (3.11) as hypotheses: for every `α > 0`,
`∫₀^∞ exp(-ατ) (Z_{τT, gξ/√T} - Y_∞(τ)) dτ` tends to zero in `L¹(ℙ)`, where
`Y_∞(τ) = ∫ |F|² ρ₀ exp(-D₀|ξ|²τ) dE`. -/
theorem eq_4_4_laplace (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hshell : ShellRegularity d e₂) (hrow : PhysicalRowLimit d e₂) (F : ℝ → ℂ)
    (hF : IsFilter d e₂ F) (g T : ℕ → ℝ) (hgpos : ∀ n, 0 < g n) (hg : Tendsto g atTop (𝓝 0))
    (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop) (ξ : Vec d) (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n => ∫ ω, ‖∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-(α * τ)) : ℂ) *
        (charZ (g n) F (τ * T n) ((g n / √(T n)) • ξ) ω -
          ((∫ E in band d e₂, ‖F E‖ ^ 2 * rho0 d E * Real.exp (-(drude d E * ‖ξ‖ ^ 2 * τ)) : ℝ) :
            ℂ))‖ ∂disorder d) atTop (𝓝 0) :=
  eq_4_4_laplace_proof hd e₂ he₂ hshell hrow F hF g T hgpos hg hT ξ α hα

/-- **Theorem 1.1** (quenched quantum diffusion with no upper limit on the time), with the
regularity of the energy shells and the limit (3.11) as hypotheses. For every sequence `g n → 0`,
`g n > 0`, with `T n * g n ^ 2 → ∞` the quenched position laws converge to the Gaussian mixture: the
expectation (1.6) tends to zero for every bounded continuous `f`, and the convergence holds in
probability. `theorem_1_1` in `Paper.Main` has neither of the two hypotheses. -/
theorem thm_1_1 (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hshell : ShellRegularity d e₂) (hrow : PhysicalRowLimit d e₂) (F : ℝ → ℂ)
    (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) (g T : ℕ → ℝ) (hgpos : ∀ n, 0 < g n)
    (hg : Tendsto g atTop (𝓝 0)) (hT : Tendsto (fun n => T n * g n ^ 2) atTop atTop) :
    IsProbabilityMeasure (limitLaw d e₂ F) ∧
      (∀ᶠ n in atTop, ∀ ω : Disorder d, IsProbabilityMeasure (quenchedLaw (g n) F (T n) ω)) ∧
      ∀ f : Vec d → ℝ, Continuous f → (∃ C, ∀ y, |f y| ≤ C) →
        Tendsto (fun n => ∫ ω, |∫ y, f y ∂quenchedLaw (g n) F (T n) ω -
            ∫ y, f y ∂limitLaw d e₂ F| ∂disorder d) atTop (𝓝 0) ∧
          TendstoInMeasure (disorder d) (fun n ω => ∫ y, f y ∂quenchedLaw (g n) F (T n) ω) atTop
            fun _ => ∫ y, f y ∂limitLaw d e₂ F :=
  thm_1_1_proof hd e₂ he₂ hshell hrow F hF hF0 g T hgpos hg hT

/-! ## Fixed disorder: both spatial tails (Section 5) -/

/-- The exact identity in the proof of Lemma 5.2: if `(H-E)B = B(H-E) = η` and
`Π = L P + J (H-E)` with `Π` and `H - E` Hermitian, then
`Π B Π - L P B P* L* = η J Π + η L P J*`. -/
theorem lemma_5_2_identity {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
    (K B Pr J : Matrix n n ℂ) (P : Matrix a n ℂ) (L : Matrix n a ℂ) (η : ℝ)
    (hK : K.IsHermitian) (hPr : Pr.IsHermitian) (hKB : K * B = (η : ℂ) • 1)
    (hBK : B * K = (η : ℂ) • 1) (hrec : Pr = L * P + J * K) :
    Pr * B * Pr - L * P * B * Pᴴ * Lᴴ = (η : ℂ) • (J * Pr) + (η : ℂ) • (L * P * Jᴴ) :=
  lemma_5_2_identity_proof K B Pr J P L η hK hPr hKB hBK hrec

/-- The change of damping in Proposition 5.4, for a Hermitian matrix `B_A`: with `Y = L B_A L*`, `U = L* L` and
`C = B_A (1 - i U B_A)⁻¹`, `f_i(Y) = L C L*` and `Im C = C* U C`. -/
theorem prop_5_4_damping {n a : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a]
    (BA : Matrix a a ℂ) (L : Matrix n a ℂ) (hB : BA.IsHermitian) :
    cayley Complex.I (L * BA * Lᴴ) =
        L * (BA * (1 - Complex.I • (Lᴴ * L * BA))⁻¹) * Lᴴ ∧
      (2 * Complex.I)⁻¹ • (BA * (1 - Complex.I • (Lᴴ * L * BA))⁻¹ -
          (BA * (1 - Complex.I • (Lᴴ * L * BA))⁻¹)ᴴ) =
        (BA * (1 - Complex.I • (Lᴴ * L * BA))⁻¹)ᴴ * (Lᴴ * L) *
          (BA * (1 - Complex.I • (Lᴴ * L * BA))⁻¹) :=
  prop_5_4_damping_proof BA L hB

/-- The order comparison in Proposition 5.4: if `-D ≤ B ≤ D`, then `‖B‖_HS ≤ ‖D‖_HS`. -/
theorem prop_5_4_hs_comparison {n : Type*} [Fintype n] [DecidableEq n] (B D : Matrix n n ℂ)
    (h₁ : (D - B).PosSemidef) (h₂ : (D + B).PosSemidef) : hsSq B ≤ hsSq D :=
  prop_5_4_hs_comparison_proof B D h₁ h₂

/-- **Theorem 1.2(1)**, the step from (1.8) to (1.9), for a test function `F`: if the Abel averages have
diffusive quantiles, so have the Cesàro averages. -/
theorem thm_1_2_1_cesaro (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (habel : AbelQuantiles d g F) : CesaroQuantiles d g F :=
  thm_1_2_1_cesaro_proof g F hF habel

/-! ## Fixed disorder at a fixed time (Section 6) -/

/-- The bound (6.1), for a test function `F` with positive averaged mass and `T > 0`: the characteristic function of the
position law at the deterministic time `T` is controlled by the Abel average at the rate `1/T`, up to a multiple of
`|k|²`. -/
theorem eq_6_1 (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (hmass : 0 < avgMass d g F) (T : ℝ) (hT : 0 < T) (k : Vec d) :
    1 - ∑' x : Site d, Real.cos (dotSite k x) * avgLaw g F T x ≤
      32 * Real.exp 1 ^ 2 *
          (1 - ∑' x : Site d, Real.cos (dotSite k x) * abelLaw g F (1 / (2 * T)) x) +
        (32 * (2 * √d * fourierWeight F) ^ 2 + (2 * √d * fourierWeight F) ^ 2) /
          avgMass d g F * ‖k‖ ^ 2 :=
  eq_6_1_proof g F hF hmass T hT k

/-- The averaged mass `m = 𝔼‖F(H) e₀‖²` of a nonzero band filter is positive, at every disorder
strength (the last step of the proof of Proposition 5.4). -/
theorem mass_positive (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (g : ℝ)
    (F : ℝ → ℂ) (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) : 0 < avgMass d g F :=
  mass_positive_proof hd e₂ he₂ g F hF hF0

/-- **Theorem 1.2(2)** (tightness at deterministic times and a positive diffusive fraction), with
the limit (1.8) of Theorem 1.2(1) as a hypothesis. -/
theorem thm_1_2_2 (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100)) (g : ℝ)
    (F : ℝ → ℂ) (hF : IsFilter d e₂ F) (hF0 : F ≠ 0) (habel : AbelQuantiles d g F) :
    (∀ ε > 0, ∃ R₀ > 0, ∀ R ≥ R₀, ∀ᶠ T in atTop,
        siteMass (avgLaw (d := d) g F T) {x | R * √T < ‖x‖} ≤ ε) ∧
      ∃ c₁ C₁ c₀ : ℝ, 0 < c₁ ∧ c₁ < C₁ ∧ 0 < c₀ ∧ ∀ᶠ T in atTop,
        c₀ ≤ siteMass (avgLaw (d := d) g F T) {x | c₁ * √T ≤ ‖x‖ ∧ ‖x‖ ≤ C₁ * √T} ∧
          ENNReal.ofReal (c₀ * c₁ ^ 2 * T) ≤
            ∑' x : Site d, ENNReal.ofReal (‖sitePoint x‖ ^ 2 * avgLaw g F T x) :=
  thm_1_2_2_proof hd e₂ he₂ g F hF hF0 habel

/-! ## Conductivity and zero Drude weight (Section 7) -/

/-- The cyclicity of the trace per unit volume for bounded covariant random operators. -/
theorem trace_cyclic (A B : Disorder d → Op d) (hA : IsBoundedRandom A) (hB : IsBoundedRandom B)
    (hAc : IsCovariant A) (hBc : IsCovariant B) :
    traceVol (fun ω => A ω * B ω) = traceVol fun ω => B ω * A ω :=
  trace_cyclic_proof A B hA hB hAc hBc

/-- The resolvent shift in Section 7: `[W, G(z₀)] = B_z [W, G(z)] B_z`, `B_z = 1 + (z₀ - z)G(z₀)`,
for `Im z > 0`, `Im z₀ > 0` and every bounded operator `W`. -/
theorem resolvent_shift (g : ℝ) (ω : Disorder d) (W : Op d) (z₀ z : ℂ) (hz₀ : 0 < z₀.im)
    (hz : 0 < z.im) :
    comm W (resolventOp (hamiltonian g ω) z₀) =
      (1 + (z₀ - z) • resolventOp (hamiltonian g ω) z₀) *
        comm W (resolventOp (hamiltonian g ω) z) *
          (1 + (z₀ - z) • resolventOp (hamiltonian g ω) z₀) :=
  resolvent_shift_proof g ω W z₀ z hz₀ hz

/-- The comparison of the two commutators, for `Im z > 0` and `Im z₀ > 0`:
`𝔼‖[W_k, G(z₀)]e₀‖² ≤ (1 + |z₀ - z|/Im z₀)⁴ 𝔼‖[W_k, G(z)]e₀‖²`. -/
theorem commutator_comparison (g : ℝ) (k : Vec d) (z₀ z : ℂ) (hz₀ : 0 < z₀.im) (hz : 0 < z.im) :
    ∫ ω, ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z₀) (delta 0)‖ ^ 2 ∂disorder d ≤
      (1 + ‖z₀ - z‖ / z₀.im) ^ 4 *
        ∫ ω, ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z) (delta 0)‖ ^ 2 ∂disorder d :=
  commutator_comparison_proof g k z₀ z hz₀ hz

/-- The Kubo identity in Section 7, for `η > 0`:
`η² 𝔼 ∑ₓ |x_l|² |G(E+iη)_{x0}|² = π σ_{η,l}(E)`. -/
theorem kubo_identity (g η E : ℝ) (hη : 0 < η) (l : Fin d) :
    (∀ ω : Disorder d, Summable fun x : Site d =>
        (x l : ℝ) ^ 2 * ‖green (hamiltonian g ω) (E + η * Complex.I) x 0‖ ^ 2) ∧
      η ^ 2 * ∫ ω, ∑' x : Site d,
          (x l : ℝ) ^ 2 * ‖green (hamiltonian g ω) (E + η * Complex.I) x 0‖ ^ 2 ∂disorder d =
        Real.pi * conductivity g η l E :=
  kubo_identity_proof g η E hη l

/-- The current--current spectral measure of Section 1.1 exists, and the identities of
`IsCurrentMeasure` determine it. -/
theorem current_measure_existsUnique (g : ℝ) (l : Fin d) :
    ∃! m : Measure (ℝ × ℝ), IsCurrentMeasure (d := d) g l m :=
  current_measure_existsUnique_proof g l

/-- The conductivity as a double Lorentzian average of the current--current spectral measure `m`
(Section 1.1), for `η > 0`: `σ_{η,l}(E) = π⁻¹ ∫ η/((a-E)²+η²) · η/((b-E)²+η²) dm(a,b)`. -/
theorem conductivity_lorentzian (g η : ℝ) (hη : 0 < η) (l : Fin d) (E : ℝ) (m : Measure (ℝ × ℝ))
    (hm : IsCurrentMeasure (d := d) g l m) :
    conductivity g η l E = Real.pi⁻¹ *
      ∫ p, η / ((p.1 - E) ^ 2 + η ^ 2) * (η / ((p.2 - E) ^ 2 + η ^ 2)) ∂m :=
  conductivity_lorentzian_proof g η hη l E m hm

/-- **Theorem 1.2(3)**, the bound (1.10) for the conductivity, with the regularity of the energy
shells and the limit (3.11) as hypotheses: for a constant `c > 0` and every small `g`,
`σ_{η,l}(E) ≥ c g⁻²` for all `E ∈ I_d` and all small `η`. -/
theorem thm_1_2_3_conductivity (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hshell : ShellRegularity d e₂) (hrow : PhysicalRowLimit d e₂) :
    ∃ c > 0, ∃ gd > 0, ∀ g, 0 < g → g < gd → ∀ l : Fin d, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ E ∈ band d e₂, c * (g ^ 2)⁻¹ ≤ conductivity g η l E :=
  thm_1_2_3_conductivity_proof hd e₂ he₂ hshell hrow

/-- The fourth-moment bound in Section 7, for a test function `F`: `‖X_l² U_t F(H) e₀‖² ≤ C (1 + |t|)⁴` for every disorder. -/
theorem fourth_moment (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (l : Fin d) :
    ∃ C : ℝ, ∀ (ω : Disorder d) (t : ℝ),
      (Summable fun x : Site d => (x l : ℝ) ^ 4 * ‖wave g F t ω x‖ ^ 2) ∧
        ∑' x : Site d, (x l : ℝ) ^ 4 * ‖wave g F t ω x‖ ^ 2 ≤ C * (1 + |t|) ^ 4 :=
  fourth_moment_proof g F hF l

/-- The displacement limit that Section 7 obtains from (7.2): for a test function `F` and the current--current spectral
measure `m`, `t⁻² 𝔼 ∑ₓ |x_l|² |(U_t F(H) e₀)(x)|² → ∫_{a=b} |F(b)|² dm(a,b)`. -/
theorem eq_7_2_ballistic (g : ℝ) (F : ℝ → ℂ) (hF : IsTestFunction F)
    (l : Fin d) (m : Measure (ℝ × ℝ)) (hm : IsCurrentMeasure (d := d) g l m) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ * ∫ ω, ∑' x : Site d, (x l : ℝ) ^ 2 * ‖wave g F t ω x‖ ^ 2
        ∂disorder d) atTop (𝓝 (∫ p in {p : ℝ × ℝ | p.1 = p.2}, ‖F p.2‖ ^ 2 ∂m)) :=
  eq_7_2_ballistic_proof g F hF l m hm

/-- **Theorem 1.2(3)**, the zero Drude weight (1.11), with the limit (1.8) of Theorem 1.2(1) as a
hypothesis: the current--current spectral measure gives no mass to the diagonal over `I_d`. -/
theorem thm_1_2_3_drude (e₂ g : ℝ) (l : Fin d) (m : Measure (ℝ × ℝ))
    (hm : IsCurrentMeasure (d := d) g l m)
    (habel : ∀ F : ℝ → ℂ, IsFilter d e₂ F → F ≠ 0 → AbelQuantiles d g F) :
    m {p | p.1 = p.2 ∧ p.2 ∈ band d e₂} = 0 :=
  thm_1_2_3_drude_proof e₂ g l m hm habel

end AndersonDiffusion
