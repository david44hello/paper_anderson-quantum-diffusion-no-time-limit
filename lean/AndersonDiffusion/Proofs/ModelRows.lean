-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Steps
public import AndersonDiffusion.Defs.Model
public import AndersonDiffusion.Proofs.Basic

/-!
# The Hamiltonian, its evolution and its resolvent

The facts of Section 1.1: the formula (1.1) and the self-adjointness of the Hamiltonian, the unitary
group which it generates, its resolvent, and the velocity operator as a commutator with the position
operator. The last theorem is the change of the spectral parameter in a commutator with the
resolvent, which Section 7 uses.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology Matrix
open scoped ENNReal InnerProductSpace ComplexOrder

variable {d : ℕ}

/-- The Hamiltonian (1.1): `(Hψ)(x) = -∑ⱼ (ψ(x+eⱼ) + ψ(x-eⱼ)) + g V_x ψ(x)`. -/
theorem eq_1_1_hamiltonian_proof (g : ℝ) (ω : Disorder d) (ψ : State d) (x : Site d) :
    (hamiltonian g ω ψ) x =
      -∑ j, (ψ (x + unitSite j) + ψ (x - unitSite j)) + (g : ℂ) * (ω x : ℝ) * ψ x :=
  hamiltonian_apply g ω ψ x

/-- The Hamiltonian is self-adjoint, with norm at most `2d + |g|`. -/
theorem hamiltonian_selfAdjoint_proof (g : ℝ) (ω : Disorder d) :
    IsSelfAdjoint (hamiltonian g ω) ∧ ‖hamiltonian g ω‖ ≤ 2 * d + |g| :=
  ⟨hamiltonian_isSelfAdjoint g ω, norm_hamiltonian_le g ω⟩

/-- The evolution `U_t = exp(-itH)` is a unitary group which solves the Schrödinger equation. -/
theorem evolution_group_proof (g : ℝ) (ω : Disorder d) :
    (∀ t, evol (hamiltonian g ω) t ∈ unitary (Op d)) ∧
      (∀ s t, evol (hamiltonian g ω) (s + t) =
        evol (hamiltonian g ω) s * evol (hamiltonian g ω) t) ∧
      ∀ t, HasDerivAt (evol (hamiltonian g ω))
        (-(Complex.I • (hamiltonian g ω * evol (hamiltonian g ω) t))) t :=
  ⟨evol_mem_unitary (hamiltonian_isSelfAdjoint g ω), evol_add, hasDerivAt_evol⟩

/-- For `Im z > 0` the resolvent `G(z)` is the inverse of `H - z`, with norm at most `1/Im z`. -/
theorem resolvent_inverse_proof (g : ℝ) (ω : Disorder d) (z : ℂ) (hz : 0 < z.im) :
    resolventOp (hamiltonian g ω) z * (hamiltonian g ω - z • 1) = 1 ∧
      (hamiltonian g ω - z • 1) * resolventOp (hamiltonian g ω) z = 1 ∧
      ‖resolventOp (hamiltonian g ω) z‖ ≤ z.im⁻¹ := by
  have hH := hamiltonian_isSelfAdjoint g ω
  refine ⟨resolventOp_mul_cancel hH hz.ne', mul_resolventOp_cancel hH hz.ne', ?_⟩
  simpa only [abs_of_pos hz] using norm_resolventOp_le hH hz.ne'

theorem modelrows_velocityOp_apply (l : Fin d) (ψ : State d) (x : Site d) :
    (velocityOp l ψ) x = -Complex.I * (ψ (x + unitSite l) - ψ (x - unitSite l)) := by
  change -Complex.I * (ψ (x - -unitSite l) - ψ (x - unitSite l)) = _
  rw [sub_neg_eq_add]

/-- The bounded operator `v_l` is the commutator `i[H, X_l]` on the domain of `X_l`. -/
theorem velocity_commutator_proof (g : ℝ) (ω : Disorder d) (l : Fin d) (ψ χ : State d)
    (hχ : ∀ x, χ x = (x l : ℂ) * ψ x) (x : Site d) :
    (velocityOp l ψ) x =
      Complex.I * ((hamiltonian g ω χ) x - (x l : ℂ) * (hamiltonian g ω ψ) x) := by
  have hterm : ∀ j : Fin d, χ (x + unitSite j) + χ (x - unitSite j) =
      (x l : ℂ) * (ψ (x + unitSite j) + ψ (x - unitSite j)) +
        if l = j then ψ (x + unitSite j) - ψ (x - unitSite j) else 0 := by
    intro j
    rw [hχ, hχ, Pi.add_apply, Pi.sub_apply, unitSite, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  rw [modelrows_velocityOp_apply, hamiltonian_apply, hamiltonian_apply, hχ,
    Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ l)]
  ring

/-- The resolvent shift, for `z₀` and `z` in the upper half-plane: `[W, G(z₀)] = B_z [W, G(z)] B_z`, `B_z = 1
+ (z₀ - z) G(z₀)`, for every bounded operator `W`. -/
theorem resolvent_shift_proof (g : ℝ) (ω : Disorder d) (W : Op d) (z₀ z : ℂ) (hz₀ : 0 < z₀.im)
    (hz : 0 < z.im) :
    comm W (resolventOp (hamiltonian g ω) z₀) =
      (1 + (z₀ - z) • resolventOp (hamiltonian g ω) z₀) *
        comm W (resolventOp (hamiltonian g ω) z) *
          (1 + (z₀ - z) • resolventOp (hamiltonian g ω) z₀) := by
  have hH := hamiltonian_isSelfAdjoint g ω
  have h1 := resolventOp_sub hH hz₀.ne' hz.ne'
  have h2 := resolventOp_sub hH hz.ne' hz₀.ne'
  set G₀ := resolventOp (hamiltonian g ω) z₀
  set G := resolventOp (hamiltonian g ω) z
  set M : Op d := 1 + (z₀ - z) • G₀ with hM
  have hl : M * G = G₀ := by
    rw [hM, add_mul, one_mul, smul_mul_assoc, ← h1, add_sub_cancel]
  have hr : G * M = G₀ := by
    rw [hM, mul_add, mul_one, mul_smul_comm, ← neg_sub z z₀, neg_smul (z - z₀) (G * G₀), ← h2,
      neg_sub, add_sub_cancel]
  have hassoc : ∀ P X Y Q : Op d, P * X * (Y * Q) - P * Y * X * Q = P * (X * Y - Y * X) * Q :=
    fun P X Y Q => by simp only [mul_sub, sub_mul, mul_assoc]
  calc comm W G₀ = M * W * G₀ - G₀ * W * M := by
        rw [comm, hM, add_mul, one_mul, add_mul, mul_add, mul_one, smul_mul_assoc, smul_mul_assoc,
          mul_smul_comm]
        abel
    _ = M * W * (G * M) - M * G * W * M := by rw [hl, hr]
    _ = M * comm W G * M := hassoc M W G M

end AndersonDiffusion
