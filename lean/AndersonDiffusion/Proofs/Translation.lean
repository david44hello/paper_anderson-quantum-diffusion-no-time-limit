-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Stationary
public import AndersonDiffusion.Defs.Model
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# The operators of the model are covariant

The Hamiltonian and its evolution are covariant under translations of the disorder, and the
commutator of the evolution with the phase `W_k` is covariant up to the factor `exp(i k·a)`. The
proof of Lemma 4.4(1) uses this.
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace Fields
open AndersonDiffusion.Fields.Covariant

abbrev transport (a : Site d) := shiftDisorder (-a)
abbrev character (k : Vec d) (a : Site d) := Complex.exp (Complex.I * (dotSite k a : ℂ))

theorem transport_measure (a : Site d) :
    MeasurePreserving (transport a) (disorder d) (disorder d) := by
  have he : transport a = (fun (ω : Disorder d) y => ω (a + y)) := by
    funext ω y
    simp [transport, shiftDisorder, add_comm]
  rw [he]
  exact shift_invariant uniformSite a

theorem character_norm (k : Vec d) (a : Site d) : ‖character k a‖ = 1 := by
  unfold character
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem translation (x : Site d) :
    Covariant transport 1 (fun _ => shiftOp x) where
  act u hu i := hu (i - x)
  shift a ω v w h y := by
    change v (a + y - x) = 1 * w (y - x)
    rw [add_sub_assoc, h, one_mul]

theorem free (d : ℕ) : Covariant transport 1 (fun _ => freeH d) :=
  (Covariant.sum Finset.univ (fun j _ => shiftOp (-unitSite j) + shiftOp (unitSite j))
    (fun j => (translation (-unitSite j)).add (translation (unitSite j)))).neg

theorem potential (d : ℕ) : Covariant transport 1 (@potentialOp d) where
  act u hu i := by
    change Measurable fun ω : Disorder d => ((ω i : ℝ) : ℂ) * u ω i
    exact (Complex.continuous_ofReal.measurable.comp
      (measurable_subtype_coe.comp (measurable_pi_apply i))).mul (hu i)
  shift a ω v w h y := by
    change ((ω (a + y) : ℝ) : ℂ) * v (a + y) = 1 * (((ω (y - -a) : ℝ) : ℂ) * w y)
    rw [h, sub_neg_eq_add, add_comm y a, one_mul]

theorem hamiltonian_field (d : ℕ) (g : ℝ) :
    Covariant transport 1 (hamiltonian (d := d) g) :=
  (free d).add ((potential d).smul g)

theorem evolution (d : ℕ) (g t : ℝ) :
    Covariant transport 1 (fun ω : Disorder d => evol (hamiltonian g ω) t) :=
  ((hamiltonian_field d g).smul (-((t : ℂ) * Complex.I))).exp

theorem phase (k : Vec d) : Covariant transport (character k) (fun _ => phaseOp k) where
  act u hu i := measurable_const.mul (hu i)
  shift a ω v w h y := by
    change character k (a + y) * v (a + y) = character k a * (character k y * w y)
    have hdot : dotSite k (a + y) = dotSite k a + dotSite k y := by
      simp only [dotSite, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
    rw [h]
    simp only [character, hdot, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]

theorem phase_comm (g s : ℝ) (k : Vec d) :
    Covariant transport (character k)
      (fun ω => comm (phaseOp k) (evol (hamiltonian g ω) s)) := by
  have h₁ := (phase k).mul (evolution d g s)
  have h₂ := (evolution d g s).mul (phase k)
  rw [mul_one] at h₁
  rw [one_mul] at h₂
  exact h₁.sub h₂

theorem as_covariant {A : Disorder d → Op d} (h : Covariant transport 1 A) :
    IsCovariant A := by
  intro a ω
  ext v y
  change (A ω (shiftOp a v)) (y - -a) = (A (transport a ω) v) y
  rw [sub_neg_eq_add, add_comm y a, h.shift a ω _ v, Pi.one_apply, one_mul]
  intro x
  change v (a + x - a) = v x
  rw [add_sub_cancel_left]

theorem of_entries {A : Disorder d → Op d}
    (hm : ∀ i j, Measurable fun ω => (A ω (delta j)) i)
    (hc : IsCovariant A) : Covariant transport 1 A where
  act u hu i := by
    have hex (ω : Disorder d) : (A ω (u ω)) i =
        ∑' j, u ω j * (A ω (delta j)) i := by
      have h := ContinuousLinearMap.adjoint_inner_left (A ω) (u ω) (delta i)
      rw [lp.inner_eq_tsum] at h
      simp only [delta, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one] at h
      rw [← h]
      refine tsum_congr fun j => ?_
      rw [adjoint_entry, starRingEnd_self_apply]
      rfl
    simp_rw [hex]
    exact Measurable.tsum fun j => (hu j).mul (hm i j)
  shift a ω v w h y := by
    have hv : v = shiftOp a w := by
      ext x
      change v x = w (x - a)
      rw [← h, add_sub_cancel]
    rw [hv, Pi.one_apply, one_mul]
    change (A ω (shiftOp a w)) (a + y) = (A (shiftDisorder (-a) ω) w) y
    rw [← hc a ω]
    change (A ω (shiftOp a w)) (a + y) = (A ω (shiftOp a w)) (y - -a)
    rw [sub_neg_eq_add, add_comm y a]

theorem trace_norm {A : Disorder d → Op d}
    (hm : IsBoundedRandom A) (hc : IsCovariant A) :
    (∫ ω, ‖A ω (delta 0)‖ ^ 2 ∂disorder d) =
    ∫ ω, ‖star (A ω) (delta 0)‖ ^ 2 ∂disorder d :=
  (of_entries hm.1 hc).trace_swap (disorder d) transport_measure (by simp)

theorem trace_star_mul (A : Disorder d → Op d) :
    traceVol (fun ω => star (A ω) * A ω) =
    ((∫ ω, ‖A ω (delta 0)‖ ^ 2 ∂disorder d : ℝ) : ℂ) := by
  unfold traceVol
  rw [← integral_complex_ofReal]
  congr 1
  funext ω
  change ⟪delta 0, (ContinuousLinearMap.adjoint (A ω)) (A ω (delta 0))⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

theorem trace_cyclic {A : Disorder d → Op d}
    (hm : IsBoundedRandom A) (hc : IsCovariant A) :
    traceVol (fun ω => star (A ω) * A ω) = traceVol (fun ω => A ω * star (A ω)) := by
  rw [trace_star_mul, trace_norm hm hc, ← trace_star_mul (fun ω => star (A ω))]
  simp

end Fields
end AndersonDiffusion
