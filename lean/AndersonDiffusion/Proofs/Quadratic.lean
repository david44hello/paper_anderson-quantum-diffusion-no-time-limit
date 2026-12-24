-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Proofs.Evolution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Positivity

/-!
# Lemma 4.4(2): symmetry and subadditivity of `ψ_k`

`ψ_k(-s) = ψ_k(s)` and `ψ_k(u + v) ≤ ψ_k(u) + ψ_k(v)`. This follows from
`[W_k, U_{u+v}] = [W_k, U_u] U_v + U_u [W_k, U_v]`, the triangle inequality in `L²` and the shift
invariance of Lemma 4.4(1).
-/

@[expose] public section

noncomputable section
namespace AndersonDiffusion

open MeasureTheory Filter
open scoped ComplexConjugate Topology ENNReal InnerProductSpace
variable {d : ℕ}

namespace Fields
section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

theorem cauchy (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x) :
    (∫ x, f x * g x ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h : Real.HolderConjugate 2 2 := by
    apply Real.holderConjugate_iff.mpr
    norm_num
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := f) (g := g) h
    (.of_forall hfn) (.of_forall hgn) (by simpa using hf) (by simpa using hg)
  simpa only [Real.sqrt_eq_rpow, Real.rpow_two] using h2

theorem l2_triangle {r : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hr : ∀ x, 0 ≤ r x) (hle : ∀ x, r x ≤ f x + g x) :
    √(∫ x, r x ^ 2 ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ) := by
  have hprod : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hcs := cauchy hf hg hfn hgn
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ ∫ x, (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
        ((hf.integrable_sq.add (hprod.const_mul 2)).add hg.integrable_sq) (.of_forall fun x => ?_)
      convert pow_le_pow_left₀ (hr x) (hle x) 2 using 1
      ring
    _ ≤ _ := by
      have hi : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) μ :=
        hf.integrable_sq.add (hprod.const_mul 2)
      rw [integral_add hi hg.integrable_sq,
        integral_add hf.integrable_sq (hprod.const_mul 2), integral_const_mul,
        add_sq, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      linarith

end

variable {F : ℝ → ℂ} {g : ℝ} {k : Vec d}

abbrev jump (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (s t : ℝ) (ω : Disorder d) :=
  comm (phaseOp k) (evol (hamiltonian g ω) s) (wave g F t ω)

theorem wave_meas (g t : ℝ) (hF : IsTestFunction F) (i : Site d) :
    Measurable fun ω => wave g F t ω i :=
  (evolution d g t).act _ ((filtered d g hF.smooth.continuous).act
    (fun _ => delta 0) (fun _ => measurable_const)) i

theorem wave_norm_eq (g t : ℝ) (F : ℝ → ℂ) (ω : Disorder d) :
    ‖wave g F t ω‖ = ‖filterOp F (hamiltonian g ω) (delta 0)‖ :=
  norm_evol_apply (hamiltonian_isSelfAdjoint g ω) _ _

theorem wave_bounded (d : ℕ) (g : ℝ) (hF : IsTestFunction F) :
    ∃ C, ∀ (t : ℝ) (ω : Disorder d), ‖wave g F t ω‖ ≤ C := by
  obtain ⟨C,hC⟩ := (random_filterOp d g hF.smooth.continuous).1.2
  refine ⟨C, fun t ω => ?_⟩
  rw [wave_norm_eq]
  exact ((filterOp _ _).le_opNorm _).trans (by rw [norm_delta, mul_one]; exact hC ω)

theorem meas_norm {v : Disorder d → State d} (hv : ∀ i, Measurable fun ω => v ω i) :
    Measurable (fun ω => ‖v ω‖) := by
  have h : Measurable (fun ω => ‖v ω‖ ^ 2) := by
    simp_rw [norm_sq_eq_tsum]
    exact Measurable.tsum fun i => (hv i).norm.pow_const 2
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h.sqrt

theorem jump_norm_le (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (s t : ℝ) (ω : Disorder d) :
    ‖jump g F k s t ω‖ ≤ 2 * ‖wave g F t ω‖ := by
  unfold jump comm
  change ‖phaseOp k (evol (hamiltonian g ω) s (wave g F t ω)) -
    evol (hamiltonian g ω) s (phaseOp k (wave g F t ω))‖ ≤ _
  apply (norm_sub_le _ _).trans
  rw [norm_phaseOp_apply, norm_evol_apply (hamiltonian_isSelfAdjoint g ω),
    norm_evol_apply (hamiltonian_isSelfAdjoint g ω), norm_phaseOp_apply, two_mul]

theorem jump_meas (g : ℝ) (hF : IsTestFunction F) (k : Vec d) (s t : ℝ) :
    Measurable (fun ω => ‖jump g F k s t ω‖) :=
  meas_norm ((phase_comm g s k).act _ (wave_meas g t hF))

theorem jump_mem (g : ℝ) (hF : IsTestFunction F) (k : Vec d) (s t : ℝ) :
    MemLp (fun ω => ‖jump g F k s t ω‖) 2 (disorder d) := by
  obtain ⟨C,hC⟩ := wave_bounded d g hF
  apply MemLp.of_bound (jump_meas g hF k s t).aestronglyMeasurable (2 * C)
  refine .of_forall fun ω => ?_
  rw [norm_norm]
  exact (jump_norm_le _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (hC t ω) zero_le_two)

theorem wave_mem (d : ℕ) (g t : ℝ) (hF : IsTestFunction F) :
    MemLp (fun ω => ‖wave g F t ω‖) 2 (disorder d) := by
  obtain ⟨C,hC⟩ := wave_bounded d g hF
  apply MemLp.of_bound (meas_norm (wave_meas g t hF)).aestronglyMeasurable C
  exact .of_forall fun ω => by rw [norm_norm]; exact hC t ω

theorem psi_nonneg (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (s : ℝ) :
    0 ≤ phaseSeminorm g F k s := Real.sqrt_nonneg _

theorem psi_shift (hF : IsTestFunction F) (g : ℝ) (k : Vec d) (s t : ℝ) :
    √(∫ ω, ‖jump g F k s t ω‖ ^ 2 ∂disorder d) = phaseSeminorm g F k s := by
  unfold jump
  rw [shift_norm hF.smooth.continuous, Real.sqrt_sq (psi_nonneg _ _ _ _)]

theorem jump_add (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (u v t : ℝ) (ω : Disorder d) :
    jump g F k (u + v) t ω =
      jump g F k u (v + t) ω + evol (hamiltonian g ω) u (jump g F k v t ω) := by
  have he (W U V : Op d) : comm W (U * V) = comm W U * V + U * comm W V := by
    simp only [comm, sub_mul, mul_sub, mul_assoc]
    abel
  unfold jump wave
  rw [evol_add, evol_add, he]
  rfl

theorem jump_zero (g : ℝ) (F : ℝ → ℂ) (k : Vec d) (t : ℝ) (ω : Disorder d) :
    jump g F k 0 t ω = 0 := by
  simp [jump, evol_zero, comm]

theorem psi_even (g : ℝ) (hF : IsTestFunction F) (k : Vec d) (s : ℝ) :
    phaseSeminorm g F k (-s) = phaseSeminorm g F k s := by
  rw [← psi_shift hF g k (-s) (s + 0), ← psi_shift hF g k s 0]
  have he (ω : Disorder d) : ‖jump g F k (-s) (s + 0) ω‖ = ‖jump g F k s 0 ω‖ := by
    have h := jump_add g F k (-s) s 0 ω
    rw [neg_add_cancel, jump_zero] at h
    rw [eq_neg_of_add_eq_zero_left h.symm, norm_neg,
      norm_evol_apply (hamiltonian_isSelfAdjoint g ω)]
  simp_rw [he]

theorem psi_add (g : ℝ) (hF : IsTestFunction F) (k : Vec d) (u v : ℝ) :
    phaseSeminorm g F k (u + v) ≤ phaseSeminorm g F k u + phaseSeminorm g F k v := by
  rw [← psi_shift hF g k (u + v) 0, ← psi_shift hF g k u (v + 0), ← psi_shift hF g k v 0]
  refine l2_triangle (jump_mem g hF k u (v + 0)) (jump_mem g hF k v 0)
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun ω => ?_)
  rw [jump_add]
  exact (norm_add_le _ _).trans_eq (by rw [norm_evol_apply (hamiltonian_isSelfAdjoint g ω)])

end Fields

theorem lemma_4_4_2_proof (F : ℝ → ℂ) (hF : IsTestFunction F) (g : ℝ)
    (k : Vec d) (s u v : ℝ) :
    phaseSeminorm g F k (-s) = phaseSeminorm g F k s ∧
      phaseSeminorm g F k (u + v) ≤ phaseSeminorm g F k u + phaseSeminorm g F k v :=
  ⟨Fields.psi_even g hF k s, Fields.psi_add g hF k u v⟩

end AndersonDiffusion
