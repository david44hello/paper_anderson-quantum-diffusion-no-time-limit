-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Defs.Steps
public import AndersonDiffusion.Proofs.Basic
public import AndersonDiffusion.Proofs.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The Kubo identity and the bound (1.10) for the conductivity

* `kubo_position`: the commutator `[X_l, G(z)] = -i G(z) v_l G(z)`, applied to `e₀`. It is the
  derivative at `s = 0` of the commutator of `G(z)` with the phase `exp(i s x_l)`.
* `kubo_identity_proof`: `η² 𝔼 ∑ₓ |x_l|² |G(E+iη)_{x0}|² = π σ_{η,l}(E)`, by the Ward identity
  and the cyclicity of the trace per unit volume.
* `thm_1_2_3_conductivity_proof`: the bound `σ_{η,l}(E) ≥ c g⁻²` of Theorem 1.2(3). The limit (3.11)
  at the wave vectors `0` and `g √η e_l` bounds the commutator of the phase with the resolvent from
  below, and `|exp(i k·x) - 1| ≤ |k| |x_l|` compares it with the second moment.
-/

@[expose] public section

namespace AndersonDiffusion

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-! ## The phases in one coordinate direction -/

/-- The wave vector `s e_l`. -/
noncomputable def kuboDir (l : Fin d) (s : ℝ) : Vec d := s • EuclideanSpace.single l (1 : ℝ)

theorem kubo_dotSite (l : Fin d) (s : ℝ) (x : Site d) :
    dotSite (kuboDir l s) x = s * (x l : ℝ) := by
  simp [dotSite, kuboDir]

/-- The hopping operator `(e^{is} - 1) T_{-e_l} + (e^{-is} - 1) T_{e_l}`. -/
noncomputable def kuboHop (l : Fin d) (s : ℝ) : Op d :=
  (Complex.exp (Complex.I * (s : ℂ)) - 1) • shiftOp (-unitSite l) +
    (Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) - 1) • shiftOp (unitSite l)

theorem kuboHop_apply (l : Fin d) (s : ℝ) (ψ : State d) (x : Site d) :
    (kuboHop l s ψ) x = (Complex.exp (Complex.I * (s : ℂ)) - 1) * ψ (x + unitSite l) +
      (Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) - 1) * ψ (x - unitSite l) := by
  change _ * ψ (x - -unitSite l) + _ * ψ (x - unitSite l) = _
  rw [sub_neg_eq_add]

theorem kubo_norm_hop_le (l : Fin d) (s : ℝ) : ‖(kuboHop l s : Op d)‖ ≤ 2 * |s| := by
  have h1 : ‖(Complex.exp (Complex.I * (s : ℂ)) - 1) • (shiftOp (-unitSite l) : Op d)‖ ≤ |s| := by
    rw [norm_smul]
    have := mul_le_mul (Real.norm_exp_I_mul_ofReal_sub_one_le (x := s))
      (norm_shiftOp_le (-unitSite l)) (norm_nonneg _) (norm_nonneg _)
    simpa using this
  have h2 : ‖(Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) - 1) • (shiftOp (unitSite l) : Op d)‖ ≤
      |s| := by
    rw [norm_smul]
    have := mul_le_mul (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -s))
      (norm_shiftOp_le (unitSite l)) (norm_nonneg _) (norm_nonneg _)
    simpa using this
  unfold kuboHop
  linarith [norm_add_le ((Complex.exp (Complex.I * (s : ℂ)) - 1) • (shiftOp (-unitSite l) : Op d))
    ((Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) - 1) • (shiftOp (unitSite l) : Op d))]

theorem kubo_phase_add (l : Fin d) (s : ℝ) (x : Site d) (j : Fin d) :
    Complex.exp (Complex.I * (dotSite (kuboDir l s) (x + unitSite j) : ℂ)) =
      Complex.exp (Complex.I * (dotSite (kuboDir l s) x : ℂ)) *
        (1 + if j = l then Complex.exp (Complex.I * (s : ℂ)) - 1 else 0) := by
  rw [kubo_dotSite, kubo_dotSite]
  by_cases h : j = l
  · subst h
    simp only [ite_true, add_sub_cancel]
    rw [← Complex.exp_add]
    congr 1
    simp [unitSite]
    ring
  · have h0 : (x + unitSite j) l = x l := by
      simp [unitSite, Ne.symm h]
    rw [h0, ite_eq_right h, add_zero, mul_one]

theorem kubo_phase_sub (l : Fin d) (s : ℝ) (x : Site d) (j : Fin d) :
    Complex.exp (Complex.I * (dotSite (kuboDir l s) (x - unitSite j) : ℂ)) =
      Complex.exp (Complex.I * (dotSite (kuboDir l s) x : ℂ)) *
        (1 + if j = l then Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) - 1 else 0) := by
  rw [kubo_dotSite, kubo_dotSite]
  by_cases h : j = l
  · subst h
    simp only [ite_true, add_sub_cancel]
    rw [← Complex.exp_add]
    congr 1
    simp [unitSite]
    ring
  · have h0 : (x - unitSite j) l = x l := by
      simp [unitSite, Ne.symm h]
    rw [h0, ite_eq_right h, add_zero, mul_one]

/-- The conjugation of the Hamiltonian by a phase. -/
theorem kubo_ham_phase (g : ℝ) (ω : Disorder d) (l : Fin d) (s : ℝ) :
    hamiltonian g ω * phaseOp (kuboDir l s) =
      phaseOp (kuboDir l s) * (hamiltonian g ω - kuboHop l s) := by
  refine op_ext fun x y => ?_
  generalize delta y = ψ
  change (hamiltonian g ω (phaseOp (kuboDir l s) ψ)) x =
    Complex.exp (Complex.I * (dotSite (kuboDir l s) x : ℂ)) *
      ((hamiltonian g ω ψ) x - (kuboHop l s ψ) x)
  rw [hamiltonian_apply, hamiltonian_apply, kuboHop_apply]
  simp only [phaseOp_apply, kubo_phase_add, kubo_phase_sub]
  have key : ∑ j, (Complex.exp (Complex.I * (dotSite (kuboDir l s) x : ℂ)) *
        (1 + if j = l then Complex.exp (Complex.I * (s : ℂ)) - 1 else 0) * ψ (x + unitSite j) +
      Complex.exp (Complex.I * (dotSite (kuboDir l s) x : ℂ)) *
        (1 + if j = l then Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) - 1 else 0) *
          ψ (x - unitSite j)) =
      Complex.exp (Complex.I * (dotSite (kuboDir l s) x : ℂ)) *
        (∑ j, (ψ (x + unitSite j) + ψ (x - unitSite j)) +
          ((Complex.exp (Complex.I * (s : ℂ)) - 1) * ψ (x + unitSite l) +
            (Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) - 1) * ψ (x - unitSite l))) := by
    have hl : ((Complex.exp (Complex.I * (s : ℂ)) - 1) * ψ (x + unitSite l) +
            (Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) - 1) * ψ (x - unitSite l)) =
        ∑ j, if j = l then ((Complex.exp (Complex.I * (s : ℂ)) - 1) * ψ (x + unitSite j) +
            (Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) - 1) * ψ (x - unitSite j)) else 0 := by
      simp
    rw [hl, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [key]
  ring

section Resolvent

variable (g : ℝ) (ω : Disorder d) {z : ℂ}

/-- The commutator of a phase with the resolvent. -/
theorem kubo_phase_resolvent (hz : z.im ≠ 0) (l : Fin d) (s : ℝ) :
    phaseOp (kuboDir l s) * resolventOp (hamiltonian g ω) z =
      resolventOp (hamiltonian g ω) z * phaseOp (kuboDir l s) -
        resolventOp (hamiltonian g ω) z * (phaseOp (kuboDir l s) * (kuboHop l s *
          resolventOp (hamiltonian g ω) z)) := by
  have h1 := mul_resolventOp_cancel (hamiltonian_isSelfAdjoint g ω) hz
  have h2 := resolventOp_mul_cancel (hamiltonian_isSelfAdjoint g ω) hz
  have h3 := kubo_ham_phase g ω l s
  set G := resolventOp (hamiltonian g ω) z
  set H := hamiltonian g ω
  set W := phaseOp (kuboDir l s)
  set K : Op d := kuboHop l s
  have h4 : W * K = W * (H - z • 1) - (H - z • 1) * W := by
    rw [mul_sub] at h3
    rw [mul_sub, sub_mul, h3, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    abel
  calc W * G = G * W - (G * W * ((H - z • 1) * G) - (G * (H - z • 1)) * W * G) := by
        rw [h1, h2, mul_one, one_mul]; abel
    _ = G * W - G * ((W * (H - z • 1) - (H - z • 1) * W) * G) := by
        simp only [sub_mul, mul_sub, mul_assoc]
    _ = _ := by rw [← h4, mul_assoc]

theorem kubo_phase_delta (k : Vec d) : phaseOp k (delta 0) = delta 0 := by
  ext x
  rw [phaseOp_apply, delta_apply]
  split_ifs with h
  · subst h; simp [dotSite]
  · simp

theorem kubo_velocity_apply (l : Fin d) (ψ : State d) : velocityOp l ψ =
    (-Complex.I) • (shiftOp (-unitSite l) ψ - shiftOp (unitSite l) ψ) := rfl

/-- `x_l G(z)_{x0} = -i (G(z) v_l G(z) e₀)(x)`. -/
theorem kubo_position (hz : z.im ≠ 0) (l : Fin d) (x : Site d) :
    (x l : ℂ) * (resolventOp (hamiltonian g ω) z (delta 0)) x =
      -Complex.I * (resolventOp (hamiltonian g ω) z
        (velocityOp l (resolventOp (hamiltonian g ω) z (delta 0)))) x := by
  set G := resolventOp (hamiltonian g ω) z with hG
  set ψ := G (delta 0) with hψ
  set A : ℂ := (G (shiftOp (-unitSite l) ψ)) x with hA
  set B : ℂ := (G (shiftOp (unitSite l) ψ)) x with hB
  let R : ℝ → ℂ := fun s => (G (phaseOp (kuboDir l s) (kuboHop l s (G (kuboHop l s ψ))))) x
  let e : ℝ → ℂ := fun s => Complex.exp (Complex.I * ((s * (x l : ℝ) : ℝ) : ℂ))
  let a : ℝ → ℂ := fun s => Complex.exp (Complex.I * (s : ℂ)) - 1
  let b : ℝ → ℂ := fun s => Complex.exp (Complex.I * ((-s : ℝ) : ℂ)) - 1
  have hop (s : ℝ) : (G (kuboHop l s ψ)) x = a s * A + b s * B := by
    have : kuboHop l s ψ = a s • shiftOp (-unitSite l) ψ + b s • shiftOp (unitSite l) ψ := rfl
    rw [this, map_add, map_smul, map_smul]
    rfl
  have hmain (s : ℝ) : (e s - 1) * ψ x = -(e s * (a s * A + b s * B)) - R s := by
    have h1 := congrArg (fun T : Op d => (T (delta 0)) x) (kubo_phase_resolvent g ω hz l s)
    have h2 := congrArg (fun T : Op d => (T (kuboHop l s ψ)) x) (kubo_phase_resolvent g ω hz l s)
    change (phaseOp (kuboDir l s) ψ) x = (G (phaseOp (kuboDir l s) (delta 0))) x -
      (G (phaseOp (kuboDir l s) (kuboHop l s ψ))) x at h1
    change (phaseOp (kuboDir l s) (G (kuboHop l s ψ))) x =
      (G (phaseOp (kuboDir l s) (kuboHop l s ψ))) x - R s at h2
    rw [phaseOp_apply, kubo_dotSite] at h1 h2
    rw [kubo_phase_delta, ← hψ] at h1
    rw [hop] at h2
    change e s * ψ x = _ at h1
    change e s * _ = _ at h2
    linear_combination h1 + h2
  have he : HasDerivAt e (Complex.I * (x l : ℂ)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * ((s * (x l : ℝ) : ℝ) : ℂ))
        (Complex.I * (x l : ℂ)) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (x l : ℝ)).ofReal_comp.const_mul Complex.I
      simpa using this
    simpa [e] using h1.cexp
  have ha : HasDerivAt a Complex.I 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul Complex.I
      simpa using this
    simpa [a] using h1.cexp.sub_const 1
  have hb : HasDerivAt b (-Complex.I) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * ((-s : ℝ) : ℂ)) (-Complex.I) 0 := by
      have := ((hasDerivAt_neg (0 : ℝ)).ofReal_comp).const_mul Complex.I
      simpa using this
    simpa [b] using h1.cexp.sub_const 1
  have hR : HasDerivAt R 0 0 := by
    have hbig : R =O[𝓝 (0 : ℝ)] fun s => ‖s - 0‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (‖G‖ * (2 * (‖G‖ * (2 * ‖ψ‖)))) (.of_forall fun s => ?_)
      have hs := kubo_norm_hop_le (d := d) l s
      have e1 : ‖kuboHop l s ψ‖ ≤ 2 * |s| * ‖ψ‖ := (kuboHop l s).le_of_opNorm_le hs _
      have e2 : ‖G (kuboHop l s ψ)‖ ≤ ‖G‖ * (2 * |s| * ‖ψ‖) := G.le_opNorm_of_le e1
      have e3 : ‖kuboHop l s (G (kuboHop l s ψ))‖ ≤ 2 * |s| * (‖G‖ * (2 * |s| * ‖ψ‖)) :=
        ((kuboHop l s).le_of_opNorm_le hs _).trans (by gcongr)
      have e4 : ‖G (phaseOp (kuboDir l s) (kuboHop l s (G (kuboHop l s ψ))))‖ ≤
          ‖G‖ * (2 * |s| * (‖G‖ * (2 * |s| * ‖ψ‖))) :=
        G.le_opNorm_of_le (by rwa [norm_phaseOp_apply])
      refine ((norm_apply_le _ x).trans e4).trans (le_of_eq ?_)
      simp only [sub_zero, norm_pow, Real.norm_eq_abs, abs_abs]
      ring
    have := (hbig.hasFDerivAt one_lt_two).hasDerivAt
    simpa using this
  have hL : HasDerivAt (fun s => (e s - 1) * ψ x) (Complex.I * (x l : ℂ) * ψ x) 0 :=
    (he.sub_const 1).mul_const (ψ x)
  have hr : HasDerivAt (fun s => -(e s * (a s * A + b s * B)) - R s)
      (-(Complex.I * A - Complex.I * B)) 0 := by
    have h1 := ((he.mul ((ha.mul_const A).add (hb.mul_const B))).neg).sub hR
    refine h1.congr_deriv ?_
    simp [e, a, b]
    ring
  have huniq := hL.unique ((funext hmain : (fun s => (e s - 1) * ψ x) = _) ▸ hr)
  have hv : (G (velocityOp l ψ)) x = -Complex.I * (A - B) := by
    rw [kubo_velocity_apply, map_smul, map_sub]
    rfl
  rw [hv]
  have hI := Complex.I_mul_I
  linear_combination (-Complex.I) * huniq + ((x l : ℂ) * ψ x) * hI

/-- For `Im z ≠ 0` the second moment of the resolvent column at `0` in the direction `l` is the squared norm
of `G v_l G e₀`. -/
theorem kubo_hasSum (hz : z.im ≠ 0) (l : Fin d) :
    HasSum (fun x : Site d => (x l : ℝ) ^ 2 * ‖green (hamiltonian g ω) z x 0‖ ^ 2)
      (‖(resolventOp (hamiltonian g ω) z * velocityOp l * resolventOp (hamiltonian g ω) z)
        (delta 0)‖ ^ 2) := by
  have h := Fields.Covariant.norm_mass
    ((resolventOp (hamiltonian g ω) z * velocityOp l * resolventOp (hamiltonian g ω) z) (delta 0))
  refine h.congr_fun ?_
  intro x
  have h1 := congrArg (fun c : ℂ => ‖c‖ ^ 2) (kubo_position g ω hz l x)
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, mul_pow] at h1
  rw [green]
  change _ = ‖(resolventOp (hamiltonian g ω) z
        (velocityOp l (resolventOp (hamiltonian g ω) z (delta 0)))) x‖ ^ 2
  rw [← h1]
  congr 1
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Resolvent

/-! ## Covariant fields and the trace per unit volume -/

/-- A measurable covariant random operator with a deterministic norm bound. -/
def KuboField (A : Disorder d → Op d) : Prop :=
  Fields.Covariant Fields.transport 1 A ∧ ∃ C : ℝ, ∀ ω, ‖A ω‖ ≤ C

theorem KuboField.mul {A B : Disorder d → Op d} (hA : KuboField A) (hB : KuboField B) :
    KuboField fun ω => A ω * B ω := by
  obtain ⟨hA1, C, hC⟩ := hA
  obtain ⟨hB1, D, hD⟩ := hB
  refine ⟨by simpa only [one_mul] using hA1.mul hB1, C * D, fun ω => ?_⟩
  exact (norm_mul_le _ _).trans
    (mul_le_mul (hC ω) (hD ω) (norm_nonneg _) ((norm_nonneg _).trans (hC ω)))

theorem KuboField.bounded {A : Disorder d → Op d} (hA : KuboField A) : IsBoundedRandom A :=
  ⟨fun x y => hA.1.meas_entry x y, hA.2⟩

theorem KuboField.covariant {A : Disorder d → Op d} (hA : KuboField A) : IsCovariant A :=
  Fields.as_covariant hA.1

theorem kubo_field_resolvent (g : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    KuboField fun ω : Disorder d => resolventOp (hamiltonian g ω) z := by
  refine ⟨?_, |z.im|⁻¹, fun ω => norm_resolventOp_le (hamiltonian_isSelfAdjoint g ω) hz⟩
  have hc : Continuous fun u : ℝ => ((u : ℂ) - z)⁻¹ := by
    refine (Complex.continuous_ofReal.sub continuous_const).inv₀ fun u hu => hz ?_
    have := congrArg Complex.im hu
    simpa using this
  have h := (Fields.hamiltonian_field d g).complex_filter (hamiltonian_isSelfAdjoint g) hc
  have he : (fun ω : Disorder d => resolventOp (hamiltonian g ω) z) =
      fun ω => cfc (fun w : ℂ => ((w.re : ℂ) - z)⁻¹) (hamiltonian g ω) :=
    funext fun ω => resolventOp_eq_filterOp (hamiltonian_isSelfAdjoint g ω) hz
  rw [he]
  exact h

theorem kubo_field_velocity (l : Fin d) : KuboField fun _ : Disorder d => velocityOp l :=
  ⟨((Fields.translation (-unitSite l)).sub (Fields.translation (unitSite l))).smul _,
    ‖(velocityOp l : Op d)‖, fun _ => le_rfl⟩

theorem kubo_star_velocity (l : Fin d) : star (velocityOp l : Op d) = velocityOp l := by
  have h1 := star_shiftOp (unitSite l)
  have h2 := star_shiftOp (-unitSite l)
  rw [neg_neg] at h2
  rw [ContinuousLinearMap.star_eq_adjoint] at h1 h2 ⊢
  unfold velocityOp
  rw [map_smulₛₗ, map_sub, h1, h2, map_neg, Complex.conj_I, neg_neg]
  module

theorem kubo_trace_smul (c : ℂ) (B : Disorder d → Op d) :
    traceVol (fun ω => c • B ω) = c * traceVol B := by
  unfold traceVol
  rw [← integral_const_mul]
  congr 1
  funext ω
  rw [smul_apply, inner_smul_right]

/-- The Ward identity and the cyclicity of the trace give
`η² 𝔼‖G(z) v_l G(z) e₀‖² = π σ_{η,l}(E)`, `z = E + iη`. -/
theorem kubo_trace (g η E : ℝ) (hη : 0 < η) (l : Fin d) :
    η ^ 2 * ∫ ω, ‖(resolventOp (hamiltonian g ω) (E + η * Complex.I) * velocityOp l *
        resolventOp (hamiltonian g ω) (E + η * Complex.I)) (delta 0)‖ ^ 2 ∂disorder d =
      Real.pi * conductivity g η l E := by
  have him : ((E : ℂ) + η * Complex.I).im = η := by simp
  set z : ℂ := (E : ℂ) + η * Complex.I with hzdef
  have hz : z.im ≠ 0 := by rw [him]; exact hη.ne'
  have hzc : ((starRingEnd ℂ) z).im ≠ 0 := by simpa using hz
  have hG := kubo_field_resolvent (d := d) g hz
  have hV := kubo_field_velocity l
  have hS : KuboField fun ω : Disorder d => star (resolventOp (hamiltonian g ω) z) := by
    have h := kubo_field_resolvent (d := d) g hzc
    simpa only [star_resolventOp (hamiltonian_isSelfAdjoint g _) hz] using h
  have hA := (((hV.mul hS).mul hG).mul hV).mul hG
  have h1 : (fun ω : Disorder d => velocityOp l * imOp (resolventOp (hamiltonian g ω) z) *
      (velocityOp l * imOp (resolventOp (hamiltonian g ω) z))) = fun ω =>
      ((η ^ 2 : ℝ) : ℂ) • (velocityOp l * star (resolventOp (hamiltonian g ω) z) *
        resolventOp (hamiltonian g ω) z * velocityOp l * resolventOp (hamiltonian g ω) z *
          star (resolventOp (hamiltonian g ω) z)) := by
    funext ω
    have e1 := imOp_resolventOp (hamiltonian_isSelfAdjoint g ω) hz
    have e2 := imOp_resolventOp' (hamiltonian_isSelfAdjoint g ω) hz
    nth_rw 1 [e1]
    rw [e2, him]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    congr 1
    push_cast
    ring
  have h2 := trace_cyclic_proof _ _ hA.bounded hS.bounded hA.covariant hS.covariant
  have h3 : (fun ω : Disorder d => star (resolventOp (hamiltonian g ω) z) *
      (velocityOp l * star (resolventOp (hamiltonian g ω) z) *
        resolventOp (hamiltonian g ω) z * velocityOp l * resolventOp (hamiltonian g ω) z)) =
      fun ω => star (resolventOp (hamiltonian g ω) z * velocityOp l *
        resolventOp (hamiltonian g ω) z) * (resolventOp (hamiltonian g ω) z * velocityOp l *
          resolventOp (hamiltonian g ω) z) := by
    funext ω
    simp only [star_mul, kubo_star_velocity, mul_assoc]
  unfold conductivity
  rw [← hzdef, h1, kubo_trace_smul, h2, h3, Fields.trace_star_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re, mul_inv_cancel_left₀ Real.pi_ne_zero]

theorem kubo_identity_proof (g η E : ℝ) (hη : 0 < η) (l : Fin d) :
    (∀ ω : Disorder d, Summable fun x : Site d =>
        (x l : ℝ) ^ 2 * ‖green (hamiltonian g ω) (E + η * Complex.I) x 0‖ ^ 2) ∧
      η ^ 2 * ∫ ω, ∑' x : Site d,
          (x l : ℝ) ^ 2 * ‖green (hamiltonian g ω) (E + η * Complex.I) x 0‖ ^ 2 ∂disorder d =
        Real.pi * conductivity g η l E := by
  have hz : ((E : ℂ) + η * Complex.I).im ≠ 0 := by simpa using hη.ne'
  refine ⟨fun ω => (kubo_hasSum g ω hz l).summable, ?_⟩
  simp_rw [fun ω : Disorder d => (kubo_hasSum g ω hz l).tsum_eq]
  exact kubo_trace g η E hη l

/-! ## The comparison of the commutators at two spectral parameters -/

theorem kubo_comm_shift (g : ℝ) (ω : Disorder d) (W : Op d) {z₀ z : ℂ} (hz₀ : z₀.im ≠ 0)
    (hz : z.im ≠ 0) :
    comm W (resolventOp (hamiltonian g ω) z₀) =
      (1 + (z₀ - z) • resolventOp (hamiltonian g ω) z₀) *
        (comm W (resolventOp (hamiltonian g ω) z) *
          (1 + (z₀ - z) • resolventOp (hamiltonian g ω) z₀)) := by
  have h1 := resolventOp_sub (hamiltonian_isSelfAdjoint g ω) hz₀ hz
  have h2 := resolventOp_sub (hamiltonian_isSelfAdjoint g ω) hz hz₀
  set G₀ := resolventOp (hamiltonian g ω) z₀
  set G := resolventOp (hamiltonian g ω) z
  have e1 : (1 + (z₀ - z) • G₀) * G = G₀ := by
    rw [add_mul, one_mul, smul_mul_assoc, ← h1]; abel
  have e2 : G * (1 + (z₀ - z) • G₀) = G₀ := by
    rw [mul_add, mul_one, mul_smul_comm]
    have h3 : (z₀ - z) • (G * G₀) = -((z - z₀) • (G * G₀)) := by module
    rw [h3, ← h2]
    abel
  unfold comm
  calc W * G₀ - G₀ * W
      = (1 + (z₀ - z) • G₀) * (W * G₀) - (G₀ * (W * (1 + (z₀ - z) • G₀))) := by
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        abel
    _ = (1 + (z₀ - z) • G₀) * (W * (G * (1 + (z₀ - z) • G₀))) -
          ((1 + (z₀ - z) • G₀) * G) * (W * (1 + (z₀ - z) • G₀)) := by rw [e1, e2]
    _ = _ := by simp only [mul_sub, sub_mul, mul_assoc]

theorem kubo_integral_le {B : Disorder d → Op d} {u : Disorder d → State d} {b C : ℝ}
    (hb : ∀ ω, ‖B ω‖ ≤ b) (hm : ∀ i, Measurable fun ω => u ω i) (hC : ∀ ω, ‖u ω‖ ≤ C) :
    ∫ ω, ‖B ω (u ω)‖ ^ 2 ∂disorder d ≤ b ^ 2 * ∫ ω, ‖u ω‖ ^ 2 ∂disorder d := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
    ((Fields.sq_integrable hm hC).const_mul _) (.of_forall fun ω => ?_)
  change ‖B ω (u ω)‖ ^ 2 ≤ b ^ 2 * ‖u ω‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((B ω).le_of_opNorm_le (hb ω) _) 2

theorem kubo_comm_field (g : ℝ) (k : Vec d) {z : ℂ} (hz : z.im ≠ 0) :
    Fields.Covariant Fields.transport (Fields.character k)
      (fun ω => comm (phaseOp k) (resolventOp (hamiltonian g ω) z)) := by
  have hG := (kubo_field_resolvent (d := d) g hz).1
  have h₁ := (Fields.phase k).mul hG
  have h₂ := hG.mul (Fields.phase k)
  rw [mul_one] at h₁
  rw [one_mul] at h₂
  exact h₁.sub h₂

theorem kubo_norm_phase (k : Vec d) : ‖(phaseOp k : Op d)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ => by rw [norm_phaseOp_apply, one_mul]

theorem kubo_norm_comm_le (g : ℝ) (k : Vec d) {z : ℂ} (hz : z.im ≠ 0) (ω : Disorder d) :
    ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z)‖ ≤ 2 * |z.im|⁻¹ := by
  have hW := kubo_norm_phase k
  have hG := norm_resolventOp_le (hamiltonian_isSelfAdjoint g ω) hz
  have h1 := (norm_mul_le (phaseOp k) (resolventOp (hamiltonian g ω) z)).trans
    (mul_le_mul hW hG (norm_nonneg _) zero_le_one)
  have h2 := (norm_mul_le (resolventOp (hamiltonian g ω) z) (phaseOp k)).trans
    (mul_le_mul hG hW (norm_nonneg _) (by positivity))
  unfold comm
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

theorem kubo_norm_star (T : Op d) : ‖star T‖ = ‖T‖ := ContinuousLinearMap.adjoint.norm_map T

theorem kubo_comparison (g : ℝ) (k : Vec d) (z₀ z : ℂ) (hz₀ : 0 < z₀.im) (hz : 0 < z.im) :
    ∫ ω, ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z₀) (delta 0)‖ ^ 2 ∂disorder d ≤
      (1 + ‖z₀ - z‖ / z₀.im) ^ 4 *
        ∫ ω, ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z) (delta 0)‖ ^ 2 ∂disorder d := by
  set b : ℝ := 1 + ‖z₀ - z‖ / z₀.im with hb
  have hb0 : 0 ≤ b := by positivity
  let B : Disorder d → Op d := fun ω => 1 + (z₀ - z) • resolventOp (hamiltonian g ω) z₀
  let D : Disorder d → Op d := fun ω => comm (phaseOp k) (resolventOp (hamiltonian g ω) z)
  have hBn (ω : Disorder d) : ‖B ω‖ ≤ b := by
    refine (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le ?_)
    rw [norm_smul, div_eq_mul_inv]
    have h := norm_resolventOp_le (hamiltonian_isSelfAdjoint g ω) hz₀.ne'
    rw [abs_of_pos hz₀] at h
    gcongr
  have hBs (ω : Disorder d) : ‖star (B ω)‖ ≤ b := by rw [kubo_norm_star]; exact hBn ω
  have hBf : Fields.Covariant Fields.transport 1 B :=
    Fields.Covariant.one.add ((kubo_field_resolvent (d := d) g hz₀.ne').1.smul _)
  have hDf : Fields.Covariant Fields.transport (Fields.character k) D :=
    kubo_comm_field g k hz.ne'
  have hDB : Fields.Covariant Fields.transport (Fields.character k) fun ω => D ω * B ω := by
    simpa only [mul_one] using hDf.mul hBf
  have hDn (ω : Disorder d) : ‖D ω‖ ≤ 2 * |z.im|⁻¹ := kubo_norm_comm_le g k hz.ne' ω
  have hnorm1 {T : Op d} {C : ℝ} (hT : ‖T‖ ≤ C) : ‖T (delta 0)‖ ≤ C := by
    simpa only [norm_delta, mul_one] using T.le_of_opNorm_le hT (delta 0)
  have hswap {A : Disorder d → Op d}
      (hA : Fields.Covariant Fields.transport (Fields.character k) A) :
      ∫ ω, ‖A ω (delta 0)‖ ^ 2 ∂disorder d = ∫ ω, ‖star (A ω) (delta 0)‖ ^ 2 ∂disorder d :=
    hA.trace_swap (disorder d) Fields.transport_measure (Fields.character_norm k)
  have hstar (i : Site d) : Measurable fun ω => (star (D ω) (delta 0)) i := by
    have he (ω : Disorder d) : (star (D ω) (delta 0)) i = (starRingEnd ℂ) ((D ω (delta i)) 0) :=
      Fields.Covariant.adjoint_entry _ _ _
    simp_rw [he]
    exact Complex.continuous_conj.measurable.comp (hDf.meas_entry 0 i)
  calc ∫ ω, ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z₀) (delta 0)‖ ^ 2 ∂disorder d
      = ∫ ω, ‖B ω ((D ω * B ω) (delta 0))‖ ^ 2 ∂disorder d := by
        congr 1
        funext ω
        rw [kubo_comm_shift g ω (phaseOp k) hz₀.ne' hz.ne']
        rfl
    _ ≤ b ^ 2 * ∫ ω, ‖(D ω * B ω) (delta 0)‖ ^ 2 ∂disorder d :=
        kubo_integral_le hBn (fun i => hDB.meas_entry i 0) (C := 2 * |z.im|⁻¹ * b) fun ω =>
          hnorm1 ((norm_mul_le _ _).trans
            (mul_le_mul (hDn ω) (hBn ω) (norm_nonneg _) (by positivity)))
    _ = b ^ 2 * ∫ ω, ‖star (B ω) (star (D ω) (delta 0))‖ ^ 2 ∂disorder d := by
        rw [hswap hDB]
        simp only [star_mul]
        rfl
    _ ≤ b ^ 2 * (b ^ 2 * ∫ ω, ‖star (D ω) (delta 0)‖ ^ 2 ∂disorder d) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg b)
        exact kubo_integral_le hBs hstar (C := 2 * |z.im|⁻¹) fun ω =>
          hnorm1 (by rw [kubo_norm_star]; exact hDn ω)
    _ = b ^ 4 * ∫ ω, ‖D ω (delta 0)‖ ^ 2 ∂disorder d := by rw [← hswap hDf]; ring

/-! ## The commutator with a phase and the rows of the resolvent -/

theorem kubo_comm_apply (g : ℝ) (ω : Disorder d) (z : ℂ) (k : Vec d) (x : Site d) :
    (comm (phaseOp k) (resolventOp (hamiltonian g ω) z) (delta 0)) x =
      (Complex.exp (Complex.I * (dotSite k x : ℂ)) - 1) * green (hamiltonian g ω) z x 0 := by
  change (phaseOp k (resolventOp (hamiltonian g ω) z (delta 0))) x -
    (resolventOp (hamiltonian g ω) z (phaseOp k (delta 0))) x = _
  rw [kubo_phase_delta, phaseOp_apply, sub_mul, one_mul]
  rfl

/-- The bound `|exp(i s x_l) - 1| ≤ |s| |x_l|` in the square mean. -/
theorem kubo_comm_le (g : ℝ) (ω : Disorder d) {z : ℂ} (hz : z.im ≠ 0) (l : Fin d) (s : ℝ) :
    ‖comm (phaseOp (kuboDir l s)) (resolventOp (hamiltonian g ω) z) (delta 0)‖ ^ 2 ≤
      s ^ 2 * ‖(resolventOp (hamiltonian g ω) z * velocityOp l * resolventOp (hamiltonian g ω) z)
        (delta 0)‖ ^ 2 := by
  have h1 := Fields.Covariant.norm_mass
    (comm (phaseOp (kuboDir l s)) (resolventOp (hamiltonian g ω) z) (delta 0))
  have h2 := (kubo_hasSum g ω hz l).mul_left (s ^ 2)
  refine hasSum_le (fun x => ?_) h1 h2
  have h3 : ‖Complex.exp (Complex.I * ((s * (x l : ℝ) : ℝ) : ℂ)) - 1‖ ^ 2 ≤
      s ^ 2 * (x l : ℝ) ^ 2 := by
    rw [← mul_pow, ← sq_abs (s * (x l : ℝ))]
    exact pow_le_pow_left₀ (norm_nonneg _) Real.norm_exp_I_mul_ofReal_sub_one_le 2
  rw [kubo_comm_apply, kubo_dotSite, norm_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)

/-- The characteristic function of a row of the resolvent. -/
noncomputable def kuboRow (g : ℝ) (z : ℂ) (k : Vec d) (ω : Disorder d) : ℂ :=
  ∑' x : Site d, Complex.exp (Complex.I * (dotSite k x : ℂ)) *
    ((‖green (hamiltonian g ω) z 0 x‖ ^ 2 : ℝ) : ℂ)

theorem kubo_row_mass (g : ℝ) (ω : Disorder d) {z : ℂ} (hz : z.im ≠ 0) :
    HasSum (fun x : Site d => ‖green (hamiltonian g ω) z 0 x‖ ^ 2)
      (‖resolventOp (hamiltonian g ω) z (delta 0)‖ ^ 2) := by
  simp_rw [green_symm g ω z hz 0]
  exact Fields.Covariant.norm_mass _

theorem kubo_row_norm (g : ℝ) (ω : Disorder d) (z : ℂ) (k : Vec d) (x : Site d) :
    ‖Complex.exp (Complex.I * (dotSite k x : ℂ)) *
      ((‖green (hamiltonian g ω) z 0 x‖ ^ 2 : ℝ) : ℂ)‖ = ‖green (hamiltonian g ω) z 0 x‖ ^ 2 := by
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

theorem kubo_row_summable (g : ℝ) (ω : Disorder d) {z : ℂ} (hz : z.im ≠ 0) (k : Vec d) :
    Summable fun x : Site d => Complex.exp (Complex.I * (dotSite k x : ℂ)) *
      ((‖green (hamiltonian g ω) z 0 x‖ ^ 2 : ℝ) : ℂ) := by
  refine Summable.of_norm ?_
  simp_rw [kubo_row_norm]
  exact (kubo_row_mass g ω hz).summable

theorem kubo_norm_row_le (g : ℝ) (ω : Disorder d) {z : ℂ} (hz : z.im ≠ 0) (k : Vec d) :
    ‖kuboRow g z k ω‖ ≤ |z.im|⁻¹ ^ 2 := by
  have h1 := norm_tsum_le_tsum_norm (kubo_row_summable g ω hz k).norm
  simp_rw [kubo_row_norm, (kubo_row_mass g ω hz).tsum_eq] at h1
  refine h1.trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  simpa only [norm_delta, mul_one] using (resolventOp (hamiltonian g ω) z).le_of_opNorm_le
    (norm_resolventOp_le (hamiltonian_isSelfAdjoint g ω) hz) (delta 0)

theorem kubo_row_measurable (g : ℝ) {z : ℂ} (hz : z.im ≠ 0) (k : Vec d) :
    Measurable (kuboRow (d := d) g z k) := by
  refine Measurable.tsum fun x => measurable_const.mul ?_
  have h : Measurable fun ω : Disorder d => green (hamiltonian g ω) z 0 x :=
    (kubo_field_resolvent (d := d) g hz).1.meas_entry 0 x
  exact Complex.continuous_ofReal.measurable.comp (h.norm.pow_const 2)

theorem kubo_row_integrable (g η : ℝ) {z : ℂ} (hz : z.im ≠ 0) (k : Vec d) (c : ℂ) :
    Integrable (fun ω => ‖(η : ℂ) * kuboRow g z k ω - c‖) (disorder d) := by
  refine Integrable.of_bound
    (((kubo_row_measurable g hz k).const_mul _).sub_const c).norm.aestronglyMeasurable
    (‖(η : ℂ)‖ * |z.im|⁻¹ ^ 2 + ‖c‖) (.of_forall fun ω => ?_)
  rw [norm_norm]
  refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (kubo_norm_row_le g ω hz k) (norm_nonneg _)

/-- `‖[W_k, G(z)] e₀‖² = 2 Re (S(0) - S(k))`, `S(k) = ∑ₓ exp(i k·x) |G(z)_{0x}|²`. -/
theorem kubo_comm_eq_row (g : ℝ) (ω : Disorder d) {z : ℂ} (hz : z.im ≠ 0) (k : Vec d) :
    ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z) (delta 0)‖ ^ 2 =
      2 * ((kuboRow g z 0 ω).re - (kuboRow g z k ω).re) := by
  have h0 := Complex.reCLM.hasSum (kubo_row_summable g ω hz 0).hasSum
  have hk := Complex.reCLM.hasSum (kubo_row_summable g ω hz k).hasSum
  refine (Fields.Covariant.norm_mass _).unique (((h0.sub hk).mul_left 2).congr_fun fun x => ?_)
  rw [kubo_comm_apply, green_symm g ω z hz x 0]
  have hd0 : dotSite (0 : Vec d) x = 0 := by simp [dotSite]
  have hn : ‖Complex.exp (Complex.I * (dotSite k x : ℂ))‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  simp only [Complex.reCLM_apply, hd0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, Complex.re_mul_ofReal, Complex.ofReal_re]
  generalize Complex.exp (Complex.I * (dotSite k x : ℂ)) = e at hn ⊢
  have h1 : ‖e - 1‖ ^ 2 = 2 - 2 * e.re := by
    have h2 : e.re * e.re + e.im * e.im = 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm, hn, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linear_combination h2
  rw [norm_mul, mul_pow, h1]
  ring

/-- The phase signal: if `η` times the characteristic functions of the rows at `0` and `k` differ from `1` and
from `q` by at most `ε` in the mean, then `η` times the mean square of the commutator with the phase is at
least `2(1 - q) - 4ε`. -/
theorem kubo_signal (g η : ℝ) {z : ℂ} (hz : z.im ≠ 0) (k : Vec d) (q ε : ℝ)
    (h0 : ∫ ω, ‖(η : ℂ) * kuboRow g z 0 ω - ((1 : ℝ) : ℂ)‖ ∂disorder d ≤ ε)
    (hk : ∫ ω, ‖(η : ℂ) * kuboRow g z k ω - (q : ℂ)‖ ∂disorder d ≤ ε) :
    2 * (1 - q) - 4 * ε ≤
      η * ∫ ω, ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z) (delta 0)‖ ^ 2
        ∂disorder d := by
  have i0 := kubo_row_integrable (d := d) g η hz 0 ((1 : ℝ) : ℂ)
  have ik := kubo_row_integrable (d := d) g η hz k (q : ℂ)
  have ic : Integrable (fun ω =>
      ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z) (delta 0)‖ ^ 2) (disorder d) := by
    refine Fields.sq_integrable (fun i => (kubo_comm_field g k hz).meas_entry i 0)
      (C := 2 * |z.im|⁻¹) fun ω => ?_
    simpa only [norm_delta, mul_one] using
      (comm (phaseOp k) (resolventOp (hamiltonian g ω) z)).le_of_opNorm_le
        (kubo_norm_comm_le g k hz ω) (delta 0)
  have hpt (ω : Disorder d) : 2 * (1 - q) -
      (2 * ‖(η : ℂ) * kuboRow g z 0 ω - ((1 : ℝ) : ℂ)‖ +
        2 * ‖(η : ℂ) * kuboRow g z k ω - (q : ℂ)‖) ≤
      η * ‖comm (phaseOp k) (resolventOp (hamiltonian g ω) z) (delta 0)‖ ^ 2 := by
    rw [kubo_comm_eq_row g ω hz k]
    have h1 := (abs_le.1 (Complex.abs_re_le_norm
      ((η : ℂ) * kuboRow g z 0 ω - ((1 : ℝ) : ℂ)))).1
    have h2 := (abs_le.1 (Complex.abs_re_le_norm ((η : ℂ) * kuboRow g z k ω - (q : ℂ)))).2
    rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at h1 h2
    linarith
  have hint := integral_mono ((integrable_const (2 * (1 - q))).sub
    ((i0.const_mul 2).add (ik.const_mul 2))) (ic.const_mul η) hpt
  rw [integral_const_mul] at hint
  refine le_trans ?_ hint
  have e1 := integral_sub (integrable_const (2 * (1 - q)))
    ((i0.const_mul 2).add (ik.const_mul 2)) (μ := disorder d)
  have e2 := integral_add (i0.const_mul 2) (ik.const_mul 2) (μ := disorder d)
  simp only [Pi.add_apply] at e1
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [e1, e2, integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  linarith

/-! ## The lower bound for the conductivity -/

theorem kubo_isCompact_band (d : ℕ) (e₂ : ℝ) : IsCompact (closure (band d e₂)) := by
  unfold band
  split_ifs
  · exact (Metric.isBounded_Ioo _ _).isCompact_closure
  · exact (Metric.isBounded_Ioo _ _).isCompact_closure

set_option linter.unusedVariables false in
theorem thm_1_2_3_conductivity_proof (hd : 3 ≤ d) (e₂ : ℝ) (he₂ : e₂ ∈ Set.Ioo (0 : ℝ) (1 / 100))
    (hshell : ShellRegularity d e₂) (hrow : PhysicalRowLimit d e₂) :
    ∃ c > 0, ∃ gd > 0, ∀ g, 0 < g → g < gd → ∀ l : Fin d, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ E ∈ band d e₂, c * (g ^ 2)⁻¹ ≤ conductivity g η l E := by
  obtain ⟨U, -, hUc, -, hcont, him, hDc, hDpos, -⟩ := hshell
  have hJ := kubo_isCompact_band d e₂
  have hr : ContinuousOn (rFree d) (closure (band d e₂)) := hcont.mono hUc
  have hpos : ∀ E ∈ closure (band d e₂), 0 < (rFree d E).im := fun E hE => by
    rw [(him E (hUc hE)).1]
    exact mul_pos Real.pi_pos (him E (hUc hE)).2
  obtain ⟨p₀, hp₀, hp₀'⟩ := hJ.exists_forall_le'
    (f := fun E => (rFree d E).im) (Complex.continuous_im.comp_continuousOn hr) hpos
  obtain ⟨D₀, hD₀, hD₀'⟩ := hJ.exists_forall_le' (hDc.mono hUc) fun E hE => hDpos E (hUc hE)
  obtain ⟨M₀, hM₀⟩ := hJ.exists_bound_of_continuousOn hr
  set M : ℝ := |M₀| + 1 with hM
  have hMpos : 0 < M := by positivity
  have hMr : ∀ E ∈ closure (band d e₂), ‖rFree d E‖ + 1 ≤ M := fun E hE =>
    add_le_add ((hM₀ E hE).trans (le_abs_self _)) le_rfl
  set β : ℝ := D₀ / (2 * M) with hβ
  have hβpos : 0 < β := by positivity
  set δ : ℝ := 1 - 1 / (1 + β) with hδ
  have hδpos : 0 < δ := by
    have : 1 / (1 + β) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  obtain ⟨κ, hκ, hlim⟩ := hrow (δ / 4) (by positivity) 1 (2 * p₀) (2 * M) (by positivity)
  set C : ℝ := 1 + M / p₀ with hC
  have hCpos : 0 < C := by positivity
  refine ⟨δ / (Real.pi * C ^ 4), by positivity, κ, hκ, fun g hg hgκ l => ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < κ * g ^ 2 by positivity)] with η hη E hE
  obtain ⟨hη0, hηκ⟩ := hη
  have hE' := subset_closure hE
  have hp := hpos E hE'
  have hpM : (rFree d E).im ≤ M :=
    (Complex.im_le_norm _).trans (by linarith [hMr E hE'])
  have hz₀ : ((E : ℂ) + η * rFree d E).im = η * (rFree d E).im := by simp
  have hz : ((E : ℂ) + η * Complex.I).im = η := by simp
  have hz₀pos : 0 < ((E : ℂ) + η * rFree d E).im := by rw [hz₀]; positivity
  have hzpos : 0 < ((E : ℂ) + η * Complex.I).im := by rw [hz]; exact hη0
  -- the rows at the wave vectors `0` and `g √η e_l`
  have hsqrt : √(2 * η * (rFree d E).im / (2 * (rFree d E).im)) = √η := by
    congr 1
    field_simp
  have row (ξ : Vec d) (hξ : ‖ξ‖ ≤ 1) := hlim g η E (2 * (rFree d E).im) ξ hg hgκ hη0 hηκ hE hξ
    (by linarith [hp₀' E hE']) (by linarith)
  have row0 := row 0 (by simp)
  have rowl := row (EuclideanSpace.single l 1) (by simp)
  simp only [hsqrt, norm_zero, smul_zero] at row0
  simp only [hsqrt] at rowl
  have hl1 : ‖(EuclideanSpace.single l (1 : ℝ) : Vec d)‖ = 1 := by simp
  rw [hl1] at rowl
  have hq0 : 1 / (1 + drude d E * (0 : ℝ) ^ 2 / (2 * (rFree d E).im)) = 1 := by simp
  rw [hq0] at row0
  have hsig := kubo_signal g η hz₀pos.ne' (kuboDir l (g * √η)) _ (δ / 4) row0 rowl
  have hqδ : 1 / (1 + drude d E * (1 : ℝ) ^ 2 / (2 * (rFree d E).im)) ≤ 1 / (1 + β) := by
    have h1 : β ≤ drude d E * (1 : ℝ) ^ 2 / (2 * (rFree d E).im) := by
      rw [one_pow, mul_one]
      exact div_le_div₀ (hDpos E (hUc hE')).le (hD₀' E hE') (by positivity) (by linarith)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  -- the change of the spectral parameter
  have hcomp := kubo_comparison (d := d) g (kuboDir l (g * √η)) _ _ hz₀pos hzpos
  have hratio : 1 + ‖((E : ℂ) + η * rFree d E) - ((E : ℂ) + η * Complex.I)‖ /
      ((E : ℂ) + η * rFree d E).im ≤ C := by
    have h1 : ((E : ℂ) + η * rFree d E) - ((E : ℂ) + η * Complex.I) =
        (η : ℂ) * (rFree d E - Complex.I) := by ring
    have h2 : ‖rFree d E - Complex.I‖ ≤ M := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_I]
      exact hMr E hE'
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le, hz₀,
      mul_div_mul_left _ _ hη0.ne']
    exact add_le_add le_rfl (div_le_div₀ hMpos.le h2 hp₀ (hp₀' E hE'))
  set I₀ := ∫ ω, ‖comm (phaseOp (kuboDir l (g * √η)))
    (resolventOp (hamiltonian g ω) (E + η * rFree d E)) (delta 0)‖ ^ 2 ∂disorder d
  set I₁ := ∫ ω, ‖comm (phaseOp (kuboDir l (g * √η)))
    (resolventOp (hamiltonian g ω) (E + η * Complex.I)) (delta 0)‖ ^ 2 ∂disorder d
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun ω => sq_nonneg _
  -- the comparison with the second moment
  have hmom : I₁ ≤ (g * √η) ^ 2 *
      ∫ ω, ‖(resolventOp (hamiltonian g ω) (E + η * Complex.I) * velocityOp l *
        resolventOp (hamiltonian g ω) (E + η * Complex.I)) (delta 0)‖ ^ 2 ∂disorder d := by
    have hG := kubo_field_resolvent (d := d) g hzpos.ne'
    have hF := (hG.mul (kubo_field_velocity l)).mul hG
    obtain ⟨C', hC'⟩ := hF.2
    have hb (ω : Disorder d) : ‖(resolventOp (hamiltonian g ω) (E + η * Complex.I) *
        velocityOp l * resolventOp (hamiltonian g ω) (E + η * Complex.I)) (delta 0)‖ ≤ C' := by
      simpa only [norm_delta, mul_one] using
        ContinuousLinearMap.le_of_opNorm_le _ (hC' ω) (delta 0)
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
      ((Fields.sq_integrable (fun i => hF.1.meas_entry i 0) hb).const_mul _)
      (.of_forall fun ω => kubo_comm_le g ω hzpos.ne' l _)
  have hkubo := kubo_trace (d := d) g η E hη0 l
  set I₂ := ∫ ω, ‖(resolventOp (hamiltonian g ω) (E + η * Complex.I) * velocityOp l *
    resolventOp (hamiltonian g ω) (E + η * Complex.I)) (delta 0)‖ ^ 2 ∂disorder d
  have hfinal : δ ≤ C ^ 4 * (g ^ 2 * (Real.pi * conductivity g η l E)) := by
    calc δ ≤ η * I₀ := by linarith
      _ ≤ η * (C ^ 4 * I₁) := by
          refine mul_le_mul_of_nonneg_left (hcomp.trans ?_) hη0.le
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hratio 4) hI₁
      _ ≤ η * (C ^ 4 * ((g * √η) ^ 2 * I₂)) := by gcongr
      _ = _ := by
          rw [← hkubo, mul_pow, Real.sq_sqrt hη0.le]
          ring
  rw [← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
  linarith

end AndersonDiffusion
