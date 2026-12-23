-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVTent_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter OAI.Anderson
open scoped ENNReal Topology Matrix.Norms.L2Operator Matrix ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace IV.Time.Limit
open Pairs
variable {d m : ℕ}
def seg (a r : ℝ) := Set.Icc (a-r) (a+r)
def ik (a r η x y : ℝ) := ∫ E in seg a r, ker η x y E
theorem seg_mem {a r E : ℝ} : E ∈ seg a r ↔ |E-a| ≤ r := by
  rw [abs_le,seg,Set.mem_Icc]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem width {r : ℝ} (hr : 0 < r) (a : ℝ) : volume.real (seg a r) = 2*r := by
  rw [seg,Real.volume_real_Icc_of_le (by linarith)]
  ring

variable {r η : ℝ}

theorem pole_area (_hη : 0 < η) (x a b : ℝ) (hab : a ≤ b) :
    (∫ E in Set.Icc a b, pole η x E) ≤ Real.pi := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  unfold pole den
  rw [intervalIntegral.integral_comp_sub_left (fun z => η/(η^2+z^2)) x,
    integral_div_sq_add_sq]
  linarith [Real.arctan_lt_pi_div_two ((x-a)/η),Real.neg_pi_div_two_lt_arctan ((x-b)/η)]

theorem ik_nonneg (hη : 0 < η) (a r x y : ℝ) : 0 ≤ ik a r η x y :=
  integral_nonneg (kernel_nonneg hη x y)

theorem ik_upper (hη : 0 < η) (hr : 0 < r) (a x y : ℝ) :
    ik a r η x y ≤ 4*Real.pi*weight η x y := by
  have hx : Integrable (pole η x) (volume.restrict (Set.Icc (a-r) (a+r))) := (pole_cont hη x).integrableOn_Icc
  have hy : Integrable (pole η y) (volume.restrict (Set.Icc (a-r) (a+r))) := (pole_cont hη y).integrableOn_Icc
  have hw : 0 ≤ weight η x y := (h_range _).1
  have ha : a-r ≤ a+r := by linarith
  refine (integral_mono ((ker_cont hη x y).integrableOn_Icc : IntegrableOn _ (seg a r) volume)
    ((hx.add hy).const_mul (2*weight η x y)) (ker_upper hη x y)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hx hy]
  nlinarith only [mul_le_mul_of_nonneg_right (pole_area hη x _ _ ha) hw,
    mul_le_mul_of_nonneg_right (pole_area hη y _ _ ha) hw]

theorem ik_lower (hη : 0 < η) (hs : η ≤ r) {a x : ℝ} (hx : |x-a| ≤ 3*r) (y : ℝ) :
    weight η x y ≤ 4*ik a (4*r) η x y := by
  let J := Set.Icc x (x+η)
  have sub : J ⊆ seg a (4*r) := by
    intro E hE
    rw [seg_mem,abs_le]
    rw [abs_le] at hx
    obtain ⟨h1,h2⟩ := hE
    constructor <;> linarith
  have h1 : (∫ E in J, weight η x y) ≤ ∫ E in J, 4*η*ker η x y E := by
    apply setIntegral_mono_on (integrableOn_const (by simp))
      (((ker_cont hη x y).integrableOn_Icc : IntegrableOn _ J volume).const_mul _) measurableSet_Icc
    intro E hE
    obtain ⟨h₁,h₂⟩ := hE
    exact ker_lower hη x y E (abs_le.mpr (by constructor <;> linarith))
  rw [setIntegral_const,smul_eq_mul,integral_const_mul,
    show volume.real J = η by rw [Real.volume_real_Icc_of_le (by linarith)];ring] at h1
  have h2 : (∫ E in J, ker η x y E) ≤ ik a (4*r) η x y :=
    setIntegral_mono_set ((ker_cont hη x y).integrableOn_Icc : IntegrableOn _ (seg a (4*r)) volume)
      (Eventually.of_forall (kernel_nonneg hη x y)) (Eventually.of_forall sub)
  apply le_of_mul_le_mul_left _ hη
  nlinarith only [h1,mul_le_mul_of_nonneg_left h2 hη.le]
end IV.Time.Limit
