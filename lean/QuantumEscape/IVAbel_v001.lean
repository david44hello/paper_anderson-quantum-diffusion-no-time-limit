-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVScalar_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time

def average (D : ℝ → ℝ) (T : ℝ) := ∫ s in Set.Ioi (0:ℝ), Real.exp (-s) * D (T*s)
def loss (t w : ℝ) := 1 - Real.cos (t*w)

theorem loss_range (t w : ℝ) : 0 ≤ loss t w ∧ loss t w ≤ 2 := by
  unfold loss
  constructor <;> linarith [Real.cos_le_one (t*w),Real.neg_one_le_cos (t*w)]

theorem mass : (∫ s in Set.Ioi (0:ℝ), Real.exp (-s)) = 1 := by
  simpa using integral_exp_mul_Ioi (a:= -1) (by norm_num) 0

theorem transform (T w : ℝ) : average (fun t => loss t w) T = h (T*w) := by
  let a : ℂ := -1 + ((T*w:ℝ):ℂ) * Complex.I
  have ha : a.re < 0 := by simp [a]
  have hi := integrableOn_exp_mul_complex_Ioi ha 0
  have he : (fun s : ℝ => Real.exp (-s) * loss (T*s) w) =
      fun s : ℝ => Real.exp (-s) - (Complex.exp (a * s)).re := by
    funext s
    simp [Complex.exp_re,loss,a,mul_sub]
    ring_nf
  unfold average
  have hh : IntegrableOn (fun s : ℝ => (Complex.exp (a * s)).re) (Set.Ioi 0) := hi.re
  rw [he,integral_sub (integrableOn_exp_neg_Ioi _) hh,mass]
  have hre : (∫ s in Set.Ioi (0:ℝ), (Complex.exp (a * s)).re) =
      (∫ s in Set.Ioi (0:ℝ), Complex.exp (a * s)).re := integral_re hi
  rw [hre,integral_exp_mul_complex_Ioi ha]
  simp [a,h,Complex.div_re,Complex.normSq_apply, sq]
  field_simp
  ring

variable (ν : Measure ℝ) [IsFiniteMeasure ν]
def deficit (c t : ℝ) := c + ∫ w, loss t w ∂ν

theorem int_loss (t : ℝ) : Integrable (loss t) ν := by
  refine ⟨by unfold loss;fun_prop,HasFiniteIntegral.of_bounded (C:=2) ?_⟩
  filter_upwards [] with w
  rw [Real.norm_eq_abs,abs_of_nonneg (loss_range t w).1]
  exact (loss_range t w).2

theorem int_h (T : ℝ) : Integrable (fun w => h (T*w)) ν := by
  refine ⟨by apply Measurable.aestronglyMeasurable; unfold h;fun_prop,HasFiniteIntegral.of_bounded (C:=1) ?_⟩
  filter_upwards [] with w
  rw [Real.norm_eq_abs,abs_of_nonneg (h_range _).1]
  exact (h_range _).2

theorem spectral (c T : ℝ) :
    average (deficit ν c) T = c + ∫ w, h (T*w) ∂ν := by
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  have hi : Integrable (fun s : ℝ => Real.exp (-s)) μ := integrableOn_exp_neg_Ioi _
  let g := fun (s w : ℝ) => Real.exp (-s) * loss (T*s) w
  have hprod : Integrable (Function.uncurry g) (μ.prod ν) := by
    apply ((hi.comp_fst (ν:=ν)).mul_const 2).mono' (by unfold Function.uncurry g loss; fun_prop)
    filter_upwards [] with p
    simp only [Function.uncurry,g,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (loss_range _ _).1]
    exact mul_le_mul_of_nonneg_left (loss_range _ _).2 (Real.exp_pos _).le
  have he (s : ℝ) : Real.exp (-s)*deficit ν c (T*s) =
      Real.exp (-s)*c + ∫ w, g s w ∂ν := by
    unfold deficit g
    rw [mul_add,integral_const_mul]
  unfold average
  simp_rw [he]
  have hg : Integrable (fun s => ∫ w, g s w ∂ν) μ := hprod.integral_prod_left
  change (∫ s, Real.exp (-s) * c + (∫ w, g s w ∂ν) ∂μ) = _
  rw [integral_add (hi.mul_const c) hg,integral_mul_const,
    integral_integral_swap hprod]
  change (∫ s in Set.Ioi (0:ℝ), Real.exp (-s))*c + _ = _
  rw [mass,one_mul]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun w => transform T w)

end IV.Time

