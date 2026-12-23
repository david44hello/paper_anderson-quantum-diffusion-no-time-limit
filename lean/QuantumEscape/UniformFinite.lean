module
public import Mathlib
@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
def xuUniform (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  Measure.uniformOfFinset Finset.univ

instance (α : Type*) [Fintype α] [Nonempty α] [MeasurableSpace α] :
    IsProbabilityMeasure (xuUniform α) := by
  constructor
  classical
  have hn : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [xuUniform, Measure.uniformOfFinset, Finset.sum_const,
    nsmul_eq_mul, ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _)]

@[simp] theorem xuUniform_singleton (α : Type*) [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α) :
    xuUniform α {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [xuUniform]
