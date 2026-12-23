-- This file was changed from its original, see THIRD_PARTY.md.
module
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
@[expose] public section
open MeasureTheory
noncomputable section
namespace IV

/-- A pretrial event can select an arbitrary measurable subpopulation, even a null one. -/
theorem mass_of_history {Ω : Type} [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ m₀)
    (F D : Set Ω) (hf : MeasurableSet[m₀] F) (hd : MeasurableSet[m] D)
    (b : ℝ) (h : ∀ᵐ ω ∂μ, μ[F.indicator (fun _ => (1:ℝ)) | m] ω ≤ b) :
    μ.real (D ∩ F) ≤ μ.real D * b := by
  have hi := (integrable_const (μ:=μ) (1:ℝ)).indicator hf
  have hle : (∫ ω in D, μ[F.indicator (fun _ => (1:ℝ)) | m] ω ∂μ) ≤ ∫ _ in D, b ∂μ :=
    integral_mono_ae integrable_condExp.integrableOn (integrable_const b) (ae_restrict_of_ae h)
  rw [setIntegral_condExp hm hi hd, setIntegral_indicator hf, setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one] at hle
  exact hle

end IV
