-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVAbel_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time

open scoped Topology

def Comparisons (L T t D A B : ℝ) : Prop :=
  D ≤ 4*A ∧ B-2*A ≤ coeff L T t * D

/-- The sharp two-time comparison, preserving the constant of a filtered packet. -/
theorem two_times (ν : Measure ℝ) [IsFiniteMeasure ν] {c L T t : ℝ}
    (hc : 0 ≤ c) (ht : 0 < t) (hT : t ≤ T) :
    Comparisons L T t (deficit ν c t) (average (deficit ν c) T) (average (deficit ν c) (L*T)) := by
  rw [Comparisons,spectral,spectral,deficit]
  have h₁ : (∫ w, loss t w ∂ν) ≤ ∫ w, 4 * h (T*w) ∂ν := by
    apply integral_mono (int_loss ν t) ((int_h ν T).const_mul _)
    intro w
    apply upper_kernel
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le hT _) (sq_nonneg w)
  have h₂ : (∫ w, h (L*T*w)-2*h (T*w) ∂ν) ≤ ∫ w, coeff L T t * loss t w ∂ν := by
    apply integral_mono ((int_h ν (L*T)).sub ((int_h ν T).const_mul _)) ((int_loss ν t).const_mul _)
    intro w
    change h (L*T*w)-2*h (T*w) ≤ coeff L T t * loss t w
    rw [mul_assoc]
    exact lower_kernel L T t w ht hT
  rw [integral_const_mul] at h₁
  rw [integral_sub (int_h ν (L*T)) ((int_h ν T).const_mul _),
    integral_const_mul,integral_const_mul] at h₂
  have hp : 0 ≤ coeff L T t := by unfold coeff;positivity
  constructor <;> linarith only [hc,h₁,h₂,mul_nonneg hp hc]

/-- Only the three scalar limits need to hold at a common frequency. -/
theorem two_times_limit {c : ℕ → ℝ} {ν : ℕ → Measure ℝ} [∀ i, IsFiniteMeasure (ν i)]
    {L T t D A B : ℝ} (hc : ∀ i, 0 ≤ c i) (ht : 0 < t) (hT : t ≤ T)
    (hd : Tendsto (fun i => deficit (ν i) (c i) t) atTop (𝓝 D))
    (ha : Tendsto (fun i => average (deficit (ν i) (c i)) T) atTop (𝓝 A))
    (hb : Tendsto (fun i => average (deficit (ν i) (c i)) (L*T)) atTop (𝓝 B)) :
    Comparisons L T t D A B := by
  have hs i := two_times (ν i) (L:=L) (hc i) ht hT
  exact ⟨le_of_tendsto_of_tendsto' hd (ha.const_mul 4) (fun i => (hs i).1),
    le_of_tendsto_of_tendsto' (hb.sub (ha.const_mul 2)) (hd.const_mul _) (fun i => (hs i).2)⟩

end IV.Time

