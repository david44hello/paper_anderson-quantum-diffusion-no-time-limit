-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVTransfer_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time
open OAI.Anderson
variable {d : ℕ}

def radius (x : Site d) := Real.sqrt (∑ i : Fin d, (coord i x)^2)
def annulus (d : ℕ) (r R : ℝ) := {x : Site d | r < radius x ∧ radius x ≤ R}

/-- The unfiltered, prescribed-time, Euclidean shell. -/
def TheoremIV (d : ℕ) : Prop :=
  ∃ a b p δ : ℝ, 0 < a ∧ a < b ∧ 0 < p ∧ 0 < δ ∧
    ∀ l : ℝ, 0 < l → l < δ → ∀ t : ℝ, 41/l^8 ≤ t →
      p ≤ physical l t (annulus d (a * scale l t) (b * scale l t))

theorem euclid (r R : ℝ) (hR : 0 ≤ R) :
    shell (d:=d) coord r R ⊆ annulus d r (Real.sqrt d * R) := by
  intro x hx
  obtain ⟨⟨i,hi⟩,hu⟩ := hx
  constructor
  · refine hi.trans_le ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f:=fun j => (coord j x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  · unfold radius
    have hs : ∑ j : Fin d, (coord j x)^2 ≤ (d:ℝ)*R^2 := by
      have hh (j : Fin d) (_ : j ∈ Finset.univ) : (coord j x)^2 ≤ R^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu j) 2
      simpa using Finset.sum_le_sum hh
    refine (Real.sqrt_le_sqrt hs).trans ?_
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hR]

theorem physical_mono (l t : ℝ) {S U : Set (Site d)} (hu : S ⊆ U) :
    physical l t S ≤ physical l t U := by
  unfold physical
  simp_rw [← cut_sq]
  apply integral_mono (physical_int l t S) (physical_int l t U)
  intro ω
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply lp.norm_mono (by norm_num)
  intro x
  by_cases h : x ∈ S
  · rw [cut_in _ _ _ h,cut_in _ _ _ (hu h)]
  · rw [cut_out _ _ _ h,norm_zero];exact norm_nonneg _

theorem euclidean_result (hd : 3 ≤ d) (hu : Unfiltered d) : TheoremIV d := by
  obtain ⟨a,b,p,δ,ha,hab,hp,hδ,h⟩ := hu
  have hb : 0 < b := ha.trans hab
  have hz : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ d by omega))
  refine ⟨a,Real.sqrt d*b,p,δ,ha,hab.trans_le (le_mul_of_one_le_left hb.le hz),hp,hδ,?_⟩
  intro l hl hlt t ht
  have htt : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [mul_assoc]
  exact (h l hl hlt t ht).trans (physical_mono _ _ (euclid _ _ (by unfold scale; positivity)))

end IV.Time
