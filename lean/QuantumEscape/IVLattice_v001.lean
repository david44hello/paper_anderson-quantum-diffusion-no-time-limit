-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVFiltered_v001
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

abbrev Op (d : ℕ) := StateSpace d →L[ℂ] StateSpace d
def cut (S : Set (Site d)) (v : StateSpace d) : StateSpace d :=
  ⟨S.indicator v, (lp.memℓp v).mono' (fun i => by
    by_cases h : i ∈ S <;> simp [Set.indicator,h])⟩

theorem cut_in (S : Set (Site d)) (v : StateSpace d) (i : Site d) (hi : i ∈ S) :
    cut S v i = v i := Set.indicator_of_mem hi _
theorem cut_out (S : Set (Site d)) (v : StateSpace d) (i : Site d) (hi : i ∉ S) :
    cut S v i = 0 := Set.indicator_of_notMem hi _

theorem cut_bound (S : Set (Site d)) (v : StateSpace d) : ‖cut S v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num)
  intro x
  by_cases h : x ∈ S
  · rw [cut_in _ _ _ h]
  · rw [cut_out _ _ _ h,norm_zero];exact norm_nonneg _

theorem cut_sq (S : Set (Site d)) (v : StateSpace d) :
    ‖cut S v‖^2 = ∑' x, S.indicator (fun y => ‖v y‖^2) x := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) (cut S v)
  norm_num at h
  rw [h]
  apply tsum_congr
  intro i
  by_cases hi : i ∈ S
  · rw [cut_in _ _ _ hi,Set.indicator_of_mem hi]
  · rw [cut_out _ _ _ hi,Set.indicator_of_notMem hi];simp

def psi (l t : ℝ) (ω : Configuration d) : StateSpace d :=
  NormedSpace.exp ((((-t:ℝ):ℂ)*Complex.I) • hamiltonian l ω) (lp.single 2 0 (1:ℂ))

theorem psi_bound (l t : ℝ) (ω : Configuration d) : ‖psi l t ω‖ ≤ 1 := by
  let +nondep : NormedAlgebra ℚ (Op d) := .restrictScalars ℚ ℂ (Op d)
  have ha := hamiltonian_isSelfAdjoint l ω
  have hs : star (((-t:ℝ):ℂ)*Complex.I) = -(((-t:ℝ):ℂ)*Complex.I) := by simp
  have hskew : (((-t:ℝ):ℂ)*Complex.I) • hamiltonian l ω ∈ skewAdjoint (Op d) := by
    rw [skewAdjoint.mem_iff,star_smul,hs,ha.star_eq]
    exact neg_smul (((-t:ℝ):ℂ)*Complex.I) (hamiltonian l ω)
  have hu := NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hskew
  unfold psi
  apply le_trans (ContinuousLinearMap.le_opNorm _ _)
  rw [lp.norm_single (by norm_num),norm_one,mul_one]
  rcases subsingleton_or_nontrivial (Op d) with hsub | hnon
  · rw [Subsingleton.elim (NormedSpace.exp _) (0 : Op d),norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hu).le

def physical (l t : ℝ) (S : Set (Site d)) :=
  ∫ ω, (∑' x, S.indicator (fun y => ‖psi l t ω y‖^2) x) ∂disorderLaw d

def Unfiltered (d : ℕ) : Prop :=
  ∃ a b p δ : ℝ, 0 < a ∧ a < b ∧ 0 < p ∧ 0 < δ ∧
    ∀ l : ℝ, 0 < l → l < δ → ∀ t : ℝ, 41/l^8 ≤ t →
      p ≤ physical (d:=d) l t (shell coord (a * scale l t) (b * scale l t))

end IV.Time



