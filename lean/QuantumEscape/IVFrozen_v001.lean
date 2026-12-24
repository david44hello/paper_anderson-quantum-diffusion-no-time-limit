-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVFiber_v001
@[expose] public section
variable [AndersonAC.S78.Ratio]
open MeasureTheory AndersonAC.AgentS78
open AndersonAC.S2 (binaryValue binaryValue_measurable binary_prefix_suffix binarySuffix_eq_scaled binaryPrefix uniformInterval AuxiliaryLaw SignIndex)
open AndersonAC.SolS2
open AndersonAC.S9 AndersonAC.SolS9 OAI.Anderson
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace IV
variable {d m : ℕ}

theorem hermSite {n : Type} [Fintype n] [DecidableEq n] (i : n) (a : ℝ) :
    ((a : ℂ) • siteProjection i).IsHermitian := by
  ext x y
  by_cases h : x = y
  · subst y
    by_cases e : x = i <;> simp [siteProjection,e]
  · simp [siteProjection,h,Ne.symm h]

namespace Trace
variable (R : Trace d m)

def width (l : ℝ) (j : ℕ) := l / 2^(j-R.P.n₀)

def base (i : Torus d m) (j : ℕ) (l : ℝ) (ω : R.Ω) :=
  periodicHamiltonian l (trueConfig ω) -
    ((R.width l j * (R.draw i j ω : ℝ) : ℝ) : ℂ) • siteProjection i

theorem base_meas (i : Torus d m) (j : ℕ) (l : ℝ) : Measurable (R.base i j l) := by
  unfold base
  exact ((continuous_periodicHamiltonian d m l).measurable.comp
    (trueConfig_measurable d m _)).sub
    ((Continuous.measurable (f := fun z : ℂ => z • siteProjection i) (continuous_id.smul continuous_const)).comp
      (Complex.measurable_ofReal.comp ((measurable_subtype_coe.comp (R.mdraw i j)).const_mul _)))

theorem base_herm (i : Torus d m) (j : ℕ) (l : ℝ) (ω : R.Ω) :
    (R.base i j l ω).IsHermitian :=
  (periodicHamiltonian_isHermitian_proof d m l _).sub (hermSite i _)

theorem split_site (i : Torus d m) (j : ℕ) (l : ℝ) (ω : R.Ω) :
    l * (trueConfig ω i : ℝ) - R.width l j * (R.draw i j ω : ℝ) =
      l * binaryPrefix 1 (j - R.P.n₀) (trueDigits ω i) := by
  let h := j - R.P.n₀
  have hs : binaryValue (1 / 2^h) (fun k => trueDigits ω i (h+k)) =
      (1 / 2^h) * (R.draw i j ω : ℝ) := by
    change _ = _ * binaryValue 1 (fun k => trueDigits ω i (h+k))
    unfold binaryValue
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    ring
  change l * binaryValue 1 (trueDigits ω i) - l / 2^h * _ = _
  rw [binary_prefix_suffix 1 h, binarySuffix_eq_scaled,hs]
  unfold h
  ring

theorem base_fixed (i : Torus d m) (j : ℕ) (l : ℝ)
    (mask : Set (SignIndex (Torus d m))) (hm : mask ⊆ Set.range (R.tailAt i j)) (ω : R.Ω) :
    R.base i j l (signFlip _ mask ω) = R.base i j l ω := by
  classical
  let v := signFlip (Torus d m) mask ω
  have hd (x : Torus d m) (k : ℕ) (hx : x ≠ i ∨ k < j-R.P.n₀) :
      trueDigits v x k = trueDigits ω x k := by
    have hn : Sum.inl (x,k) ∉ mask := by
      intro h
      obtain ⟨a,ha⟩ := hm h
      simp only [tailAt,Sum.inl.injEq,Prod.mk.injEq] at ha
      rcases hx with h|h
      · exact h ha.1.symm
      · omega
    simp [trueDigits,v,signFlip,flipSigns,hn]
  have hp : binaryPrefix 1 (j-R.P.n₀) (trueDigits v i) =
      binaryPrefix 1 (j-R.P.n₀) (trueDigits ω i) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hd i k (.inr (Finset.mem_range.mp hk))]
  change R.base i j l v = _
  ext x y
  by_cases he : x = y
  · subst y
    by_cases hi : x = i
    · subst x
      have eq := (R.split_site i j l v).trans (by rw [hp, ← R.split_site])
      have hc := congrArg Complex.ofReal eq
      simp only [Complex.ofReal_sub,Complex.ofReal_mul] at hc
      simp [base,periodicHamiltonian,siteProjection]
      linear_combination hc
    · have eq : trueConfig v x = trueConfig ω x := by
        unfold trueConfig
        simp only [show trueDigits v x = trueDigits ω x from funext fun k => hd x k (.inl hi)]
      simp [base,periodicHamiltonian,siteProjection,hi,eq]
  · simp [base,periodicHamiltonian,siteProjection,he]
end Trace
end IV

