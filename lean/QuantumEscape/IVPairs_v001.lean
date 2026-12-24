-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVAtoms_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time
open scoped Matrix ComplexConjugate Topology NNReal
open IV.Compression
namespace Pairs

/- Trace conjugation adapted from Yao Xu, AndersonAC/S9Fin/PoissonTrace,
27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. -/
variable {n : Type} [Fintype n] [DecidableEq n]

theorem hs_unitary (U : unitary (Matrix n n ℂ)) (M : Matrix n n ℂ) :
    hs (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U M) = hs M := by
  rw [hs_trace,hs_trace]
  change (star _ * _ : Matrix n n ℂ).trace.re = (star M * M).trace.re
  rw [← map_star,← map_mul,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self,one_mul]

def osc (V : Matrix n n ℂ) (e a : n → ℝ) (t : ℝ) :=
  let Z := Matrix.diagonal (fun i => amp (a i) (e i) t)
  hs (V*Z - Z*V)

theorem osc_rep (V : Matrix n n ℂ) (e a : n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Rep (osc V e a) := by
  unfold osc hs
  simp only [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  refine sum Finset.univ (fun i t => ∑ j, ‖V j i * amp (a i) (e i) t -
    amp (a j) (e j) t * V j i‖^2) ?_
  intro i
  refine sum Finset.univ (fun j t => ‖V j i * amp (a i) (e i) t -
    amp (a j) (e j) t * V j i‖^2) ?_
  intro j
  simp_rw [mul_comm (amp (a j) (e j) _) (V j i),← mul_sub,norm_mul,mul_pow,amp_diff]
  exact mul (atom _ _ (sq_nonneg _) (mul_nonneg (by have := ha i; positivity) (ha j)) _)
    (sq_nonneg _)

def filteredMatrix (H : Matrix n n ℂ) (hH : H.IsHermitian) (g : ℝ → ℝ) (t : ℝ) :=
  Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) hH.eigenvectorUnitary
    (Matrix.diagonal fun i => amp (g (hH.eigenvalues i)) (hH.eigenvalues i) t)

def matrixD (H : Matrix n n ℂ) (hH : H.IsHermitian) (g : ℝ → ℝ) (f : n → ℂ) (t : ℝ) :=
  1/(2*(Fintype.card n:ℝ))*hs (comm f (filteredMatrix H hH g t))

theorem matrix_rep (H : Matrix n n ℂ) (hH : H.IsHermitian) {g : ℝ → ℝ}
    (hg : ∀ x, 0 ≤ g x) (f : n → ℂ) : Rep (matrixD H hH g f) := by
  let U := hH.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  let V := φ.symm (Matrix.diagonal f)
  have hf : φ V = Matrix.diagonal f := φ.apply_symm_apply _
  have he : matrixD H hH g f = fun t =>
      1/(2*(Fintype.card n:ℝ))*osc V hH.eigenvalues (g ∘ hH.eigenvalues) t := by
    funext t
    let Z := Matrix.diagonal fun i => amp (g (hH.eigenvalues i)) (hH.eigenvalues i) t
    unfold matrixD IV.Compression.comm
    change _ = 1/(2*(Fintype.card n:ℝ))*hs (V*Z - Z*V)
    have hh : hs (φ (V*Z - Z*V)) = hs (V*Z - Z*V) := hs_unitary U _
    rw [← hh,map_sub,map_mul,map_mul,hf]
    rfl
  rw [he]
  exact mul (osc_rep _ _ _ (fun i => hg _)) (by positivity)

end Pairs
end IV.Time
