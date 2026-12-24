-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVInstances_v001
public import QuantumEscape.IVEntry_v001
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
def phase (g : ℝ → ℝ) (t x : ℝ) := amp (g x) x t

theorem pc {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) : Continuous (phase g t) := by
  unfold phase amp;fun_prop
section
variable {A : Type} [CStarAlgebra A]
def flow (g : ℝ → ℝ) (t : ℝ) (a : A) :=
  cfc (fun x => (phase g t x).re) a + Complex.I • cfc (fun x => (phase g t x).im) a

theorem complex_flow {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) {a : A} (ha : IsSelfAdjoint a) :
    flow g t a = cfc (fun z : ℂ => phase g t z.re) a := by
  have hc := pc hg t
  unfold flow
  rw [cfc_real_eq_complex _ ha,cfc_real_eq_complex (fun x => (phase g t x).im) ha,
    ← cfc_const_mul _ _ _ (by fun_prop),← cfc_add _ _ _ (by fun_prop) (by fun_prop)]
  apply cfc_congr
  intro z _
  dsimp only
  rw [mul_comm,Complex.re_add_im]

theorem squared {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) {a : A} (ha : IsSelfAdjoint a) :
    star (flow g t a) * flow g t a = cfc (fun x => g x ^ 2) a := by
  have hc := pc hg t
  rw [complex_flow hg t ha,← cfc_star,← cfc_mul _ _ _ (by fun_prop) (by fun_prop),
    cfc_real_eq_complex _ ha]
  apply cfc_congr
  intro z _
  dsimp only
  rw [← starRingEnd_apply,RCLike.conj_mul]
  rw [phase,amp,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,← RCLike.ofReal_pow,sq_abs]
  rfl

theorem as_exp {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) {a : A} (ha : IsSelfAdjoint a) :
    flow g t a = cfc g a * NormedSpace.exp ((((-t:ℝ):ℂ)*Complex.I) • a) := by
  let z := ((-t:ℝ):ℂ)*Complex.I
  have hn : IsStarNormal a := ha.isStarNormal
  have hh : IsStarNormal (z • a) := by infer_instance
  rw [complex_flow hg t ha,cfc_real_eq_complex _ ha,← CFC.complex_exp_eq_normedSpace_exp hh,
    ← cfc_comp_smul z Complex.exp a (by fun_prop) hn,← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
  apply cfc_congr
  intro w hw
  dsimp only [smul_eq_mul]
  unfold phase amp
  congr 2
  rw [ha.mem_spectrum_eq_re hw,Complex.ofReal_re]
  unfold z
  push_cast
  ring
end

theorem as_matrix {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H.IsHermitian) (g : ℝ → ℝ) (t : ℝ) :
    filteredMatrix H hH g t = flow g t H := by
  unfold flow filteredMatrix
  rw [hH.cfc_eq,hH.cfc_eq]
  unfold Matrix.IsHermitian.cfc
  rw [← map_smul,← map_add,← Matrix.diagonal_smul,Matrix.diagonal_add]
  congr 2
  funext i
  change _ = ((phase g t (hH.eigenvalues i)).re:ℂ) +
    Complex.I * ((phase g t (hH.eigenvalues i)).im:ℂ)
  rw [mul_comm,Complex.re_add_im]
  rfl
end IV.Time.Limit
