-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVJ_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
/- Adapted from Yao Xu, S78/PhysicalCertificate, S9Schur/Schur, S78Comm/Commutator and S78Var/FrobeniusBounds. Apache-2.0, 27247591f6ccabad193e530c2babcffe4fc7fd96. -/
open AndersonAC.S78 AndersonAC.S9 AndersonAC.SolS9
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace IV.Compression
variable {n : Type} [Fintype n] [DecidableEq n]

def low (b : Factors) := 1 / (2*b.hi*upperD b)
def high (b : Factors) := 6*lowerD b*b.lo⁻¹
def penalty (b : Factors) := 4*low b+8

theorem positive (b : Factors) : 0 < low b ∧ 0 < high b ∧ 0 < penalty b := by
  obtain ⟨hu,hv⟩ := posD b
  obtain ⟨_,_,hl,hh⟩ := frame_pos b
  unfold penalty low high
  exact ⟨by positivity,by positivity,by positivity⟩

theorem sandwich (b : Factors) {N w D L M j x y : ℝ}
    (hN : 0 < N) (hL : 0 ≤ L) (hm : M ≤ N * L)
    (hl : b.hi⁻¹ * (N * w - 4*M) ≤ D) (hh : D ≤ b.lo⁻¹ * (3*N*w))
    (hu : D ≤ upperD b * (N*x)) (hv : N*x ≤ lowerD b * D)
    (hx : j ≤ 2*x + 2*y) (hy : x ≤ 2*j + 2*y) (hz : y ≤ 4*L) :
    low b*w - penalty b * L ≤ j ∧ j ≤ high b*w + penalty b * L := by
  obtain ⟨hU,hV⟩ := posD b
  obtain ⟨_,_,_,hb⟩ := frame_pos b
  have ha := (positive b).1
  have he : low b*(w-4*L) ≤ x/2 := by
    apply le_of_mul_le_mul_left _ hN
    have hr := (inv_mul_le_iff₀ hb).mp (hl.trans hu)
    unfold low
    field_simp
    apply le_of_mul_le_mul_left _ hN
    linarith only [hm,hr]
  have hf : 2*x ≤ high b*w := by
    apply le_of_mul_le_mul_left _ hN
    unfold high
    linarith only [hv.trans (mul_le_mul_of_nonneg_left hh hV.le)]
  unfold penalty
  constructor <;> linarith only [hx,hy,hz,he,hf,hL,mul_nonneg ha.le hL]

end IV.Compression
open MeasureTheory AndersonAC.AgentS78
open IV.Compression
namespace IV
variable {d m : ℕ}

def readout (l E t : ℝ) (k : Torus d m) (ω : OAI.Anderson.TorusConfiguration d m) :=
  J t (wave k) (matrixResolvent (OAI.Anderson.periodicHamiltonian l ω) E t)

theorem mreadout (l E t : ℝ) (k : Torus d m) : Measurable (readout l E t k) := by
  have hg : Measurable (fun ω : OAI.Anderson.TorusConfiguration d m =>
      matrixResolvent (OAI.Anderson.periodicHamiltonian l ω) E t) :=
    measurable_matrix_inverse.comp
      ((OAI.Anderson.continuous_periodicHamiltonian d m l).measurable.sub measurable_const)
  unfold readout J hs
  fun_prop

theorem readout_limits (l E t : ℝ) (k : Torus d m) (ht : 0 < t)
    (ω : OAI.Anderson.TorusConfiguration d m) :
    0 ≤ readout l E t k ω ∧ readout l E t k ω ≤ 2/t :=
  ⟨J_nonneg ht _ _,J_max _ (periodicHamiltonian_isHermitian_proof d m l ω)
    E t ht (wave k) (fun x => (AndersonAC.S3.character_norm_eq (d:=d)
    (L:=OAI.Anderson.sideLength m) k x).le)⟩

end IV

