-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVFrozen_v001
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

namespace Trace
variable (R : Trace d m)

theorem integrate_draw {X : Type} [MeasurableSpace X] (i : Torus d m) (j : ℕ)
    {D : Set R.Ω} (hD : R.ProductOn D (R.tailAt i j))
    (K : R.Ω → X) (hK : Measurable K)
    (hinv : ∀ mask ⊆ Set.range (R.tailAt i j), ∀ ω,
      K (signFlip (Torus d m) mask ω) = K ω)
    (F : X × SingleSite → ℝ) (hF : Measurable F)
    (hint : Integrable (fun ω => F (K ω, R.draw i j ω)) R.μ)
    (C : ℝ) (hb : ∀ ω, (∫ s, F (K ω,s) ∂uniformSite) ≤ C) :
    (∫ ω in D, F (K ω,R.draw i j ω) ∂R.μ) ≤ C * R.μ.real D := by
  let μ := R.μ.restrict D
  let g := fun ω => (K ω,R.draw i j ω)
  have hg : Measurable g := hK.prodMk (R.mdraw i j)
  have eq : μ.map g = (μ.map K).prod uniformSite :=
    R.disintegrate i j hD K hK hinv
  have hi : Integrable F ((μ.map K).prod uniformSite) := by
    rw [← eq]
    exact (integrable_map_measure hF.aestronglyMeasurable hg.aemeasurable).mpr hint.restrict
  change (∫ ω, F (g ω) ∂μ) ≤ _
  rw [← integral_map hg.aemeasurable hF.aestronglyMeasurable, eq, integral_prod F hi,
    integral_map hK.aemeasurable hi.integral_prod_left.aestronglyMeasurable]
  have hs := hi.integral_prod_left.comp_measurable hK
  refine (integral_mono hs (integrable_const C) hb).trans ?_
  rw [integral_const, smul_eq_mul,mul_comm,measureReal_restrict_apply_univ]

theorem weight_int (i : Torus d m) (l t : ℝ) (ht : 0 < t) :
    Integrable (R.weight l t i) R.μ := by
  refine ⟨(scalarQ_measurable _
    ((continuous_periodicHamiltonian d m l).measurable.comp (trueConfig_measurable d m R.M))
    R.E t i).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := t⁻¹) ?_⟩
  filter_upwards [] with ω
  rw [Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans ((matrix_entry_norm_le _ i i).trans
    (matrixResolvent_norm_pos _ (periodicHamiltonian_isHermitian_proof d m l _)
      R.E t ht))

theorem at_one_site (i : Torus d m) (j : ℕ) (l t : ℝ) (hl : 0 < l) (ht : 0 < t)
    {D : Set R.Ω} (hD : R.ProductOn D (R.tailAt i j)) :
    (∫ ω in D, R.weight l t i ω ∂R.μ) ≤
      Real.pi / (2 * R.width l j) * R.μ.real D := by
  let K := R.base i j l
  let c := R.width l j
  have hc : 0 < c := by unfold c width; positivity
  let H := fun p : Matrix (Torus d m) (Torus d m) ℂ × SingleSite =>
    p.1 + ((c * (p.2 : ℝ) : ℝ) : ℂ) • siteProjection i
  let F := fun p => scalarQ (H p) R.E t i
  have hf : Measurable F := scalarQ_measurable _ (by unfold H; fun_prop) _ _ _
  have hid : R.weight l t i = fun ω => F (K ω,R.draw i j ω) := by
    funext ω
    simp only [F,H,K,c,base,sub_add_cancel,weight]
  rw [hid]
  apply R.integrate_draw i j hD K (R.base_meas i j l) (R.base_fixed i j l) F hf
    (hid ▸ R.weight_int i l t ht)
  intro ω
  have hk := R.base_herm i j l ω
  let z := (matrixResolvent (K ω) R.E t i i)⁻¹
  have hz : 0 < -z.im := matrixResolvent_inverse_diagonal_im_neg _ hk _ _ ht i
  have he (s : SingleSite) : F (K ω,s) =
      -z.im / ((c * (s : ℝ) + z.re)^2 + (-z.im)^2) := by
    rw [neg_sq]
    exact scalarQ_rankOne_cauchy_kernel _ _ hk (hk.add (hermSite i _)) _ _ _ ht i rfl
  simp_rw [he]
  exact uniformSite_cauchy_integral_bound c z.re _ hc hz

theorem weighted {l : ℝ} (hl : 0 < l) (hu : 1/4 < u l) (hn : R.P.n₀ = n0 l) :
    R.Weighted l := by
  intro j hj hjm i t ht
  refine ⟨R.weight_int i l t ht, fun ω => scalarQ_nonneg _
    (periodicHamiltonian_isHermitian_proof d m l _) _ _ ht _,?_⟩
  have hb := ((R.exposure.2.2.2 j hj hjm).2.2.2.2 i).2
  refine (R.at_one_site i j l t hl ht hb).trans (mul_le_mul_of_nonneg_right ?_
    measureReal_nonneg)
  have hk : 1 ≤ 2 * (l * 2 ^ n0 l) := by
    rw [← (div_eq_iff (by positivity : (2:ℝ) ^ n0 l ≠ 0)).mp (coupling hl)]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 3 * u l),Real.sqrt_nonneg (3 * u l)]
  have he : (2:ℝ)^j = 2^(j-R.P.n₀) * 2^n0 l := by
    rw [← pow_add,← hn,Nat.sub_add_cancel hj.le]
  rw [width,div_le_iff₀ (by positivity),he]
  calc
    Real.pi ≤ Real.pi * (2 * (l * 2^n0 l)) := le_mul_of_one_le_right Real.pi_pos.le hk
    _ = _ := by field_simp <;> ring
end Trace
end IV
