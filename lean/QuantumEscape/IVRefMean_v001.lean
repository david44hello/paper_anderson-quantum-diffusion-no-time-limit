-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVRounded_v001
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
def gapBound (m : ℕ) (p : Polynomial ℂ) (ε : ℝ) :=
  6*ε + 2*Real.pi / (sideLength m:ℝ) * p.natDegree * 4

theorem ref_meas (p : Polynomial ℂ) (l : ℝ) (i : Fin d) (v : ℝ) :
    Measurable (refScore p l i v) := by
  unfold refScore
  apply Finset.measurable_fun_sum
  intro x _
  apply Measurable.const_mul
  apply Measurable.pow_const
  apply Measurable.norm
  let ev := (lp.evalCLM ℂ (fun _ : Site d => ℂ) 2 x).comp
    (ContinuousLinearMap.apply ℂ (StateSpace d) (source d))
  change Measurable (fun ω => ev (Polynomial.aeval (hamiltonian l ω) p))
  simp_rw [Polynomial.aeval_eq_sum_range,map_sum]
  apply Finset.measurable_fun_sum
  intro j _
  exact (pow_meas l (source d) j x).const_smul (p.coeff j)

theorem ref_mean {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    {l t ε : ℝ} (hl : 0 < l) (hs : l ≤ 1) (hε : 0 ≤ ε) (he : ε ≤ 1)
    {p : Polynomial ℂ} (hp : Fits p d g t ε)
    (h : 2*p.natDegree ≤ sideLength m/4) (i : Fin d) (v : ℝ) :
    |mean g l (axis i v m) t - ∫ ω, refScore p l i v ω ∂disorderLaw d| ≤ gapBound m p ε := by
  let F (b : Torus d m) := col g l t (axis i v m) b
  let G := refScore p l i v
  let B := gapBound m p ε
  have hme (b) : Measurable (F b) :=
    ((col_cont hg hl hs (axis i v m) b).comp (continuous_const.prodMk continuous_id)).measurable
  have hi (b) : Integrable (F b) (torusLaw d m) :=
    ⟨(hme b).aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=2)
      (Eventually.of_forall (col_bound hg hb _ _ _ _))⟩
  have hc (b : Torus d m) :
      |(∫ ω, F b ω ∂torusLaw d m) - ∫ ω, G ω ∂disorderLaw d| ≤ B := by
    let f := fun ω => F b (draw b ω)
    have h1 (ω) : ‖f ω - G ω‖ ≤ B := by
      obtain ⟨h2,h3⟩ := col_error hg hb hl hs hε he hp (axis i v m) b (draw b ω)
      rw [Real.norm_eq_abs]
      exact (abs_sub_le _ _ _).trans (add_le_add h2 (rounded l i v b ω h h3))
    have hf : Integrable f (disorderLaw d) :=
      ⟨((hme b).comp (draw_meas b)).aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=2)
        (Eventually.of_forall fun ω => col_bound hg hb _ _ _ _ _)⟩
    have hh : Integrable (fun ω => f ω - G ω) (disorderLaw d) :=
      ⟨(hf.aestronglyMeasurable.sub (ref_meas p l i v).aestronglyMeasurable),
        HasFiniteIntegral.of_bounded (Eventually.of_forall h1)⟩
    have hG : Integrable G (disorderLaw d) := by simpa [Pi.sub_def] using hf.sub hh
    rw [← draw_law b,integral_map (draw_meas b).aemeasurable (hme b).aestronglyMeasurable,
      ← integral_sub hf hG,← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (Eventually.of_forall h1)).trans (by simp)
  have hn : 0 < (Fintype.card (Torus d m):ℝ) := by exact_mod_cast Fintype.card_pos
  unfold mean
  simp_rw [columns]
  rw [integral_div, integral_finsetSum _ (fun b _ => hi b),div_sub' hn.ne',abs_div,
    abs_of_pos hn,div_le_iff₀ hn]
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => hc b)
    (s:=Finset.univ))
  rw [Finset.sum_sub_distrib] at hh
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  rw [mul_comm (gapBound _ _ _)]
  exact hh
end IV.Time.Limit
