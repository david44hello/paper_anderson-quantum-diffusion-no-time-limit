-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVLimits_v001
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

variable {d : ℕ} {n : Type} [Fintype n] [DecidableEq n]

theorem matrix_bound [Nonempty n] (H : Matrix n n ℂ) (hH : H.IsHermitian) {g : ℝ → ℝ}
    (hg : ∀ x, |g x| ≤ 1) (f : n → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) (t : ℝ) :
    |matrixD H hH g f t| ≤ 2 := by
  let N := (Fintype.card n:ℝ)
  have hn : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have hb : hs (filteredMatrix H hH g t) ≤ N := by
    rw [filteredMatrix,hs_unitary]
    have he (i : n) : ‖amp (g (hH.eigenvalues i)) (hH.eigenvalues i) t‖^2 ≤ 1 := by
      simp only [amp,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hg _)
    unfold hs
    simp only [Matrix.diagonal_apply, apply_ite norm, norm_zero,ite_pow,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simpa [N] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
  unfold matrixD
  rw [abs_of_nonneg (by unfold hs;positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left ((hcomm f hf _).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))) (by positivity : 0 ≤ 1/(2*N)))
  exact le_of_eq (by field_simp;ring)

theorem trace_bound {g : ℝ → ℝ} (hg : ∀ x, |g x| ≤ 1) (l : ℝ) (V : Sample d) (t : ℝ) :
    |traceD g l V t| ≤ 2 := by
  unfold traceD
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh (i : Fin V.n) (_ : i ∈ Finset.univ) :
      |V.a i * matrixD (OAI.Anderson.periodicHamiltonian l (V.ω i))
      (periodicHamiltonian_isHermitian_proof d V.m l _) g (wave V.k) t| ≤ V.a i * 2 := by
    rw [abs_mul,abs_of_nonneg (V.pos i)]
    exact mul_le_mul_of_nonneg_left (matrix_bound _ _ hg _ (fun x =>
      (AndersonAC.S3.character_norm_eq (d:=d) (L:=OAI.Anderson.sideLength V.m) V.k x).le) t) (V.pos i)
  refine (Finset.sum_le_sum hh).trans ?_
  rw [← Finset.sum_mul,V.mass,one_mul]

theorem measurable_trace {g : ℝ → ℝ} (hn : ∀ x, 0 ≤ g x) (l : ℝ) (V : Sample d) :
    Measurable (traceD g l V) := by
  obtain ⟨c,ν,_,hν,h⟩ := trace_rep hn l V
  rw [h]
  have hm : StronglyMeasurable (Function.uncurry loss) := by
    apply Continuous.stronglyMeasurable
    unfold Function.uncurry loss
    fun_prop
  exact measurable_const.add (hm.integral_prod_right (ν:=ν)).measurable

def Pointwise (d : ℕ) (g : ℝ → ℝ) (l : ℝ) : Prop :=
  ∀ (i : Fin d) (v : ℝ), ∃ V : ℕ → Sample d, ∀ s : ℝ, 0 < s →
    Tendsto (fun n => traceD g l (V n) s) atTop (𝓝 (D (packet d g) l i v s))

theorem common {g : ℝ → ℝ} (hn : ∀ x, 0 ≤ g x) (hg : ∀ x, |g x| ≤ 1) {l : ℝ}
    (h : Pointwise d g l) : TraceLimit d g l := by
  intro i v t T L ht hT hL
  obtain ⟨V,hV⟩ := h i v
  have hav (u : ℝ) (hu : 0 < u) :
      Tendsto (fun n => average (traceD g l (V n)) u) atTop (𝓝 (average (D (packet d g) l i v) u)) := by
    apply tendsto_integral_of_dominated_convergence (fun s => Real.exp (-s)*2)
    · intro n
      have hc := measurable_trace hn l (V n)
      apply Measurable.aestronglyMeasurable
      fun_prop
    · exact (integrableOn_exp_neg_Ioi 0).mul_const _
    · intro n
      filter_upwards [] with s
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (trace_bound hg _ _ _) (Real.exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (hV (u*s) (mul_pos hu hs)).const_mul _
  exact ⟨V,hV t ht,hav T (ht.trans_le hT),hav (L*T)
    (mul_pos (zero_lt_one.trans_le hL) (ht.trans_le hT))⟩

end Pairs
end IV.Time

