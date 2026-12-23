-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVLawPair_v001
public import QuantumEscape.UnitRatio_v001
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
theorem en_bounds {l a r z Z : ℝ} (hl : 0 < l) (k : Torus d m) (hr : 0 < r)
    (h : ∀ E ∈ seg a r, z ≤ JG l E k ∧ JG l E k ≤ Z) :
    2*r*z ≤ energy l k a r ∧ energy l k a r ≤ 2*r*Z := by
  have hi := (energy_int hl k a r).1
  have hh (x : ℝ) : IntegrableOn (fun _ : ℝ => x) (seg a r) volume :=
    integrableOn_const (by simp [seg])
  have h1 := setIntegral_mono_on (hh z) hi measurableSet_Icc (fun E hE => (h E hE).1)
  have h2 := setIntegral_mono_on hi (hh Z) measurableSet_Icc (fun E hE => (h E hE).2)
  rw [setIntegral_const,width hr,smul_eq_mul] at h1 h2
  exact ⟨h1,h2⟩

theorem high_scale {z : ℝ} (hz : 0 < z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l, 0 < l → l < δ → ∀ m, 4*n0 l ≤ m →
      l ≤ 1 ∧ eta l m ≤ z := by
  obtain ⟨N,hN⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)).eventually
    (eventually_ge_atTop (1/z)) |>.exists
  refine ⟨1/4^N,by positivity,?_⟩
  intro l hl hs m hm
  obtain ⟨ha,hb⟩ := small hl hs
  refine ⟨hb,?_⟩
  have hk : 1/z ≤ (4:ℝ)^m := hN.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [eta_unit,div_le_iff₀ (by positivity),mul_comm]
  exact (u_range hl hb).2.trans ((div_le_iff₀ hz).mp hk)

theorem room (d : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ a r : ℝ, 0 < r ∧ seg a (4*r) ⊆ window d e := by
  suffices ∀ x y : ℝ, x < y → ∃ a r : ℝ, 0 < r ∧ seg a (4*r) ⊆ Set.Ioo x y by
    unfold window
    split <;> apply this <;> linarith
  intro x y h
  refine ⟨(x+y)/2,(y-x)/16,by linarith,?_⟩
  intro E hE
  obtain ⟨h1,h2⟩ := hE
  constructor <;> linarith

theorem finite_abel (hd : 3 ≤ d) {e a r : ℝ} (he : e ∈ Set.Ioo (0:ℝ) (1/100)) (hr : 0 < r)
    (hw : seg a (4*r) ⊆ window d e) : FiniteAbel d (tent a r) := by
  obtain ⟨c,C,hc,hC,h⟩ := IV.exact_JG d hd e he
  refine ⟨(2*r*c)/(4*Real.pi),224*r*C,by positivity,by positivity,?_⟩
  intro ε hε
  let z := ε/(2*r+4/r+224*r)
  have hz : 0 < z := by unfold z;positivity
  have heq : (2*r+4/r+224*r)*z = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨δ,hδ,hj⟩ := h z hz
  obtain ⟨b,hb,hh⟩ := high_scale (lt_min hr hz)
  refine ⟨min δ b,lt_min hδ hb,?_⟩
  intro l hl hs m hm k
  obtain ⟨h1,h2⟩ := hh l hl (lt_min_iff.mp hs).2 m hm
  obtain ⟨herr,hz'⟩ := le_min_iff.mp h2
  have hJ (E : ℝ) (hE : E ∈ seg a (4*r)) :=
    (hj l hl (lt_min_iff.mp hs).1 E (hw hE) m hm k).2
  have hi := (en_bounds hl k hr (a:=a) (fun E hE =>
    hJ E (seg_mem.mpr ((seg_mem.mp hE).trans (by linarith))))).1
  have ho := (en_bounds hl k (show 0 < 4*r by positivity) hJ).2
  obtain ⟨ha,hb'⟩ := law_pair hl h1 k herr a
  have hz0 : 0 ≤ 4/r*z := by positivity
  have hz1 : 0 ≤ 2*r*z := by positivity
  have hz2 : 0 ≤ 224*r*z := by positivity
  constructor
  · rw [div_mul_eq_mul_div,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    have hη : 4*eta l m/r ≤ 4/r*z := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hr.le
    nlinarith only [hi,ha,hη,hz2,heq,mul_le_mul_of_nonneg_right
      (show 1 ≤ 4*Real.pi by linarith [Real.pi_gt_three]) hε.le]
  · nlinarith only [ho,hb',heq,hz1,hz0]
end IV.Time.Limit
