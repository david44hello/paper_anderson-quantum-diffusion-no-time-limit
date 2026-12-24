-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVJGTarget_v001
public import QuantumEscape.UnitRatio_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
/- Adapted from Yao Xu's AndersonAC.AgentS78.Construction at 27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace IV.Trace
variable {d m : ℕ} (R : Trace d m)

open AndersonAC.S9 AndersonAC.SolS9 IV.Compression

theorem good {b : Factors} {l : ℝ} (hl : 0 < l) (hn : R.P.n₀ = n0 l)
    (hu : R.P.u = u l) (ha : R.Analytic b) (hmo : R.Modes l b) (hph : R.Physical l)
    (k : Torus d m) : ∀ᵐ ω ∂R.μ, ω ∈ completed R.P R.E R.ρ →
    low b * response l k - penalty b * R.total l (eta l m) ω ≤ readout l R.E (eta l m) k (trueConfig ω) ∧
    readout l R.E (eta l m) k (trueConfig ω) ≤ high b * response l k + penalty b * R.total l (eta l m) ω := by
  classical
  filter_upwards [ha.1,hmo.2.2.2,hph] with ω hx hmo' hph'
  intro hs
  obtain ⟨hsb,hlast,_,hreal⟩ := (ha.2 ω hx).2 hs
  obtain ⟨_,_,hmask,hr,hdamp,_⟩ := hlast
  let z := R.outcome ω
  let A := z.endpoint.active
  let H := OAI.Anderson.periodicHamiltonian l (trueConfig ω)
  let B := H - (R.E:ℂ) • 1
  let t := eta l m
  let G := matrixResolvent H R.E t
  let GP := F t (mask A * B⁻¹ * mask A)
  let N := (Fintype.card (Torus d m):ℝ)
  let M := (Aᶜ.card:ℝ)
  let v := ∑ i ∈ Aᶜ, R.weight l t i ω
  have hc : OAI.Anderson.scaleCoupling R.P.n₀ R.P.u = l := by rw [hn,hu]; exact coupling hl
  have ht : dampHeight m R.P.u = eta l m := by rw [hu];rfl
  rw [ht,← hr] at hdamp
  unfold TrueSchurIdentity trueShifted at hreal
  rw [hc] at hreal
  have hall : ∀ U : Finset (Torus d m), IsUnit (compress U
      (trueShifted R.P.n₀ R.P.u R.E (trueConfig ω))) := by
    by_contra h
    exact hx h
  unfold trueShifted at hall
  rw [hc] at hall
  have hb : B.IsHermitian :=
    (periodicHamiltonian_isHermitian_proof d m l _).sub (by simp [Matrix.IsHermitian])
  have hz : ∀ i ∈ z.endpoint.active, b.p ≤ (z.r i).im ∧ (z.r i).im ≤ b.P ∧ ‖z.r i‖ ≤ b.P := by
    intro i hi
    unfold z
    rw [hr]
    exact (hsb.1.1 i (by rw [← hmask]; exact hi)).2
  have hp := eta_pos hl m
  have hD := bridge b z.endpoint z.r (wave k) B hp hb hph'.1 (hall Aᶜ) hreal hdamp hz
  have hw := hmo' hs k
  have hG : G = (B - (t * Complex.I) • 1)⁻¹ := by
    unfold G matrixResolvent B
    rw [add_smul,← sub_sub]
  have hdif : J t (wave k) (G-GP) ≤ 4*v / N := by
    have h := (hph'.2 A).2 k
    change J t (wave k) ((B - (t*Complex.I) • 1)⁻¹-GP) ≤
      4 * (∑ i ∈ Aᶜ, ((B - (t*Complex.I) • 1)⁻¹ i i).im) / N at h
    rw [← hG] at h
    exact h
  have hspl := J_split hp (wave k) G GP
  have hN : 0 < N := by unfold N; exact_mod_cast Fintype.card_pos
  have hv : 0 ≤ v := Finset.sum_nonneg fun i _ =>
    scalarQ_nonneg _ (periodicHamiltonian_isHermitian_proof d m _ _) _ _ hp _
  have hm : 0 ≤ M := Nat.cast_nonneg _
  have hloss : R.total l (eta l m) ω = (M+v)/N := by
    rw [total,Set.indicator_of_mem hs,omitted,Finset.sum_add_distrib,
      Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [hloss]
  refine sandwich b hN (div_nonneg (add_nonneg hm hv) hN.le) ?_ hw.1 hw.2 hD.1 hD.2 hspl.1 hspl.2 (hdif.trans ?_)
  · rw [mul_div_cancel₀ _ hN.ne']
    exact le_add_of_nonneg_right hv
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hN.le

end IV.Trace
