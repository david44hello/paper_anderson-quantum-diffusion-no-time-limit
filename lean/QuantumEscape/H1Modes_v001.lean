-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Mask_v001
@[expose] public section
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace IV
variable {d m : ℕ}

theorem physical_scale [AndersonAC.S78.Ratio] {l : ℝ} (hl : 0 < l) (hm : n0 l + 1 ≤ m) :
    stageScale (u l) (n0 l) m = l^2/3 + eta l m ∧
    0 < eta l m ∧ eta l m ≤ l^2/3 := by
  have h : u l / 4^(n0 l) = l^2/3 := by unfold u;field_simp
  refine ⟨by rw [stageScale,h];rfl,eta_pos hl m,?_⟩
  have hu : 0 < u l := by unfold u; positivity
  have hterm := kappa_term_le_next hu hm
  rw [h] at hterm
  have hl2 : 0 < l^2/3 := by positivity
  exact hterm.trans (by linarith)

theorem denominators {a l t : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (ht : 0 < t) (hs : t ≤ l^2/3) :
    a / (a + l^2 * t) ≤ a / (a + (l^2/3+t) * t) ∧
    a / (a + (l^2/3+t) * t) ≤ 3 * (a / (a + l^2 * t)) := by
  constructor
  · exact div_le_div_of_nonneg_left ha (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) ht.le) _)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [sq_nonneg a, mul_nonneg ha (sq_nonneg t)]

theorem mode_bounds [AndersonAC.S78.Ratio] {F : Factors} (hF : 0 < F.lo ∧ 0 < F.hi)
    (A : Finset (Torus d m)) (D : (Torus d m → ℝ) → ℝ) {l : ℝ}
    (hl : 0 < l) (ht : 0 < eta l m) (hs : eta l m ≤ l^2/3) (hm : 0 < m)
    (hd : ∀ f,
      F.hi⁻¹ * spatialEnergy (nnGraph d m) A ((l^2/3+eta l m)*eta l m) f ≤ D f ∧
      D f ≤ F.lo⁻¹ * spatialEnergy (nnGraph d m) A ((l^2/3+eta l m)*eta l m) f)
    (k : Torus d m) :
    let N := (Fintype.card (Torus d m) : ℝ)
    F.hi⁻¹ * (N * response l k - 4 * (Aᶜ.card : ℝ)) ≤ complexify D (wave k) ∧
    complexify D (wave k) ≤ F.lo⁻¹ * (3 * N * response l k) := by
  let N := (Fintype.card (Torus d m) : ℝ)
  have hn : 0 ≤ N := by unfold N; positivity
  obtain ⟨ha,hb⟩ := maskBound d m hm ((l^2/3+eta l m)*eta l m) (by positivity) A k
  have h0 : 0 ≤ ell k := symbol_pos (d := d) (L := OAI.Anderson.sideLength m) k
  obtain ⟨hs₁,hs₂⟩ := denominators h0 hl ht hs
  obtain ⟨hr₁,hr₂⟩ := hd (fun x => (wave k x).re)
  obtain ⟨hi₁,hi₂⟩ := hd (fun x => (wave k x).im)
  have hlw := add_le_add hr₁ hi₁
  have hup := add_le_add hr₂ hi₂
  rw [← mul_add] at hlw hup
  constructor
  · refine le_trans ?_ hlw
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hF.2.le)
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hs₁ hn) _).trans ha
  · refine hup.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hF.1.le))
    refine hb.trans ((mul_le_mul_of_nonneg_left hs₂ hn).trans ?_)
    exact (mul_left_comm _ _ _).le.trans (mul_assoc _ _ _).symm.le

theorem Trace.modes [AndersonAC.S78.Ratio] {R : Trace d m} {F : Factors} {l : ℝ}
    (hl : 0 < l) (hm : n0 l + 1 ≤ m)
    (h₁ : R.P.n₀ = n0 l) (h₂ : R.P.u = u l) (ha : R.Analytic F) :
    R.Modes l F := by
  obtain ⟨hs,ht,hsm⟩ := physical_scale hl hm
  refine ⟨by rw [h₁,h₂]; exact hs,ht,hsm,?_⟩
  filter_upwards [ha.1] with ω hexc
  intro hgood
  have h := ((ha.2 ω hexc).2 hgood).2.1
  obtain ⟨_,_,_,hr,_,_,_,_,hd⟩ := h
  rw [← hr, h₁,h₂,hs,show AndersonAC.S78.dampHeight m (u l) = eta l m from rfl] at hd
  exact mode_bounds (frame_pos F).2.2 _ _ hl ht hsm (by omega) hd

end IV
