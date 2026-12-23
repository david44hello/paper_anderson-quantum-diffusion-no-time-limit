-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVInstances_v001
public import QuantumEscape.IVPacket_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time
open OAI.Anderson
variable {d : ℕ}

theorem transfer {a b l t ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hl : 0 < l) (hs : l ≤ 1) (ht : 0 < t) (hε : 0 < ε)
    {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    (q : Polynomial ℝ) (hn : (q.natDegree:ℝ) ≤ a/2*scale l t)
    (he : ∀ ω : Configuration d,
      ‖cfc g (hamiltonian l ω) - Polynomial.aeval (hamiltonian l ω) q‖ ≤ ε) :
    (packet d g l t).real (shell coord (a*scale l t) (b*scale l t)) ≤
    2 * physical (d:=d) l t (shell coord (a/2*scale l t) (2*b*scale l t)) + 2*ε^2 := by
  let S := shell (d:=d) coord (a*scale l t) (b*scale l t)
  let U := shell (d:=d) coord (a/2*scale l t) (2*b*scale l t)
  have hz : 0 < scale l t := by unfold scale;positivity
  have h0 : 0 ∉ S := by
    rintro ⟨⟨i,hi⟩,_⟩
    simp [coord] at hi
    exact (not_lt.mpr (mul_pos ha hz).le) hi
  let f := fun ω : Configuration d => 2 * ‖cut U (psi l t ω)‖^2 + 2*ε^2
  have hi := physical_int l t U
  have hF : Integrable f (disorderLaw d) := (hi.const_mul 2).add (integrable_const _)
  have hnn : ∀ ω, 0 ≤ f ω := by intro ω;unfold f;positivity
  have hu : (packet d g l t) S ≤ ENNReal.ofReal (∫ ω, f ω ∂disorderLaw d) := by
    rw [packet,hold_same _ h0,cloud_mass _ (packet_meas hg hl hs t),
      ofReal_integral_eq_lintegral_ofReal hF (Eventually.of_forall hnn)]
    apply lintegral_mono
    intro ω
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖cut S (wavepacket g l t ω)‖ ≤ ‖cut U (psi l t ω)‖ + ε :=
      (off_shell hz hab l ω q hn _ (he ω) _ (psi_bound l t ω)).trans
        (add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) (cfc_bound hb l ω)) _)
    unfold f
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h1 2,sq_nonneg (‖cut U (psi l t ω)‖-ε)]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (integral_nonneg hnn)] at hh
  unfold f at hh
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at hh
  simp_rw [cut_sq] at hh
  exact hh

theorem large_scale {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l, 0 < l → l < δ → ∀ t, 41/l^8 ≤ t → (n:ℝ) ≤ a/2*scale l t := by
  refine ⟨min 1 (a/(2*(n+1:ℝ))),by positivity,?_⟩
  intro l hl hlt t ht
  obtain ⟨hs,hu⟩ := lt_min_iff.mp hlt
  have ht' : 1 ≤ t := le_trans ((le_div_iff₀ (by positivity)).mpr
    (by linarith [pow_le_one₀ hl.le hs.le (n:=8)])) ht
  have hsq : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht'
  unfold scale
  rw [← mul_div_assoc,le_div_iff₀ hl]
  nlinarith only [(lt_div_iff₀ (by positivity : 0 < 2*((n:ℝ)+1))).mp hu,
    mul_le_mul_of_nonneg_left hsq ha.le,hl]

end IV.Time

