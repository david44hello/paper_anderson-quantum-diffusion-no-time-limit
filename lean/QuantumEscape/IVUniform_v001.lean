-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVSymbol_v001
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
/-- Only the actual finite matrix time averages enter. -/
def FiniteAbel (d : ℕ) (g : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ l : ℝ, 0 < l → l < δ → ∀ m : ℕ, 4*n0 l ≤ m → ∀ k : Torus d m,
    c * response l k - ε ≤ average (mean g l k) (clock l m) ∧
    average (mean g l k) (clock l m) ≤ C * response l k + ε

theorem infinite_abel {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    (h : FiniteAbel d g) : Abel (packet d g) := by
  obtain ⟨c,C,hc,hC,h⟩ := h
  refine ⟨c,C,hc,hC,?_⟩
  intro ε hε
  let r := ε/(c+C+2)
  have hr : 0 < r := by unfold r;positivity
  have he : (c+C+2)*r = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨δ,hδ,hf⟩ := h r hr
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((moving d hg hb hr).and (grid d hr))
  refine ⟨min δ (1/4^M),by positivity,?_⟩
  intro l hl hlt m hm i v
  obtain ⟨ha,hs⟩ := small hl (lt_min_iff.mp hlt).2
  obtain ⟨h₁,h₂⟩ := hM m (by omega)
  obtain ⟨hu,hv⟩ := abs_lt.mp (h₁ l hl hs i v)
  obtain ⟨hh,hj⟩ := abs_le.mp (h₂ l hl hs hm i v)
  obtain ⟨hp,hq⟩ := hf l hl (lt_min_iff.mp hlt).1 m hm (axis i v m)
  constructor
  · nlinarith only [he,hp,hv,mul_le_mul_of_nonneg_left hh hc.le,mul_pos hC hr]
  · nlinarith only [he,hq,hu,mul_le_mul_of_nonneg_left hj hC.le,mul_pos hc hr]

/- The shell argument of IVFiltered_v001 with its Abel input factored out. -/
variable {d : ℕ} {P : Packet d}

theorem at_abel (hd : 3 ≤ d)
    (hk : Abel P) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hs : ∀ l, 0 < l → l < δ₀ → (∀ t, IsProbabilityMeasure (P l t)) ∧ SpectralLimit P l) :
    ShellConclusion P := by
  obtain ⟨c,C,hc,hC,h⟩ := hk
  obtain ⟨j,a,B,ε,ha,hab,hB,hε,ha2,hj,he',hB'⟩ := constants d hc hC
  let p := c/(288*((4:ℝ)^j)^2)
  have hp : 0 < p := by unfold p;positivity
  obtain ⟨δ,hδ,H⟩ := h ε hε
  refine ⟨a,2*B,p/8,min 1 (min δ₀ δ),ha,hab,by positivity,by positivity,?_⟩
  intro l hl hlt t ht
  obtain ⟨hsmall,hlt'⟩ := lt_min_iff.mp hlt
  obtain ⟨hprob,hsp⟩ := hs l hl (lt_min_iff.mp hlt').1
  have hA := H l hl (lt_min_iff.mp hlt').2
  have htt : 0 < t := lt_of_lt_of_le (by positivity) ht
  obtain ⟨m,hm,h₁,h₂⟩ := bracket hl hsmall.le ht
  let i : Fin d := ⟨0,by omega⟩
  let k := seed l (m+j)
  have hd₁ : p ≤ D P l i k t := by
    obtain ⟨hb,hu⟩ := ratios hl hsmall.le m j
    exact late hc htt h₁ h₂ (by positivity) hj he'
      ((hA m hm i k).2.trans (by gcongr))
      (le_trans (by gcongr) (hA (m+j) (by omega) i k).1)
      (read l hsp i k hl htt h₁ j)
  have ha₁ : (k*(a*scale l t))^2 ≤ p := by
    rw [show k*(a*scale l t) = a*(seed l (m+j)*scale l t) by unfold k;ring,mul_pow]
    exact (mul_le_of_le_one_right (sq_nonneg a) (seed_bound hl htt h₁ j)).trans ha2
  have hx (i : Fin d) : Measurable (coord i) := measurable_of_countable _
  have hscale : 0 < scale l t := by unfold scale; positivity
  rw [mul_assoc (2:ℝ)]
  refine extract (P l t) coord hx i (by positivity) ha₁ hd₁ ?_ hB'
  intro u v hv hv'
  have htst := (read l hsp u v hl htt h₁ j).1
  have h₃ := small_ratio hl htt hB h₂ hv hv'
  exact htst.trans (mul_le_mul_of_nonneg_left
    ((hA m hm u v).2.trans (add_le_add_left (mul_le_mul_of_nonneg_left h₃ hC.le) _))
    (by norm_num))

theorem of_finite (hd : 3 ≤ d) {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (hb : ∀ x, |g x| ≤ 1) (h : FiniteAbel d g) : TheoremIV d := by
  apply euclidean_result hd
  apply remove_filter hg hb
  apply at_abel hd (infinite_abel hg hb h) zero_lt_one
  exact fun _ hl hs => ⟨packet_probability hg hb hl hs.le,spectral_limit hg hn hb hl hs.le⟩

end IV.Time.Limit
