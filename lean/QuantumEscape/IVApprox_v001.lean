-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVInstances_v001
public import QuantumEscape.IVRange_v001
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

def band (d : ℕ) := Set.Icc (-(2*(d:ℝ)+1)) (2*d+1)

theorem spec_mem {l : ℝ} (hl : 0 < l) (hs : l ≤ 1) (ω : Configuration d) :
    spectrum ℝ (hamiltonian l ω) ⊆ band d := by
  intro x hx
  have h := (spectrum.norm_le_norm_of_mem hx).trans (norm_hamiltonian_le l ω)
  rw [Real.norm_eq_abs,abs_of_pos hl] at h
  exact abs_le.mp (h.trans (by linarith))

theorem approx (d : ℕ) {g : ℝ → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Polynomial ℝ, ∀ l, 0 < l → l ≤ 1 → ∀ ω : Configuration d,
    ‖cfc g (hamiltonian l ω) - Polynomial.aeval (hamiltonian l ω) q‖ ≤ ε := by
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-(2*(d:ℝ)+1)) (2*d+1)
    g hg.continuousOn ε hε
  refine ⟨q,?_⟩
  intro l hl hs ω
  rw [← cfc_polynomial q _ (hamiltonian_isSelfAdjoint l ω),
    ← cfc_sub g q.eval _ hg.continuousOn q.continuous.continuousOn]
  apply norm_cfc_le hε.le
  intro x hx
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact (hq x (spec_mem hl hs ω hx)).le

theorem gap {n : ℕ} {a b s : ℝ} (hs : 0 < s) (hab : a < b)
    (hn : (n:ℝ) ≤ a/2*s) {x y : Site d}
    (hx : x ∈ shell coord (a*s) (b*s)) (hxy : close n x y) :
    y ∈ shell coord (a/2*s) (2*b*s) := by
  obtain ⟨⟨i,hi⟩,hu⟩ := hx
  have hz (j) := (abs_abs_sub_abs_le_abs_sub (coord j x) (coord j y)).trans (hxy j)
  constructor
  · exact ⟨i,by linarith only [hi,hn,(abs_le.mp (hz i)).2]⟩
  · intro j
    linarith only [hu j,hn,(abs_le.mp (hz j)).1,mul_lt_mul_of_pos_right hab hs,
      Nat.cast_nonneg (α:=ℝ) n]

theorem off_shell {a b s ε : ℝ} (hs : 0 < s) (hab : a < b) (l : ℝ) (ω : Configuration d)
    (q : Polynomial ℝ) (hn : (q.natDegree:ℝ) ≤ a/2*s)
    (G : Op d) (he : ‖G - Polynomial.aeval (hamiltonian l ω) q‖ ≤ ε)
    (v : StateSpace d) (hv : ‖v‖ ≤ 1) :
    ‖cut (shell coord (a*s) (b*s)) (G v)‖ ≤
      ‖G‖ * ‖cut (shell coord (a/2*s) (2*b*s)) v‖ + ε := by
  let S := shell (d:=d) coord (a*s) (b*s)
  let U := shell (d:=d) coord (a/2*s) (2*b*s)
  let w := cut U v
  let Q := Polynomial.aeval (hamiltonian l ω) q
  have h₁ : ‖v-w‖ ≤ 1 := by
    refine le_trans (lp.norm_mono (y:=v) (by norm_num) ?_) hv
    intro x
    by_cases hx : x ∈ U
    · simp [w,cut_in U v x hx]
    · simp [w,cut_out U v x hx]
  have hid : cut S (G v) = cut S (G w + (G-Q) (v-w)) := by
    apply lp.ext
    funext x
    by_cases hx : x ∈ S
    · rw [cut_in _ _ _ hx,cut_in _ _ _ hx]
      have hq : Q v x = Q w x := poly_local l ω q x v w fun y hy =>
        (cut_in U v y (gap hs hab hn hx hy)).symm
      change G v x = G w x + ((G-Q) (v-w)) x
      rw [map_sub]
      change G v x = G w x + ((G v x - Q v x) - (G w x - Q w x))
      rw [hq]
      abel
    · rw [cut_out _ _ _ hx,cut_out _ _ _ hx]
  rw [hid]
  refine (cut_bound _ _).trans ((norm_add_le _ _).trans (add_le_add (G.le_opNorm w) ?_))
  exact ((G-Q).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) h₁).trans he)

end IV.Time

