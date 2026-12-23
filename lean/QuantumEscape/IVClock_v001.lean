-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVShell_v001
public import QuantumEscape.UnitRatio_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time

def clock (l : ℝ) (m : ℕ) := 1 / (2 * eta l m)
def scale (l t : ℝ) := Real.sqrt t / l
def seed (l : ℝ) (m : ℕ) := l * Real.sqrt (eta l m)
def symbol (v : ℝ) := 2 * (1 - Real.cos v)
def ratio (l : ℝ) (m : ℕ) (v : ℝ) := symbol v / (symbol v + l^2 * eta l m)

theorem clock_eq {l : ℝ} (hl : 0 < l) (m : ℕ) :
    clock l m = 4^m / (2 * u l) := by
  have hu : 0 < u l := by unfold u;positivity
  unfold clock
  rw [eta_unit]
  field_simp

theorem shift {l : ℝ} (hl : 0 < l) (m j : ℕ) :
    clock l (m+j) = 4^j * clock l m := by
  rw [clock_eq hl,clock_eq hl,pow_add]
  ring

theorem start_bound {l : ℝ} (hl : 0 < l) (hs : l ≤ 1) :
    clock l (4*n0 l) ≤ 41/l^8 := by
  have hu : 0 < u l := by unfold u;positivity
  have he : clock l (4*n0 l) = 81/2 * (u l)^3/l^8 := by
    rw [clock_eq hl,Nat.mul_comm 4, pow_mul]
    unfold u
    field_simp
    ring
  rw [he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [pow_le_one₀ hu.le (u_range hl hs).2 (n:=3)]

theorem bracket {l t : ℝ} (hl : 0 < l) (hs : l ≤ 1) (ht : 41/l^8 ≤ t) :
    ∃ m : ℕ, 4*n0 l ≤ m ∧ t ≤ clock l m ∧ clock l m < 4*t := by
  have htt : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hu : 0 < u l := by unfold u;positivity
  have he : ∃ m : ℕ, 4*n0 l ≤ m ∧ t ≤ clock l m := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (t*(2*u l)) (by norm_num : (1:ℝ) < 4)
    refine ⟨max i (4*n0 l), le_max_right _ _,?_⟩
    rw [clock_eq hl,le_div_iff₀ (by positivity)]
    exact hi.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  let m := Nat.find he
  obtain ⟨hm,hc⟩ := Nat.find_spec he
  refine ⟨m,hm,hc,?_⟩
  by_cases hm' : m = 4*n0 l
  · rw [hm']
    exact ((start_bound hl hs).trans ht).trans_lt (by linarith)
  have hd : clock l (m-1) < t := by
    by_contra! h
    exact Nat.find_min he (m:=m-1) (by change m-1 < m; change 4*n0 l ≤ m at hm;omega)
      ⟨by change 4*n0 l ≤ m at hm;omega,h⟩
  conv_lhs => rw [show m = (m-1)+1 by change 4*n0 l ≤ m at hm;omega, shift hl,pow_one]
  linarith

end IV.Time
