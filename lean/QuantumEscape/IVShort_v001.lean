-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVEuler_v001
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
open Polynomial
def steps (m : ℕ) := (4^m:ℕ)^4
def reach (m : ℕ) := 3 * steps m
def Fits (p : Polynomial ℂ) (d : ℕ) (g : ℝ → ℝ) (t ε : ℝ) :=
  ∀ x ∈ band d, ‖phase g t x - p.eval (x:ℂ)‖ ≤ ε

theorem combine {g : ℝ → ℝ} (hb : ∀ x, |g x| ≤ 1)
    {q : Polynomial ℝ} {ε t : ℝ} (hq : ∀ x ∈ band d, |q.eval x - g x| < ε/2)
    {n : ℕ} (hn : 0 < n)
    (hr : ∀ x ∈ band d, |-t*x| ≤ n ∧ 2*(-t*x)^2/n ≤ ε/2) :
    Fits (q.map (algebraMap ℝ ℂ)*iter t n) d g t ε := by
  intro x hx
  obtain ⟨h1,h2⟩ := hr x hx
  have hh : ‖(iter t n).eval (x:ℂ)‖ ≤ 1 := by
    rw [iter_value,norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    apply step_bound
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<n)]
    exact (div_le_one (by positivity)).mpr h1
  have he : (q.map (algebraMap ℝ ℂ)).eval (x:ℂ) = ((q.eval x:ℝ):ℂ) :=
    (eval_map _ _).trans (eval₂_at_apply _ _)
  rw [eval_mul,he,phase,amp]
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ ((g x:ℂ)*(iter t n).eval (x:ℂ)) _)
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm]
  linarith only [((mul_le_of_le_one_left (norm_nonneg _) (hb x)).trans
    ((iter_bound hn h1).trans h2)), (mul_le_of_le_one_right (abs_nonneg _) hh).trans (hq x hx).le]

theorem short (d : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
    (s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ l, 0 < l → l ≤ 1 →
      ∃ p : Polynomial ℂ, p.natDegree ≤ reach m ∧ Fits p d g (clock l m*s) ε := by
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-(2*(d:ℝ)+1)) (2*d+1)
    g hg.continuousOn (ε/2) (by positivity)
  let C := 2*|s| *(2*d+1)
  have ht : Tendsto (fun m : ℕ => (4:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop C),
    ht.eventually (eventually_ge_atTop (4*C^2/ε)),ht.eventually (eventually_ge_atTop (q.natDegree:ℝ))]
    with m hm hεm hq'
  intro l hl hs
  let K := (4:ℝ)^m
  have hk : 1 ≤ K := one_le_pow₀ (by norm_num)
  have h0 : 0 < K := by unfold K;positivity
  have he : (steps m:ℝ) = K^4 := by simp [steps,K]
  have hdeg : q.natDegree ≤ steps m := by
    have hh : (q.natDegree:ℝ) ≤ (steps m:ℝ) := by
      rw [he];exact hq'.trans (le_self_pow₀ hk (by decide))
    exact_mod_cast hh
  refine ⟨_,?_,combine hb hq (n:=steps m) (by unfold steps;positivity) ?_⟩
  · exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_map_le.trans hdeg)
      (iter_degree _ _)).trans (by unfold reach;omega))
  intro x hx
  have hclock : clock l m ≤ 2*K := by
    rw [clock_eq hl,div_le_iff₀ (by have := (u_range hl hs).1;linarith)]
    change K ≤ _
    nlinarith [(u_range hl hs).1]
  have hp : 0 < clock l m := by rw [clock_eq hl];unfold u;positivity
  have hx' : |x| ≤ 2*d+1 := abs_le.mpr hx
  have hb' : |-(clock l m*s)*x| ≤ K*C := by
    rw [abs_mul,abs_neg,abs_mul,abs_of_pos hp]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hclock (abs_nonneg _)) hx'
      (abs_nonneg _) (by positivity)).trans ?_
    unfold C; exact le_of_eq (by ring)
  rw [he]
  constructor
  · exact hb'.trans ((mul_le_mul_of_nonneg_left hm h0.le).trans (by
      change K*K ≤ K^4
      rw [← sq]; exact pow_le_pow_right₀ hk (by decide)))
  · rw [div_le_iff₀ (by positivity),← sq_abs]
    have hh : 4*C^2 ≤ ε*K := by rw [mul_comm ε];exact (div_le_iff₀ hε).mp hεm
    have hj : K^3 ≤ K^4 := pow_le_pow_right₀ hk (by decide)
    nlinarith only [pow_le_pow_left₀ (abs_nonneg _) hb' 2,
      mul_le_mul_of_nonneg_right hh (sq_nonneg K),mul_le_mul_of_nonneg_left hj hε.le]
end IV.Time.Limit
