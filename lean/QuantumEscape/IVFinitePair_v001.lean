-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVPairSum_v001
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
open IV.Compression AndersonAC.S9
variable {n : Type} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
def cost (g : ℝ → ℝ) (t x y : ℝ) := (g x-g y)^2 + 2*g x*g y*loss t (x-y)
theorem time_joint (hH : H.IsHermitian) (f : n → ℂ) (g : ℝ → ℝ) (t : ℝ) :
    matrixD H hH g f t = joint hH f (cost g t) := by
  rw [matrixD,filteredMatrix,conjugate_hs]
  simp only [Finset.mul_sum,joint,factors,cost,amp_diff,mul_assoc]

theorem time_int (g : ℝ → ℝ) (T x y : ℝ) :
    Integrable (fun s => Real.exp (-s)*cost g (T*s) x y) posTime ∧
    (∫ s, Real.exp (-s)*cost g (T*s) x y ∂posTime) =
      (g x-g y)^2 + 2*g x*g y*h (T*(x-y)) := by
  have h1 := (integrableOn_exp_neg_Ioi 0).mul_const ((g x-g y)^2)
  have hl : Measurable (fun s => loss s (x-y)) := by unfold loss;fun_prop
  have hb (s) : ‖loss s (x-y)‖ ≤ 2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (loss_range _ _).1]
    exact (loss_range _ _).2
  have h2 := (integrable_avg hl hb T).const_mul (2*g x*g y)
  have he (s) : Real.exp (-s)*cost g (T*s) x y =
      Real.exp (-s)*(g x-g y)^2 + (2*g x*g y)*(Real.exp (-s)*loss (T*s) (x-y)) := by
    unfold cost;ring
  simp_rw [he]
  refine ⟨h1.add h2,?_⟩
  rw [integral_add h1 h2,integral_mul_const,integral_const_mul]
  change (∫ s in Set.Ioi (0:ℝ), Real.exp (-s))*_ + _*average (fun t => loss t (x-y)) T = _
  rw [mass,transform,one_mul]

theorem avg_joint (hH : H.IsHermitian) (f : n → ℂ) (g : ℝ → ℝ) (η : ℝ) :
    average (matrixD H hH g f) (1/(2*η)) = joint hH f (pair g η) := by
  let T := 1/(2*η)
  let F := fun s x y => Real.exp (-s)*cost g (T*s) x y
  have he (s) : Real.exp (-s)*matrixD H hH g f (T*s) = joint hH f (F s) := by
    rw [time_joint]
    simp only [joint,Finset.mul_sum,F]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  change (∫ s, Real.exp (-s)*matrixD H hH g f (T*s) ∂posTime) = _
  simp_rw [he]
  rw [joint_int hH f F (fun x y => (time_int g T x y).1)]
  exact congrArg (joint hH f) (funext fun x => funext fun y => (time_int g T x y).2)

theorem energy_joint (hH : H.IsHermitian) (f : n → ℂ) {η : ℝ} (hη : 0 < η) (a r : ℝ) :
    (∫ E in seg a r, J η f (matrixResolvent H E η)) = joint hH f (ik a r η) := by
  simp_rw [resolvent_joint hH f _ hη]
  exact joint_int hH f (fun E x y => ker η x y E)
    (μ:=volume.restrict (seg a r)) (fun x y => (ker_cont hη x y).integrableOn_Icc)

theorem finite_pair [Nonempty n] (hH : H.IsHermitian) {f : n → ℂ} (hf : ∀ i, ‖f i‖ = 1)
    {η r : ℝ} (hη : 0 < η) (hs : η ≤ r) (a : ℝ) :
    let Z := average (matrixD H hH (tent a r) f) (1/(2*η))
    (∫ E in seg a r, J η f (matrixResolvent H E η)) ≤ 4*Real.pi*Z + 4*η/r ∧
    Z ≤ 28 * ∫ E in seg a (4*r), J η f (matrixResolvent H E η) := by
  dsimp only
  rw [avg_joint,energy_joint hH f hη,energy_joint hH f hη]
  constructor
  · refine (joint_le hH hf (near_inner hη (hη.trans_le hs) a)).trans ?_
    apply le_of_eq;ring
  · simpa using joint_le hH hf (P:=pair (tent a r) η) (Q:=ik a (4*r) η) (c:=28) (b:=0)
      (fun x y => by simpa using near_outer hη hs a x y)
end IV.Time.Limit
