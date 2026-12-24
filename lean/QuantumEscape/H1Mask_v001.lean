-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Fourier_v001
public import AndersonAC.S78SpatialForm.SpatialForm
@[expose] public section
/- Separate the two real infima, without assuming a restricted minimiser. -/
open AndersonAC.AgentS78 AndersonAC.S78 AndersonAC.SolS78.SpatialForm
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace IV
variable {d m : ℕ}

def fit (A : Finset (Torus d m)) (b : ℝ) (f v : Torus d m → ℂ) :=
  (∑ x ∈ A, ‖f x - v x‖ ^ 2) + b⁻¹ *
    AndersonAC.S3.gradientEnergy (d := d) (L := OAI.Anderson.sideLength m) v

def ray (A : Finset (Torus d m)) (b : ℝ) (f v : Torus d m → ℝ) :=
  cost (nnGraph d m) A b (fun x => f x - v x) v

theorem fit_parts (hm : 0 < m) (A : Finset (Torus d m)) (b : ℝ) (f v : Torus d m → ℂ) :
    fit A b f v =
      ray A b (fun x => (f x).re) (fun x => (v x).re) +
      ray A b (fun x => (f x).im) (fun x => (v x).im) := by
  unfold fit ray cost
  rw [s3_gradient_split v,s3_gradient_cx hm,s3_gradient_cx hm]
  simp only [AndersonAC.S3H.norm_sq_eq_re_im,Complex.sub_re,Complex.sub_im,Finset.sum_add_distrib]
  ring

theorem ray_upper (A : Finset (Torus d m)) {b : ℝ} (hb : 0 < b) (f v : Torus d m → ℝ) :
    spatialEnergy (nnGraph d m) A b f ≤ ray A b f v :=
  csInf_le (candidates_bddBelow _ A b hb f) ⟨_,v,fun i _ => (sub_add_cancel (f i) (v i)).symm,rfl⟩

theorem ray_lower (A : Finset (Torus d m)) (b : ℝ) (f : Torus d m → ℝ) (t : ℝ)
    (h : ∀ v, t ≤ ray A b f v) : t ≤ spatialEnergy (nnGraph d m) A b f := by
  apply le_csInf (candidates_nonempty (nnGraph d m) A b f)
  rintro _ ⟨a,v,hv,rfl⟩
  have he : (∑ i ∈ A, (f i - v i) ^ 2) = ∑ i ∈ A, (a i)^2 :=
    Finset.sum_congr rfl (fun i hi => by rw [hv i hi,add_sub_cancel_right])
  have ht := h v
  unfold ray cost at ht
  rw [he] at ht
  exact ht

theorem fit_lower (hm : 0 < m) (A : Finset (Torus d m)) (b : ℝ) (f : Torus d m → ℂ) (t : ℝ)
    (h : ∀ v, t ≤ fit A b f v) :
    t ≤ complexify (spatialEnergy (nnGraph d m) A b) f := by
  unfold complexify
  apply sub_le_iff_le_add.mp
  apply ray_lower
  intro r
  apply sub_le_iff_le_add'.mpr
  apply sub_le_iff_le_add.mp
  apply ray_lower
  intro s
  apply sub_le_iff_le_add'.mpr
  have he := h (fun i => ⟨r i,s i⟩)
  rw [fit_parts hm] at he
  exact he

theorem maskBound : MaskBound := by
  intro d m hm b hb A k
  dsimp only
  have hL := sideLength_ge_four hm
  have hw (x : Torus d m) : ‖wave k x‖ ≤ 1 :=
    (AndersonAC.S3.character_norm_eq (L := OAI.Anderson.sideLength m) k x).le
  constructor
  · apply fit_lower hm
    intro v
    apply sub_le_iff_le_add.mpr
    have h := full_lower (d := d) hL b hb k (disk ∘ v)
    refine h.trans ?_
    have ht := mul_le_mul_of_nonneg_left (disk_energy (d := d) (L := OAI.Anderson.sideLength m) v)
      (inv_nonneg.mpr hb.le)
    refine (add_le_add (fill_mask (d := d) (L := OAI.Anderson.sideLength m) A (wave k) v hw) ht).trans ?_
    unfold fit
    exact (add_right_comm _ _ _).le
  · obtain ⟨v,hv⟩ := full_upper (d := d) hL b hb k
    refine le_trans (b := fit A b (wave k) v) ?_ ?_
    · rw [fit_parts hm]
      exact add_le_add (ray_upper A hb _ _) (ray_upper A hb _ _)
    · refine le_trans ?_ hv.le
      exact add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ A) (fun _ _ _ => sq_nonneg _)) _

end IV
