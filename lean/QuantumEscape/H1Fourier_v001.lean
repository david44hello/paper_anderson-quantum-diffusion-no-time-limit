-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1Disk_v001
@[expose] public section
/- Character calculation with Yao Xu's Fourier normalisation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace IV
open AndersonAC.S3 AndersonAC.AgentS3

theorem mode_scalar (N a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hN : 0 < N) (z : ℂ) :
    N * (a / (a + b)) ≤
      N⁻¹ * ‖(N:ℂ) - z‖ ^ 2 + b⁻¹ * (N⁻¹ * (a * ‖z‖ ^ 2)) := by
  have h := abs_norm_sub_norm_le (N:ℂ) z
  rw [Complex.norm_real,Real.norm_of_nonneg hN.le] at h
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h'
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ N⁻¹)) _)
  have hp : 0 < a + b := by positivity
  field_simp
  nlinarith only [sq_nonneg ((a+b)*‖z‖ - b*N)]

variable {d L : ℕ} [NeZero L]
omit [NeZero L] in
theorem symbol_pos (k : Torus d L) : 0 ≤ laplacianSymbol (gridAngle k) := by
  unfold laplacianSymbol
  positivity

/-- One Fourier coefficient suffices for the full-space lower bound. -/
theorem full_lower (hL : 4 ≤ L) (b : ℝ) (hb : 0 < b) (k : Torus d L) (v : Torus d L → ℂ) :
    (Fintype.card (Torus d L) : ℝ) *
      (laplacianSymbol (gridAngle k) / (laplacianSymbol (gridAngle k) + b)) ≤
      normSq (fun x => character k x - v x) + b⁻¹ * gradientEnergy v := by
  let N := (Fintype.card (Torus d L) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have one (g : Torus d L → ℝ) (hg : ∀ q, 0 ≤ g q) : N⁻¹ * g k ≤ gridAvgReal g :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i _ => hg i) (Finset.mem_univ k))
      (inv_nonneg.mpr hn.le)
  rw [parseval,fourier_gradientEnergy hL]
  have ha := one (fun q => ‖AndersonAC.S3.fourier (fun x => character k x - v x) q‖ ^ 2)
    (fun _ => sq_nonneg _)
  rw [fourier_sub_local,show AndersonAC.S3.fourier (character k) k = (N:ℂ) by
    simp only [AndersonAC.S3.fourier,charUnit];simp [N]] at ha
  have hv := one (fun q => laplacianSymbol (gridAngle q) * ‖AndersonAC.S3.fourier v q‖ ^ 2)
      (fun q => mul_nonneg (symbol_pos q) (sq_nonneg _))
  exact (mode_scalar N _ b (symbol_pos k) hb hn _).trans
    (add_le_add ha (mul_le_mul_of_nonneg_left hv (by positivity)))

theorem wave_gradient (hL : 4 ≤ L) (k : Torus d L) :
    gradientEnergy (character k) =
      (Fintype.card (Torus d L) : ℝ) * laplacianSymbol (gridAngle k) := by
  have hh (x : Torus d L) (j : Fin d) :
      ‖character k (x + basisStep j) - character k x‖ ^ 2 =
      4 * Real.sin (gridAngle k j / 2) ^ 2 := by
    rw [charAddX,← mul_sub_one,norm_mul,character_norm_eq,one_mul,character_step_normSq hL]
  unfold gradientEnergy
  simp_rw [hh,← Finset.mul_sum]
  simp [laplacianSymbol]
  ring

/-- The trial function b/(ell+b) times the wave realises the exact unmasked cost. -/
theorem full_upper (hL : 4 ≤ L) (b : ℝ) (hb : 0 < b) (k : Torus d L) :
    ∃ v : Torus d L → ℂ, normSq (fun x => character k x - v x) + b⁻¹ * gradientEnergy v =
    (Fintype.card (Torus d L) : ℝ) *
      (laplacianSymbol (gridAngle k) / (laplacianSymbol (gridAngle k) + b)) := by
  let a := laplacianSymbol (gridAngle k)
  let r := b / (a+b)
  have hp : 0 < a+b := add_pos_of_nonneg_of_pos (symbol_pos _) hb
  refine ⟨(r:ℂ) • character k,?_⟩
  have h (x : Torus d L) :
      ‖character k x - ((r:ℂ) • character k) x‖ ^ 2 = (1-r)^2 := by
    rw [Pi.smul_apply,smul_eq_mul,← one_sub_mul,norm_mul,character_norm_eq,mul_one,
      ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [AndersonAC.S3H.gradientEnergy_smul,wave_gradient hL,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  unfold normSq
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change _ + _ * (_ * (_ * a)) = _ * (a / (a + b))
  unfold r
  field_simp
  ring
end IV
