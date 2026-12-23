-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Walk.RowEvent
public import AndersonDiffusion.Walk.RowLattice
public import AndersonDiffusion.Proofs.RowAlignment

/-!
# The mean error of one row at one scale

On the torus the estimate for one good potential is integrated over the good event. On the lattice
the row is compared with the weighted column of the comparison between the lattice and the torus.
Both are steps in the proof of Proposition 3.4(2).
-/

@[expose] public section

namespace AndersonDiffusion.Walk

open MeasureTheory
open OAI.Anderson (Torus TorusConfiguration sideLength torusLaw)

variable {d : ℕ}

theorem DampedPoint.mono {L : ℕ} [NeZero L] {p P p' P' ε η E t₀ : ℝ} {r₀ : ℂ} {v : (Fin d → ZMod L) → ℝ}
    {A : Finset (Fin d → ZMod L)} {r : (Fin d → ZMod L) → ℂ} (h : DampedPoint p P ε η E t₀ r₀ v A r)
    (hp : p' ≤ p) (hP : P ≤ P') : DampedPoint p' P' ε η E t₀ r₀ v A r where
  unit := h.unit
  damping i hi := ⟨hp.trans (h.damping i hi).1, (h.damping i hi).2.1.trans hP, (h.damping i hi).2.2⟩
  diagonal := h.diagonal
  kernel := h.kernel
  form := h.form

/-- The mean error of the phase sum at the origin of the torus, from the output of the construction at one scale. -/
theorem torus_row_bound (d : ℕ) (p P : ℝ) (hp : 0 < p) (hP : p ≤ P) : ∃ C : ℝ, 0 < C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (m : ℕ) (g ε η E c : ℝ) (r₀ ζ : ℂ) (k : Torus d m) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (V : Ω → TorusConfiguration d m) (A : Ω → Finset (Torus d m)) (r : Ω → Torus d m → ℂ)
      (Good : Set Ω), 0 < ε → ε ≤ ε₀ → 0 < η → η ≤ 1 → p ≤ r₀.im → ‖r₀‖ ≤ P → p ≤ ζ.im → ‖ζ‖ ≤ P → ‖r₀ - ζ‖ ≤ ε →
      |c| ≤ 1 → |1 - mTau (η / (g ^ 2 / 3 + η)) (gridSymbol E (g ^ 2 / 3 + η) r₀ k).re - c| ≤ ε →
      r₀ = (∑ q : Fin d → ZMod (sideLength m), gridPropagator E (g ^ 2 / 3 + η) r₀ q) / (sideLength m : ℂ) ^ d →
      Measurable V → μ.map V = torusLaw d m → MeasurableSet Good → μ.real Goodᶜ ≤ ε * η →
      (∀ i, MeasurableSet {ω | ω ∈ Good ∧ i ∈ A ω}) →
      ∫ ω in Good, (((A ω)ᶜ.card : ℝ) + Fixed.lossSum (shiftedPotential g E (V ω)) (η * ζ.im) (A ω)) ∂μ ≤
        ε * (sideLength m : ℝ) ^ d →
      (∀ᵐ ω ∂μ, ω ∈ Good → DampedPoint p P ε η E (g ^ 2 / 3 + η) r₀ (shiftedPotential g E (V ω)) (A ω) (r ω)) →
      ∫ U, ‖phaseRow η (η * ζ) k (shiftedPotential g E U) 0 - (c : ℂ)‖ ∂torusLaw d m ≤
        C * (√(2 * ε) + 2 * ε) + ε + (1 / p ^ 2 + 1) * ε := by
  obtain ⟨C, hC, ε₀, hε₀, hpoint⟩ := point_row d p P hp hP
  refine ⟨C, hC, ε₀, hε₀, ?_⟩
  intro m g ε η E c r₀ ζ k Ω _ μ _ V A r Good hε hεε₀ hη hη1 hr hrP hζ hζP hrζ hc hmtau hfix hV hmap hG hbad hA hloss hgood
  have hζ0 : 0 < ζ.im := hp.trans_le hζ
  have ht : 0 < η * ζ.im := mul_pos hη hζ0
  have hw : 0 < ((η : ℂ) * ζ).im := by simpa using ht
  have hwim : ((η : ℂ) * ζ).im = η * ζ.im := by simp
  set N : ℝ := (sideLength m : ℝ) ^ d with hN
  have hN0 : 0 < N := by
    have : (0 : ℝ) < sideLength m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    positivity
  let F : TorusConfiguration d m → ℝ := fun U => N⁻¹ * ∑ x, ‖phaseRow η (η * ζ) k (shiftedPotential g E U) x - (c : ℂ)‖
  have hF : Measurable F := (Finset.measurable_sum _ fun x _ =>
    ((phaseRow_measurable g E η (η * ζ) k x).sub_const _).norm).const_mul _
  have hF0 (U) : 0 ≤ F U := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hcard : ((Finset.univ : Finset (Torus d m)).card : ℝ) = N := by
    rw [Finset.card_univ, OAI.Anderson.torus_card]
    push_cast
    rfl
  have hFM (U) : F U ≤ 1 / (η * p ^ 2) + 1 := by
    have hx (x : Torus d m) : ‖phaseRow η (η * ζ) k (shiftedPotential g E U) x - (c : ℂ)‖ ≤ 1 / (η * p ^ 2) + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (phaseRow_norm_le g E hη.le hw k U x).trans ?_
        rw [hwim, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        have hpp : p ^ 2 ≤ ζ.im ^ 2 := pow_le_pow_left₀ hp.le hζ 2
        nlinarith [mul_le_mul_of_nonneg_left hpp (sq_nonneg η)]
      · rwa [Complex.norm_real, Real.norm_eq_abs]
    calc F U ≤ N⁻¹ * ∑ _x : Torus d m, (1 / (η * p ^ 2) + 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hx x) (by positivity)
      _ = 1 / (η * p ^ 2) + 1 := by rw [Finset.sum_const, nsmul_eq_mul, hcard, inv_mul_cancel_left₀ hN0.ne']
  rw [phaseRow_mean g E hη.le hw k c, ← hmap]
  change ∫ U, F U ∂μ.map V ≤ _
  rw [integral_map hV.aemeasurable hF.aestronglyMeasurable]
  have hmain := good_event μ hG (f := fun ω => F (V ω))
    (θ := fun ω => N⁻¹ * (((A ω)ᶜ.card : ℝ) + Fixed.lossSum (shiftedPotential g E (V ω)) (η * ζ.im) (A ω))) (C := C) (ε := ε)
    (M := 1 / (η * p ^ 2) + 1) (δ := ε * η) hC.le hε (hF.comp hV) (fun ω => hF0 _) (fun ω => hFM _) (by positivity)
    ((loss_integrable μ hG g E ht hV hA).const_mul _)
    (fun ω => mul_nonneg (by positivity) (loss_nonneg g E ht _ _)) ?_ hbad ?_
  · refine hmain.trans (add_le_add_right ?_ _)
    have he : (1 / (η * p ^ 2) + 1) * (ε * η) = (1 / p ^ 2 + η) * ε := by
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith) hε.le
  · rw [integral_const_mul, inv_mul_le_iff₀ hN0]
    exact hloss.trans_eq (mul_comm _ _)
  · filter_upwards [hgood] with ω hω hmem
    have hθ0 : 0 ≤ N⁻¹ * (((A ω)ᶜ.card : ℝ) + Fixed.lossSum (shiftedPotential g E (V ω)) (η * ζ.im) (A ω)) :=
      mul_nonneg (by positivity) (loss_nonneg g E ht _ _)
    have h := hpoint (sideLength m) ε η E (g ^ 2 / 3 + η) r₀ ζ (shiftedPotential g E (V ω)) (A ω) (r ω) hε.le hεε₀ hη
      (by nlinarith [sq_nonneg g]) hr hrP hζ hζP hrζ hfix (hω hmem) k _ hθ0 (by
        rw [mul_comm N⁻¹, mul_assoc, inv_mul_cancel₀ hN0.ne', mul_one]
        exact le_rfl)
    refine le_trans ?_ (add_le_add_left h ε)
    set b : ℝ := 1 - mTau (η / (g ^ 2 / 3 + η)) (gridSymbol E (g ^ 2 / 3 + η) r₀ k).re with hb
    have hx (x : Torus d m) : ‖phaseRow η (η * ζ) k (shiftedPotential g E (V ω)) x - (c : ℂ)‖ ≤
        ‖phaseRow η (η * ζ) k (shiftedPotential g E (V ω)) x - (b : ℂ)‖ + ε := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (b : ℂ) _).trans (add_le_add_right ?_ _)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hmtau
    calc F (V ω) ≤ N⁻¹ * ∑ x, (‖phaseRow η (η * ζ) k (shiftedPotential g E (V ω)) x - (b : ℂ)‖ + ε) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hx x) (by positivity)
      _ = N⁻¹ * ∑ x, ‖phaseRow η (η * ζ) k (shiftedPotential g E (V ω)) x - (b : ℂ)‖ + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_add, inv_mul_cancel_left₀ hN0.ne']
      _ ≤ _ := le_rfl

/-- The row on the lattice, compared with the weighted column of `Bridge.torus_lattice_mean`. -/
theorem lattice_row_bound (hd : 0 < d) (g E : ℝ) {η : ℝ} (hη : 0 < η) {ζ : ℂ} (hζ : 0 < ζ.im) (hz1 : η * ζ.im ≤ 1)
    {k k' : Vec d} {δ : ℝ} (hδ : 0 ≤ δ) (hk : ∀ j, |k' j - k j| ≤ δ) (c : ℂ) :
    ∫ ω, ‖(η : ℂ) * ∑' x : Site d, Complex.exp (Complex.I * (dotSite k x : ℂ)) *
        ((‖green (hamiltonian g ω) (E + η * ζ) 0 x‖ ^ 2 : ℝ) : ℂ) - c‖ ∂disorder d ≤
      ζ.im⁻¹ * ∫ ω, ‖Bridge.latticeSum g (E + η * ζ) (fun x => Complex.exp (Complex.I * (dotSite k' x : ℂ))) ω -
          (ζ.im : ℂ) * c‖ ∂disorder d + η * (δ * (16 * d / (η * ζ.im) ^ 3)) := by
  have him : ((E : ℂ) + η * ζ).im = η * ζ.im := by simp
  have hz : 0 < ((E : ℂ) + η * ζ).im := by rw [him]; positivity
  have hζc : (ζ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hζ.ne'
  have hsum (ω : Disorder d) :
      Bridge.latticeSum g (E + η * ζ) (fun x => Complex.exp (Complex.I * (dotSite k' x : ℂ))) ω =
        (ζ.im : ℂ) * ((η : ℂ) * ∑' x : Site d, Complex.exp (Complex.I * (dotSite k' x : ℂ)) *
          ((‖green (hamiltonian g ω) (E + η * ζ) x 0‖ ^ 2 : ℝ) : ℂ)) := by
    unfold Bridge.latticeSum
    rw [him]
    push_cast
    ring
  have hi : Integrable (fun ω => ‖Bridge.latticeSum g (E + η * ζ)
      (fun x => Complex.exp (Complex.I * (dotSite k' x : ℂ))) ω - (ζ.im : ℂ) * c‖) (disorder d) := by
    have h := RowAlignment.integrable_row g k' hz.ne'
    simp_rw [hsum]
    simp_rw [green_symm g _ _ hz.ne' 0] at h
    exact (((h.const_mul _).const_mul _).sub (integrable_const _)).norm
  have hrow := (((RowAlignment.integrable_row g k hz.ne').const_mul (η : ℂ)).sub (integrable_const c)).norm
  have hle := integral_mono hrow ((hi.const_mul ζ.im⁻¹).add (integrable_const (η * (δ * (16 * d / (η * ζ.im) ^ 3)))))
    fun ω => ?_
  · refine hle.trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul]
    simp
  · have h := row_phase_change hd g ω hz (by rwa [him]) hδ hk
    rw [him] at h
    change ‖(η : ℂ) * _ - c‖ ≤ ζ.im⁻¹ * ‖_‖ + _
    rw [hsum, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hζ.le, inv_mul_cancel_left₀ hζ.ne']
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_comm _ _).le.trans (add_le_add_right ?_ _))
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    exact mul_le_mul_of_nonneg_left h hη.le

end AndersonDiffusion.Walk
