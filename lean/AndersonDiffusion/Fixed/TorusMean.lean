-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Fixed.LatticeMean
public import AndersonDiffusion.Fixed.Tails
public import AndersonAC.S9Fin.Torus

/-!
# Means over the potentials on the torus

The law on the torus is invariant under translations. So the mean of a weighted column of the
squared resolvent is the mean over all columns. The means on the torus and on the lattice are
compared by `torus_lattice_mean`. The proof of Proposition 5.4 uses both facts.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Fixed

open MeasureTheory Filter Topology Set
open OAI.Anderson (Torus TorusConfiguration sideLength periodicHamiltonian torusLaw)
open AndersonAC.SolS9Inf (rootRepresentative)
open AndersonDiffusion.Bridge (torusColumn torusSum latticeSum)

variable {d m : ℕ}

/-- The entries of the resolvent `(H - E - it)⁻¹` on the torus. -/
noncomputable def torusEntry (g E t : ℝ) (ω : TorusConfiguration d m) (x y : Torus d m) : ℂ :=
  AndersonAC.S9.matrixResolvent (periodicHamiltonian g ω) E t x y

/-- `Im G(E + it)_{ii}` on the torus. -/
noncomputable def torusIm (g E t : ℝ) (ω : TorusConfiguration d m) (i : Torus d m) : ℝ :=
  (torusEntry g E t ω i i).im

theorem torusIm_eq (g E : ℝ) {t : ℝ} (ht : 0 < t) (ω : TorusConfiguration d m) (i : Torus d m) :
    torusIm g E t ω i = t * ∑ j, ‖torusEntry g E t ω j i‖ ^ 2 :=
  AndersonAC.SolS9.scalarQ_eq_ward _ (AndersonAC.SolS9.periodicHamiltonian_isHermitian_proof d m g ω) E t ht i

theorem torusIm_nonneg (g E : ℝ) {t : ℝ} (ht : 0 < t) (ω : TorusConfiguration d m) (i : Torus d m) :
    0 ≤ torusIm g E t ω i := by
  rw [torusIm_eq g E ht]
  positivity

theorem torusIm_le (g E : ℝ) {t : ℝ} (ht : 0 < t) (ω : TorusConfiguration d m) (i : Torus d m) :
    torusIm g E t ω i ≤ t⁻¹ :=
  (Complex.im_le_norm _).trans ((AndersonAC.SolS9.matrix_entry_norm_le _ i i).trans
    (AndersonAC.SolS9.matrixResolvent_norm_pos _
      (AndersonAC.SolS9.periodicHamiltonian_isHermitian_proof d m g ω) E t ht))

theorem torusEntry_measurable (g E t : ℝ) (x y : Torus d m) :
    Measurable fun ω : TorusConfiguration d m => torusEntry g E t ω x y := by
  unfold torusEntry AndersonAC.S9.matrixResolvent
  exact (AndersonAC.SolS9.measurable_matrix_inverse.comp
    ((OAI.Anderson.continuous_periodicHamiltonian d m g).sub continuous_const).measurable).eval_matrix

theorem torusIm_measurable (g E t : ℝ) (i : Torus d m) :
    Measurable fun ω : TorusConfiguration d m => torusIm g E t ω i :=
  Complex.measurable_im.comp (torusEntry_measurable g E t i i)

theorem torusEntry_translation (g E t : ℝ) (a x y : Torus d m) (ω : TorusConfiguration d m) :
    torusEntry g E t (AndersonAC.SolS9.torusTranslationEquiv a ω) x y = torusEntry g E t ω (a + x) (a + y) := by
  unfold torusEntry
  rw [AndersonAC.SolS9.matrixResolvent_translation]
  rfl

/-- The mean of a function of `Im G_{ii}` does not depend on the site. -/
theorem torusIm_root (φ : ℝ → ℝ) (g E t : ℝ) (i : Torus d m) :
    ∫ ω, φ (torusIm g E t ω i) ∂torusLaw d m = ∫ ω, φ (torusIm g E t ω 0) ∂torusLaw d m := by
  have h := (AndersonAC.SolS9.torusTranslation_measurePreserving i).integral_comp'
    (fun ω => φ (torusIm g E t ω 0))
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change φ (torusIm g E t ω i) = φ (torusIm g E t (AndersonAC.SolS9.torusTranslationEquiv i ω) 0)
  unfold torusIm
  rw [torusEntry_translation, add_zero]

/-- `t` times the weighted sum of the squared entries of the column at `y`. -/
noncomputable def columnSum (g E t : ℝ) (W : Torus d m → ℝ) (ω : TorusConfiguration d m) (y : Torus d m) : ℝ :=
  t * ∑ x, W (x - y) * ‖torusEntry g E t ω x y‖ ^ 2

theorem columnSum_nonneg (g E : ℝ) {t : ℝ} (ht : 0 < t) {W : Torus d m → ℝ} (hW : ∀ q, 0 ≤ W q)
    (ω : TorusConfiguration d m) (y : Torus d m) : 0 ≤ columnSum g E t W ω y :=
  mul_nonneg ht.le (Finset.sum_nonneg fun x _ => mul_nonneg (hW _) (by positivity))

theorem columnSum_le_im (g E : ℝ) {t : ℝ} (ht : 0 < t) {W : Torus d m → ℝ} (hW : ∀ q, W q ≤ 1)
    (ω : TorusConfiguration d m) (y : Torus d m) : columnSum g E t W ω y ≤ torusIm g E t ω y := by
  rw [torusIm_eq g E ht]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) ht.le
  exact mul_le_of_le_one_left (by positivity) (hW _)

theorem columnSum_measurable (g E t : ℝ) (W : Torus d m → ℝ) (y : Torus d m) :
    Measurable fun ω : TorusConfiguration d m => columnSum g E t W ω y :=
  (Finset.measurable_sum _ fun x _ =>
    (((torusEntry_measurable g E t x y).norm.pow_const 2).const_mul _)).const_mul _

theorem columnSum_integrable (g E : ℝ) {t : ℝ} (ht : 0 < t) {W : Torus d m → ℝ} (h0 : ∀ q, 0 ≤ W q)
    (h1 : ∀ q, W q ≤ 1) (y : Torus d m) : Integrable (fun ω => columnSum g E t W ω y) (torusLaw d m) :=
  Integrable.of_bound (columnSum_measurable g E t W y).aestronglyMeasurable t⁻¹ (Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (columnSum_nonneg g E ht h0 ω y)]
    exact (columnSum_le_im g E ht h1 ω y).trans (torusIm_le g E ht ω y))

/-- The mean of a column does not depend on the column. -/
theorem columnSum_root (g E t : ℝ) (W : Torus d m → ℝ) (y : Torus d m) :
    ∫ ω, columnSum g E t W ω y ∂torusLaw d m = ∫ ω, columnSum g E t W ω 0 ∂torusLaw d m := by
  have h := (AndersonAC.SolS9.torusTranslation_measurePreserving y).integral_comp'
    (fun ω => columnSum g E t W ω 0)
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  change columnSum g E t W ω y = columnSum g E t W (AndersonAC.SolS9.torusTranslationEquiv y ω) 0
  unfold columnSum
  simp_rw [torusEntry_translation]
  rw [← Equiv.sum_comp (Equiv.addLeft y) fun x => W (x - y) * ‖torusEntry g E t ω x y‖ ^ 2]
  simp

/-- The mean of the column at the origin is the mean over all columns. -/
theorem columnSum_mean (g E : ℝ) {t : ℝ} (ht : 0 < t) {W : Torus d m → ℝ} (h0 : ∀ q, 0 ≤ W q)
    (h1 : ∀ q, W q ≤ 1) : ∫ ω, columnSum g E t W ω 0 ∂torusLaw d m =
      ∫ ω, ((Fintype.card (Torus d m) : ℝ))⁻¹ * ∑ y, columnSum g E t W ω y ∂torusLaw d m := by
  have hN : (Fintype.card (Torus d m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [integral_const_mul, integral_finsetSum _ fun y _ => columnSum_integrable g E ht h0 h1 y]
  simp_rw [columnSum_root g E t W]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hN]

/-- The conclusion of `torus_lattice_mean` for the heights `t ≥ 1/(4 · 4^m)`, with the error
`err m`. -/
def Comparison (d : ℕ) (err : ℕ → ℝ) : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ g ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, (1 / 4 : ℝ) / 4 ^ m ≤ z.im → z.im ≤ 1 →
    ∀ w : Site d → ℂ, (∀ x, ‖w x‖ ≤ 1) → ∀ b : ℂ,
      |(∫ ω, ‖latticeSum g z w ω - b‖ ∂disorder d) - ∫ ωm, ‖torusSum g z w ωm - b‖ ∂torusLaw d m| ≤ err m

theorem latticeSum_norm (g E : ℝ) {t : ℝ} (ht : 0 < t) {w : Site d → ℝ} (hw : ∀ x, 0 ≤ w x) (ω : Disorder d) :
    ‖latticeSum g (E + t * Complex.I) (fun x => (w x : ℂ)) ω‖ =
      t * ∑' x, w x * ‖green (hamiltonian g ω) (E + t * Complex.I) x 0‖ ^ 2 := by
  unfold latticeSum
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_tsum, height, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg]
  exact mul_nonneg ht.le (tsum_nonneg fun x => mul_nonneg (hw x) (by positivity))

theorem torusSum_eq (g E t : ℝ) (w : Site d → ℝ) (ω : TorusConfiguration d m) :
    torusSum g (E + t * Complex.I) (fun x => (w x : ℂ)) ω =
      ((columnSum g E t (fun q => w (rootRepresentative q)) ω 0 : ℝ) : ℂ) := by
  unfold torusSum columnSum
  simp_rw [sub_zero]
  rw [height]
  push_cast
  rfl

theorem latticeSum_one (g E : ℝ) {t : ℝ} (ht : 0 < t) (ω : Disorder d) :
    latticeSum g (E + t * Complex.I) (fun _ => ((1 : ℝ) : ℂ)) ω = (latticeIm g E t ω : ℂ) := by
  unfold latticeSum
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_tsum, height, ← Complex.ofReal_mul, latticeIm_eq g E ht]
  simp_rw [one_mul]

theorem torusSum_one (g E : ℝ) {t : ℝ} (ht : 0 < t) (ω : TorusConfiguration d m) :
    torusSum g (E + t * Complex.I) (fun _ => ((1 : ℝ) : ℂ)) ω = (torusIm g E t ω 0 : ℂ) := by
  rw [torusSum_eq g E t (fun _ => 1), torusIm_eq g E ht]
  unfold columnSum
  simp_rw [one_mul]

variable {err : ℕ → ℝ}

/-- From the lattice to the torus, for a weighted column. -/
theorem lattice_le_torus (h : Comparison d err) (hm : 1 ≤ m) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (E : ℝ) {t : ℝ}
    (ht : (1 / 4 : ℝ) / 4 ^ m ≤ t) (ht1 : t ≤ 1) {w : Site d → ℝ} (h0 : ∀ x, 0 ≤ w x) (h1 : ∀ x, w x ≤ 1) :
    ∫ ω, t * ∑' x, w x * ‖green (hamiltonian g ω) (E + t * Complex.I) x 0‖ ^ 2 ∂disorder d ≤
      (∫ ω, columnSum g E t (fun q => w (rootRepresentative q)) ω 0 ∂torusLaw d m) + err m := by
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hc := h m hm g hg ((E : ℂ) + t * Complex.I) (by rwa [height]) (by rwa [height]) (fun x => (w x : ℂ))
    (fun x => by rw [Complex.norm_real, Real.norm_of_nonneg (h0 x)]; exact h1 x) 0
  simp_rw [sub_zero, latticeSum_norm g E htp h0, torusSum_eq, Complex.norm_real] at hc
  simp_rw [Real.norm_of_nonneg (columnSum_nonneg g E htp (fun q => h0 _) _ _)] at hc
  linarith [(abs_le.1 hc).2]

/-- `Im G₀₀` in the mean, from the torus to the lattice. -/
theorem torusIm_le_lattice (h : Comparison d err) (hm : 1 ≤ m) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (E : ℝ) {t : ℝ}
    (ht : (1 / 4 : ℝ) / 4 ^ m ≤ t) (ht1 : t ≤ 1) :
    ∫ ω, torusIm g E t ω 0 ∂torusLaw d m ≤ (∫ ω, latticeIm g E t ω ∂disorder d) + err m := by
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hc := h m hm g hg ((E : ℂ) + t * Complex.I) (by rwa [height]) (by rwa [height])
    (fun _ => ((1 : ℝ) : ℂ)) (fun x => by simp) 0
  simp_rw [sub_zero, latticeSum_one g E htp, torusSum_one g E htp, Complex.norm_real] at hc
  simp_rw [Real.norm_of_nonneg (torusIm_nonneg g E htp _ _), Real.norm_of_nonneg (latticeIm_nonneg g E htp _)] at hc
  linarith [(abs_le.1 hc).1]

theorem torusIm_integrable (g E : ℝ) {t : ℝ} (ht : 0 < t) (i : Torus d m) :
    Integrable (fun ω => torusIm g E t ω i) (torusLaw d m) :=
  Integrable.of_bound (torusIm_measurable g E t i).aestronglyMeasurable t⁻¹ (Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (torusIm_nonneg g E ht ω i)]
    exact torusIm_le g E ht ω i)

theorem latticeIm_integrable (g E : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun ω => latticeIm g E t ω) (disorder d) :=
  Integrable.of_bound (latticeIm_measurable_left g E ht).aestronglyMeasurable t⁻¹ (Eventually.of_forall fun ω => by
    rw [Real.norm_of_nonneg (latticeIm_nonneg g E ht ω)]
    exact latticeIm_le g E ht ω)

theorem excess_abs (M x : ℝ) : max 0 (x - M) = (|x - M| + (x - M)) / 2 := by
  rcases le_total 0 (x - M) with h | h
  · rw [max_eq_right h, abs_of_nonneg h]; ring
  · rw [max_eq_left h, abs_of_nonpos h]; ring

/-- The part of `Im G₀₀` above a level in the mean, from the torus to the lattice. -/
theorem torus_excess_le (h : Comparison d err) (hm : 1 ≤ m) {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1) (E M : ℝ) {t : ℝ}
    (ht : (1 / 4 : ℝ) / 4 ^ m ≤ t) (ht1 : t ≤ 1) :
    ∫ ω, max 0 (torusIm g E t ω 0 - M) ∂torusLaw d m ≤
      (∫ ω, max 0 (latticeIm g E t ω - M) ∂disorder d) + err m := by
  have htp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 := torusIm_le_lattice h hm hg E ht ht1
  have hc := h m hm g hg ((E : ℂ) + t * Complex.I) (by rwa [height]) (by rwa [height])
    (fun _ => ((1 : ℝ) : ℂ)) (fun x => by simp) (M : ℂ)
  simp_rw [latticeSum_one g E htp, torusSum_one g E htp, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hc
  have iT : Integrable (fun ω => torusIm g E t ω 0 - M) (torusLaw d m) :=
    (torusIm_integrable (d := d) (m := m) g E htp 0).sub (integrable_const M)
  have iL : Integrable (fun ω => latticeIm g E t ω - M) (disorder d) :=
    (latticeIm_integrable (d := d) g E htp).sub (integrable_const M)
  have eT : ∫ ω, max 0 (torusIm g E t ω 0 - M) ∂torusLaw d m =
      ((∫ ω, |torusIm g E t ω 0 - M| ∂torusLaw d m) + ((∫ ω, torusIm g E t ω 0 ∂torusLaw d m) - M)) / 2 := by
    simp_rw [excess_abs]
    rw [integral_div, integral_add iT.abs iT, integral_sub (torusIm_integrable g E htp 0) (integrable_const M)]
    simp
  have eL : ∫ ω, max 0 (latticeIm g E t ω - M) ∂disorder d =
      ((∫ ω, |latticeIm g E t ω - M| ∂disorder d) + ((∫ ω, latticeIm g E t ω ∂disorder d) - M)) / 2 := by
    simp_rw [excess_abs]
    rw [integral_div, integral_add iL.abs iL, integral_sub (latticeIm_integrable g E htp) (integrable_const M)]
    simp
  rw [eT, eL]
  linarith [(abs_le.1 hc).1]

end AndersonDiffusion.Fixed
