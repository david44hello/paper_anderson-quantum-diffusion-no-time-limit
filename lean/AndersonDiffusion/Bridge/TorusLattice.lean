-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Bridge.Model
public import AndersonAC.S9Inf.ComparisonProof
public import AndersonAC.S9Inf.RootCouplingLaw
public import AndersonAC.S9Inf.WeightedReadout

/-!
# From the torus to the lattice

The squared entries of one column of the resolvent on the torus `(ℤ/L)ᵈ`, `L = 4^{20m}`, are
compared with those on `ℤᵈ`, for potentials that agree on the cube of radius `L/4`. The error is
exponentially small in `L Im z`, uniformly in the disorder strength. This is the passage from the
torus to the lattice in the proofs of Propositions 3.4(2) and 5.4.
-/

@[expose] public section

namespace AndersonDiffusion.Bridge

open MeasureTheory Filter Topology
open OAI.Anderson (Torus TorusConfiguration sideLength periodicHamiltonian torusLaw)
open AndersonAC.SolS9Inf (rootRepresentative)

variable {d : ℕ}

/-- The column `x ↦ G^{(m)}(z)_{x0}` of the resolvent on the torus. -/
noncomputable def torusColumn {m : ℕ} (g : ℝ) (z : ℂ) (ωm : TorusConfiguration d m) (q : Torus d m) : ℂ :=
  (periodicHamiltonian g ωm - z • 1)⁻¹ q 0

/-- `Im z` times the weighted sum of the squared entries of the column at `0` on the torus. A site
of the torus stands for its representative next to the origin. -/
noncomputable def torusSum {m : ℕ} (g : ℝ) (z : ℂ) (w : Site d → ℂ) (ωm : TorusConfiguration d m) : ℂ :=
  z.im * ∑ q : Torus d m, w (rootRepresentative q) * ((‖torusColumn g z ωm q‖ ^ 2 : ℝ) : ℂ)

/-- `Im z` times the weighted sum of the squared entries of the column at `0` on the lattice. Lean gives `0`
if the sum does not converge. -/
noncomputable def latticeSum (g : ℝ) (z : ℂ) (w : Site d → ℂ) (ω : Disorder d) : ℂ :=
  z.im * ∑' x : Site d, w x * ((‖green (hamiltonian g ω) z x 0‖ ^ 2 : ℝ) : ℂ)

section TorusLatticeHelpers

open scoped Matrix

private lemma hermitian_quad_im_zero {idx : Type*} [Fintype idx]
    (mat : Matrix idx idx ℂ) (hmat : mat.IsHermitian) (vec : idx → ℂ) :
    (dotProduct (star vec) (mat *ᵥ vec)).im = 0 := by
  have hconj : star (dotProduct (star vec) (mat *ᵥ vec)) =
      dotProduct (star vec) (mat *ᵥ vec) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star]
    calc ∑ col : idx, (∑ row : idx, star (vec row) * star (mat col row)) * vec col
        = ∑ col : idx, ∑ row : idx, star (vec row) * star (mat col row) * vec col := by
            refine Finset.sum_congr rfl fun col _ => Finset.sum_mul _ _ _
      _ = ∑ row : idx, ∑ col : idx, star (vec row) * star (mat col row) * vec col :=
            Finset.sum_comm
      _ = ∑ row : idx, star (vec row) * ∑ col : idx, mat row col * vec col := by
            refine Finset.sum_congr rfl fun row _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun col _ => ?_
            have hmat_eq : matᴴ = mat := hmat
            have hentry : star (mat col row) = mat row col := by
              have heq := congrFun (congrFun hmat_eq row) col
              simpa [Matrix.conjTranspose_apply] using heq
            rw [hentry]
            ring
  have him := congrArg Complex.im hconj
  rw [Complex.star_def] at him
  simp at him
  linarith

private lemma hermitian_resolvent_l2_bound {idx : Type*} [Fintype idx] [DecidableEq idx]
    (mat : Matrix idx idx ℂ) (hmat : mat.IsHermitian)
    (freq : ℂ) (hfreq : 0 < freq.im) (vec : idx → ℂ) :
    freq.im ^ 2 * (∑ pt : idx, ‖vec pt‖ ^ 2) ≤
      ∑ pt : idx, ‖((mat - freq • (1 : Matrix idx idx ℂ)) *ᵥ vec) pt‖ ^ 2 := by
  let resid : idx → ℂ := (mat - freq • (1 : Matrix idx idx ℂ)) *ᵥ vec
  have hresid_eq : resid = mat *ᵥ vec - Matrix.diagonal (fun _ : idx => freq) *ᵥ vec := by
    ext pt
    simp only [resid, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul,
      sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have him : (dotProduct (star vec) resid).im = -(freq.im * ∑ pt : idx, ‖vec pt‖ ^ 2) := by
    rw [hresid_eq, dotProduct_sub, Complex.sub_im,
      hermitian_quad_im_zero mat hmat vec,
      AndersonAC.SolS9.diagonal_quadratic_im (fun _ : idx => freq) vec,
      ← Finset.mul_sum]
    ring
  have hsum_nonneg : 0 ≤ ∑ pt : idx, ‖vec pt‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm_ge : freq.im * ∑ pt : idx, ‖vec pt‖ ^ 2 ≤
      ∑ pt : idx, ‖vec pt‖ * ‖resid pt‖ := by
    calc freq.im * ∑ pt : idx, ‖vec pt‖ ^ 2
        = |(dotProduct (star vec) resid).im| := by
            rw [him, abs_neg, abs_of_nonneg (mul_nonneg (le_of_lt hfreq) hsum_nonneg)]
      _ ≤ ‖dotProduct (star vec) resid‖ := Complex.abs_im_le_norm _
      _ ≤ ∑ pt : idx, ‖star (vec pt) * resid pt‖ := norm_sum_le _ _
      _ = ∑ pt : idx, ‖vec pt‖ * ‖resid pt‖ := by
            refine Finset.sum_congr rfl fun pt _ => ?_
            rw [norm_mul, norm_star]
  have hcs : (∑ pt : idx, ‖vec pt‖ * ‖resid pt‖) ^ 2 ≤
      (∑ pt : idx, ‖vec pt‖ ^ 2) * (∑ pt : idx, ‖resid pt‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun pt => ‖vec pt‖) (fun pt => ‖resid pt‖)
  have hsq : (freq.im * ∑ pt : idx, ‖vec pt‖ ^ 2) ^ 2 ≤
      (∑ pt : idx, ‖vec pt‖ ^ 2) * (∑ pt : idx, ‖resid pt‖ ^ 2) := by
    have hsq1 : (freq.im * ∑ pt : idx, ‖vec pt‖ ^ 2) ^ 2 ≤
        (∑ pt : idx, ‖vec pt‖ * ‖resid pt‖) ^ 2 := by
      nlinarith [mul_nonneg (le_of_lt hfreq) hsum_nonneg]
    exact le_trans hsq1 hcs
  by_cases hzero : ∑ pt : idx, ‖vec pt‖ ^ 2 = 0
  · rw [hzero, mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have hpos : 0 < ∑ pt : idx, ‖vec pt‖ ^ 2 :=
      lt_of_le_of_ne hsum_nonneg (Ne.symm hzero)
    have hmul : (freq.im ^ 2 * ∑ pt : idx, ‖vec pt‖ ^ 2) * (∑ pt : idx, ‖vec pt‖ ^ 2) ≤
        (∑ pt : idx, ‖resid pt‖ ^ 2) * (∑ pt : idx, ‖vec pt‖ ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hpos

private lemma torusSite_rootRepresentative {level : ℕ} (pt : Torus d level) :
    AndersonAC.S9.torusSite (rootRepresentative pt) = pt := by
  ext coord
  exact ZMod.coe_valMinAbs (pt coord)

private lemma valMinAbs_intCast_of_abs_lt {modulus : ℕ} [NeZero modulus]
    {ival : ℤ} (hbound : 2 * |ival| < (modulus : ℤ)) :
    ((ival : ZMod modulus)).valMinAbs = ival := by
  set rep : ℤ := ((ival : ZMod modulus)).valMinAbs
  have hcoe : (rep : ZMod modulus) = (ival : ZMod modulus) := ZMod.coe_valMinAbs _
  have hsub_zero : ((rep - ival : ℤ) : ZMod modulus) = 0 := by
    rw [Int.cast_sub, hcoe, sub_self]
  have hdvd : (modulus : ℤ) ∣ (rep - ival) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (rep - ival) modulus).mp hsub_zero
  have hrep_nat : rep.natAbs ≤ modulus / 2 := ZMod.natAbs_valMinAbs_le _
  have hrep_abs : 2 * |rep| ≤ (modulus : ℤ) := by
    have hdiv : 2 * (modulus / 2) ≤ modulus := Nat.mul_div_le modulus 2
    rcases le_or_gt 0 rep with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg]; omega
    · rw [abs_of_neg hneg]; omega
  have hdiff_le : |rep - ival| ≤ |rep| + |ival| :=
    abs_le.mpr ⟨by linarith [neg_abs_le rep, le_abs_self ival],
      by linarith [le_abs_self rep, neg_abs_le ival]⟩
  have hdiff_lt : |rep - ival| < (modulus : ℤ) := by omega
  have hdiff_zero : rep - ival = 0 := by
    rcases hdvd with ⟨quotVal, hquot⟩
    have hq_abs : |rep - ival| = (modulus : ℤ) * |quotVal| := by
      rw [hquot, abs_mul, abs_of_nonneg (Nat.cast_nonneg modulus)]
    have hq_zero : quotVal = 0 := by
      by_contra hne
      have hge1 : (1 : ℤ) ≤ |quotVal| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg hlt]; omega
        · rw [abs_of_pos hgt]; omega
      have hmod_pos : (0 : ℤ) < (modulus : ℤ) := Nat.cast_pos.mpr (NeZero.pos modulus)
      nlinarith
    rw [hquot, hq_zero, mul_zero]
  omega

private lemma rootRepresentative_torusSite_ext {level : ℕ} (hlevel : 1 ≤ level)
    (site : Site d)
    (hsite : ∀ coord : Fin d, |site coord| ≤ ((sideLength level / 4 : ℕ) : ℤ) + 1) :
    rootRepresentative (AndersonAC.S9.torusSite (m := level) site) = site := by
  ext coord
  have hscale : 4 * (sideLength level / 4) = sideLength level :=
    (AndersonAC.SolS9Inf.root_cube_scale level hlevel).1
  have hbig : 4 ^ 20 ≤ sideLength level := by
    change 4 ^ 20 ≤ 4 ^ (20 * level)
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hrad : 4 ≤ sideLength level / 4 := by omega
  have hlt : 2 * |site coord| < (sideLength level : ℤ) := by
    have hcoord := hsite coord
    omega
  exact valMinAbs_intCast_of_abs_lt hlt

private lemma rootRepresentative_zero {level : ℕ} :
    rootRepresentative (0 : Torus d level) = (0 : Site d) := by
  have hzero := AndersonAC.SolS9Inf.rootRepresentative_torusSite (d := d) (m := level) 0 (by
    intro coord
    change |(0 : ℤ)| ≤ ((sideLength level / 4 : ℕ) : ℤ)
    rw [abs_zero]
    exact Nat.cast_nonneg _)
  have hfun : (fun coord : Fin d => (((0 : Site d) coord : ℤ) : ZMod (sideLength level))) =
      (0 : Torus d level) := by
    ext coord
    simp
  rwa [hfun] at hzero

private lemma rootRepresentative_eq_zero_iff {level : ℕ} (pt : Torus d level) :
    rootRepresentative pt = 0 ↔ pt = 0 := by
  constructor
  · intro hzero
    exact AndersonAC.SolS9Inf.rootRepresentative_injective
      (hzero.trans rootRepresentative_zero.symm)
  · intro hpt
    rw [hpt]
    exact rootRepresentative_zero

private lemma abs_add_basisVector_le (site : Site d) (idx coord : Fin d) :
    |(site + OAI.Anderson.basisVector idx) coord| ≤ |site coord| + 1 := by
  simp only [Pi.add_apply, OAI.Anderson.basisVector, Pi.single_apply]
  split_ifs
  · rcases le_or_gt 0 (site coord) with hpos | hneg
    · rw [abs_of_nonneg hpos, abs_of_nonneg (by omega)]
    · rw [abs_of_neg hneg]
      rcases le_or_gt 0 (site coord + 1) with hpos2 | hneg2
      · rw [abs_of_nonneg hpos2]; omega
      · rw [abs_of_neg hneg2]; omega
  · simp

private lemma abs_sub_basisVector_le (site : Site d) (idx coord : Fin d) :
    |(site - OAI.Anderson.basisVector idx) coord| ≤ |site coord| + 1 := by
  simp only [Pi.sub_apply, OAI.Anderson.basisVector, Pi.single_apply]
  split_ifs
  · rcases le_or_gt 0 (site coord) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      rcases le_or_gt 0 (site coord - 1) with hpos2 | hneg2
      · rw [abs_of_nonneg hpos2]; omega
      · rw [abs_of_neg hneg2]; omega
    · rw [abs_of_neg hneg, abs_of_neg (by omega)]; omega
  · simp

private lemma rootRepresentative_add_of_inCube {level : ℕ} (hlevel : 1 ≤ level)
    {pt : Torus d level}
    (hin : AndersonAC.SolS9Inf.inCube (sideLength level / 4) (rootRepresentative pt))
    (coord : Fin d) :
    rootRepresentative (pt + OAI.Anderson.torusBasisVector coord) =
      rootRepresentative pt + OAI.Anderson.basisVector coord := by
  have htor : pt + OAI.Anderson.torusBasisVector coord =
      AndersonAC.S9.torusSite (m := level)
        (rootRepresentative pt + OAI.Anderson.basisVector coord) := by
    rw [AndersonAC.SolS9Inf.torusSite_add_basis, torusSite_rootRepresentative]
  rw [htor]
  refine rootRepresentative_torusSite_ext hlevel _ fun idx => ?_
  have hstep := abs_add_basisVector_le (rootRepresentative pt) coord idx
  have hbound := hin idx
  omega

private lemma rootRepresentative_sub_of_inCube {level : ℕ} (hlevel : 1 ≤ level)
    {pt : Torus d level}
    (hin : AndersonAC.SolS9Inf.inCube (sideLength level / 4) (rootRepresentative pt))
    (coord : Fin d) :
    rootRepresentative (pt - OAI.Anderson.torusBasisVector coord) =
      rootRepresentative pt - OAI.Anderson.basisVector coord := by
  have htor : pt - OAI.Anderson.torusBasisVector coord =
      AndersonAC.S9.torusSite (m := level)
        (rootRepresentative pt - OAI.Anderson.basisVector coord) := by
    rw [AndersonAC.SolS9Inf.torusSite_sub_basis, torusSite_rootRepresentative]
  rw [htor]
  refine rootRepresentative_torusSite_ext hlevel _ fun idx => ?_
  have hstep := abs_sub_basisVector_le (rootRepresentative pt) coord idx
  have hbound := hin idx
  omega

private lemma latticeDistance_ge_of_not_inCube {rad : ℕ} {site : Site d}
    (hout : ¬ AndersonAC.SolS9Inf.inCube rad site) :
    rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 := by
  simp only [AndersonAC.SolS9Inf.inCube, not_forall, not_le] at hout
  rcases hout with ⟨coord, hcoord⟩
  have hnat : rad ≤ (site coord).natAbs := by
    rcases le_or_gt 0 (site coord) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at hcoord; omega
    · rw [abs_of_neg hneg] at hcoord; omega
  calc rad ≤ (site coord).natAbs := hnat
    _ = (site coord - (0 : Site d) coord).natAbs := by simp
    _ ≤ ∑ idx : Fin d, (site idx - (0 : Site d) idx).natAbs :=
        Finset.single_le_sum
          (fun idx _ => Nat.zero_le (site idx - (0 : Site d) idx).natAbs)
          (Finset.mem_univ coord)

private lemma latticeDistance_ge_of_out_add_in {level : ℕ} (hlevel : 1 ≤ level)
    {pt : Torus d level} {coord : Fin d}
    (hout : ¬ AndersonAC.SolS9Inf.inCube (sideLength level / 4) (rootRepresentative pt))
    (hnb : AndersonAC.SolS9Inf.inCube (sideLength level / 4)
      (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord))) :
    sideLength level / 4 ≤
      AndersonAC.SolS9Inf.latticeDistance
        (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord)) 0 := by
  have hrep_eq : rootRepresentative pt =
      rootRepresentative (pt + OAI.Anderson.torusBasisVector coord) -
        OAI.Anderson.basisVector coord := by
    have htor : pt = AndersonAC.S9.torusSite (m := level)
        (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord) -
          OAI.Anderson.basisVector coord) := by
      rw [AndersonAC.SolS9Inf.torusSite_sub_basis, torusSite_rootRepresentative,
        add_sub_cancel_right]
    conv_lhs => rw [htor]
    refine rootRepresentative_torusSite_ext hlevel _ fun idx => ?_
    have hstep := abs_sub_basisVector_le
      (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord)) coord idx
    have hbound := hnb idx
    omega
  rw [hrep_eq] at hout
  simp only [AndersonAC.SolS9Inf.inCube, not_forall, not_le] at hout
  rcases hout with ⟨idx, hidx⟩
  have hstep := abs_sub_basisVector_le
    (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord)) coord idx
  have habs : ((sideLength level / 4 : ℕ) : ℤ) ≤
      |rootRepresentative (pt + OAI.Anderson.torusBasisVector coord) idx| := by omega
  have hnat : sideLength level / 4 ≤
      (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord) idx).natAbs := by
    rcases le_or_gt 0 (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord) idx) with
      hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at habs; omega
    · rw [abs_of_neg hneg] at habs; omega
  calc sideLength level / 4
      ≤ (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord) idx).natAbs := hnat
    _ = (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord) idx -
          (0 : Site d) idx).natAbs := by simp
    _ ≤ ∑ jdx : Fin d,
          (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord) jdx -
            (0 : Site d) jdx).natAbs :=
        Finset.single_le_sum
          (fun jdx _ => Nat.zero_le
            (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord) jdx -
              (0 : Site d) jdx).natAbs)
          (Finset.mem_univ idx)

private lemma latticeDistance_ge_of_out_sub_in {level : ℕ} (hlevel : 1 ≤ level)
    {pt : Torus d level} {coord : Fin d}
    (hout : ¬ AndersonAC.SolS9Inf.inCube (sideLength level / 4) (rootRepresentative pt))
    (hnb : AndersonAC.SolS9Inf.inCube (sideLength level / 4)
      (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord))) :
    sideLength level / 4 ≤
      AndersonAC.SolS9Inf.latticeDistance
        (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord)) 0 := by
  have hrep_eq : rootRepresentative pt =
      rootRepresentative (pt - OAI.Anderson.torusBasisVector coord) +
        OAI.Anderson.basisVector coord := by
    have htor : pt = AndersonAC.S9.torusSite (m := level)
        (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord) +
          OAI.Anderson.basisVector coord) := by
      rw [AndersonAC.SolS9Inf.torusSite_add_basis, torusSite_rootRepresentative,
        sub_add_cancel]
    conv_lhs => rw [htor]
    refine rootRepresentative_torusSite_ext hlevel _ fun idx => ?_
    have hstep := abs_add_basisVector_le
      (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord)) coord idx
    have hbound := hnb idx
    omega
  rw [hrep_eq] at hout
  simp only [AndersonAC.SolS9Inf.inCube, not_forall, not_le] at hout
  rcases hout with ⟨idx, hidx⟩
  have hstep := abs_add_basisVector_le
    (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord)) coord idx
  have habs : ((sideLength level / 4 : ℕ) : ℤ) ≤
      |rootRepresentative (pt - OAI.Anderson.torusBasisVector coord) idx| := by omega
  have hnat : sideLength level / 4 ≤
      (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord) idx).natAbs := by
    rcases le_or_gt 0 (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord) idx) with
      hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at habs; omega
    · rw [abs_of_neg hneg] at habs; omega
  calc sideLength level / 4
      ≤ (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord) idx).natAbs := hnat
    _ = (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord) idx -
          (0 : Site d) idx).natAbs := by simp
    _ ≤ ∑ jdx : Fin d,
          (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord) jdx -
            (0 : Site d) jdx).natAbs :=
        Finset.single_le_sum
          (fun jdx _ => Nat.zero_le
            (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord) jdx -
              (0 : Site d) jdx).natAbs)
          (Finset.mem_univ idx)

private lemma sum_comp_le_tsum {domTy codTy : Type*} [DecidableEq codTy]
    (dom : Finset domTy) (emb : domTy → codTy) (hemb : Function.Injective emb)
    (fn : codTy → ℝ) (hnonneg : ∀ pt, 0 ≤ fn pt) (hsumm : Summable fn) :
    ∑ pt ∈ dom, fn (emb pt) ≤ ∑' pt : codTy, fn pt := by
  classical
  have himg : ∑ pt ∈ dom, fn (emb pt) = ∑ pt ∈ dom.image emb, fn pt :=
    (Finset.sum_image (fun pt1 _ pt2 _ heq => hemb heq)).symm
  rw [himg]
  have hfinite_eq : ∑ pt ∈ dom.image emb, fn pt =
      ∑' pt : codTy, if pt ∈ dom.image emb then fn pt else 0 := by
    rw [tsum_eq_sum (s := dom.image emb) (fun _ hmem => if_neg hmem)]
    exact (Finset.sum_congr rfl fun _ hmem => if_pos hmem).symm
  rw [hfinite_eq]
  have hsumm_ind : Summable fun pt : codTy => if pt ∈ dom.image emb then fn pt else 0 :=
    summable_of_ne_finset_zero (s := dom.image emb) fun _ hmem => if_neg hmem
  have hdiff : 0 ≤ ∑' pt : codTy, (fn pt - if pt ∈ dom.image emb then fn pt else 0) :=
    tsum_nonneg fun pt => by
      split_ifs
      · linarith
      · linarith [hnonneg pt]
  rw [hsumm.tsum_sub hsumm_ind] at hdiff
  linarith

private lemma norm_sum_pair_sq_le (leftVal rightVal : Fin d → ℂ) :
    ‖∑ coord : Fin d, (leftVal coord + rightVal coord)‖ ^ 2 ≤
      2 * (d : ℝ) * ∑ coord : Fin d, (‖leftVal coord‖ ^ 2 + ‖rightVal coord‖ ^ 2) := by
  have htri : ‖∑ coord : Fin d, (leftVal coord + rightVal coord)‖ ≤
      ∑ coord : Fin d, ‖leftVal coord + rightVal coord‖ := norm_sum_le _ _
  have hsq1 : ‖∑ coord : Fin d, (leftVal coord + rightVal coord)‖ ^ 2 ≤
      (∑ coord : Fin d, ‖leftVal coord + rightVal coord‖) ^ 2 := by
    nlinarith [norm_nonneg (∑ coord : Fin d, (leftVal coord + rightVal coord))]
  have hcs : (∑ coord : Fin d, ‖leftVal coord + rightVal coord‖) ^ 2 ≤
      (d : ℝ) * ∑ coord : Fin d, ‖leftVal coord + rightVal coord‖ ^ 2 := by
    have hraw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℝ)) (fun coord => ‖leftVal coord + rightVal coord‖)
    simpa using hraw
  have hpair : ∑ coord : Fin d, ‖leftVal coord + rightVal coord‖ ^ 2 ≤
      2 * ∑ coord : Fin d, (‖leftVal coord‖ ^ 2 + ‖rightVal coord‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun coord _ => ?_
    have hadd : ‖leftVal coord + rightVal coord‖ ≤ ‖leftVal coord‖ + ‖rightVal coord‖ :=
      norm_add_le _ _
    nlinarith [norm_nonneg (leftVal coord + rightVal coord),
      norm_nonneg (leftVal coord), norm_nonneg (rightVal coord),
      sq_nonneg (‖leftVal coord‖ - ‖rightVal coord‖)]
  calc ‖∑ coord : Fin d, (leftVal coord + rightVal coord)‖ ^ 2
      ≤ (∑ coord : Fin d, ‖leftVal coord + rightVal coord‖) ^ 2 := hsq1
    _ ≤ (d : ℝ) * ∑ coord : Fin d, ‖leftVal coord + rightVal coord‖ ^ 2 := hcs
    _ ≤ (d : ℝ) * (2 * ∑ coord : Fin d, (‖leftVal coord‖ ^ 2 + ‖rightVal coord‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hpair (Nat.cast_nonneg d)
    _ = 2 * (d : ℝ) * ∑ coord : Fin d, (‖leftVal coord‖ ^ 2 + ‖rightVal coord‖ ^ 2) := by ring

private lemma sum_mul_norm_le_of_sq_bounds {idx : Type*} [Fintype idx]
    (leftVec rightVec : idx → ℂ) {boundL boundR : ℝ}
    (hboundL : 0 ≤ boundL) (hboundR : 0 ≤ boundR)
    (hL : ∑ pt : idx, ‖leftVec pt‖ ^ 2 ≤ boundL ^ 2)
    (hR : ∑ pt : idx, ‖rightVec pt‖ ^ 2 ≤ boundR ^ 2) :
    ∑ pt : idx, ‖leftVec pt‖ * ‖rightVec pt‖ ≤ boundL * boundR := by
  have hcs : (∑ pt : idx, ‖leftVec pt‖ * ‖rightVec pt‖) ^ 2 ≤
      (∑ pt : idx, ‖leftVec pt‖ ^ 2) * (∑ pt : idx, ‖rightVec pt‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun pt => ‖leftVec pt‖) (fun pt => ‖rightVec pt‖)
  have hprod : (∑ pt : idx, ‖leftVec pt‖ ^ 2) * (∑ pt : idx, ‖rightVec pt‖ ^ 2) ≤
      boundL ^ 2 * boundR ^ 2 :=
    mul_le_mul hL hR (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have hsq : (∑ pt : idx, ‖leftVec pt‖ * ‖rightVec pt‖) ^ 2 ≤ (boundL * boundR) ^ 2 := by
    calc (∑ pt : idx, ‖leftVec pt‖ * ‖rightVec pt‖) ^ 2
        ≤ (∑ pt : idx, ‖leftVec pt‖ ^ 2) * (∑ pt : idx, ‖rightVec pt‖ ^ 2) := hcs
      _ ≤ boundL ^ 2 * boundR ^ 2 := hprod
      _ = (boundL * boundR) ^ 2 := by ring
  nlinarith [Finset.sum_nonneg (s := Finset.univ)
    (f := fun pt : idx => ‖leftVec pt‖ * ‖rightVec pt‖)
    (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_nonneg hboundL hboundR]

private lemma lattice_column_equation (coup : ℝ) (omega : Disorder d)
    (freq : ℂ) (hfreq : freq.im ≠ 0) (site : Site d) :
    -(∑ coord : Fin d,
      (green (hamiltonian coup omega) freq (site + OAI.Anderson.basisVector coord) 0 +
       green (hamiltonian coup omega) freq (site - OAI.Anderson.basisVector coord) 0)) +
      ((coup : ℂ) * ((omega site : ℝ) : ℂ) - freq) * green (hamiltonian coup omega) freq site 0 =
        if site = 0 then 1 else 0 := by
  let uState : State d := resolventOp (hamiltonian coup omega) freq (delta 0)
  have hmul := AndersonDiffusion.mul_resolventOp_cancel
    (AndersonDiffusion.hamiltonian_isSelfAdjoint coup omega) hfreq
  have happ : (hamiltonian coup omega uState) site - freq * uState site =
      if site = 0 then 1 else 0 := by
    have h1 : ((hamiltonian coup omega - freq • (1 : Op d)) *
        resolventOp (hamiltonian coup omega) freq) (delta 0) = delta 0 := by
      rw [hmul]; rfl
    have h2 : (hamiltonian coup omega - freq • (1 : Op d)) uState = delta 0 := by
      rw [ContinuousLinearMap.mul_apply] at h1
      exact h1
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply] at h2
    have hinner := congrArg (fun st : State d => inner ℂ (delta site) st) h2
    rw [inner_sub_right, inner_smul_right,
      AndersonDiffusion.inner_delta_left, AndersonDiffusion.inner_delta_left,
      AndersonDiffusion.inner_delta_left, AndersonDiffusion.delta_apply] at hinner
    exact hinner
  rw [AndersonDiffusion.hamiltonian_apply] at happ
  change -(∑ coord : Fin d, (uState (site + OAI.Anderson.basisVector coord) +
    uState (site - OAI.Anderson.basisVector coord))) +
    ((coup : ℂ) * ((omega site : ℝ) : ℂ) - freq) * uState site = if site = 0 then 1 else 0
  have happ' : -(∑ coord : Fin d, (uState (site + OAI.Anderson.basisVector coord) +
      uState (site - OAI.Anderson.basisVector coord))) +
      (coup : ℂ) * ((omega site : ℝ) : ℂ) * uState site - freq * uState site =
        if site = 0 then 1 else 0 := happ
  linear_combination happ'

private lemma lattice_tail_sq_bound (coup : ℝ) (omega : Disorder d)
    (freq : ℂ) (hfreq_pos : 0 < freq.im) (hfreq_le : freq.im ≤ 1) (rad : ℕ) :
    ∑' site : Site d,
      (if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then
        ‖green (hamiltonian coup omega) freq site 0‖ ^ 2 else 0) ≤
      4 * freq.im⁻¹ ^ 2 * Real.exp (-(2 * AndersonAC.SolS9Inf.ctRate d freq.im * (rad : ℝ))) := by
  let rate : ℝ := AndersonAC.SolS9Inf.ctRate d freq.im
  obtain ⟨hrate_pos, hrate_small, _⟩ :=
    AndersonAC.SolS9Inf.ctRate_bounds d freq.im ⟨hfreq_pos, hfreq_le⟩
  let wt : Site d → ℝ := AndersonAC.SolS9Inf.ctWeight (0 : Site d) rad rate
  obtain ⟨hwt0, hwt_bounds, hwt_ratio⟩ :=
    AndersonAC.SolS9Inf.ctWeightBounds_proof (0 : Site d) rad rate (le_of_lt hrate_pos)
  let boundM : ℝ := Real.exp (rate * (rad : ℝ))
  have hboundM : 0 ≤ boundM := Real.exp_nonneg _
  have hwt_pos : ∀ site : Site d, 0 < wt site := fun site => by linarith [(hwt_bounds site).1]
  have hwt_abs : ∀ site : Site d, |wt site| ≤ boundM := fun site => by
    rw [abs_of_pos (hwt_pos site)]
    exact (hwt_bounds site).2
  let ratioB : ℝ := Real.exp rate - 1
  have hratioB : 0 ≤ ratioB := sub_nonneg.mpr (Real.one_le_exp (le_of_lt hrate_pos))
  let opW := AndersonAC.SolS9Inf.diagonalRealL2 wt boundM hboundM hwt_abs
  let opD := AndersonAC.SolS9Inf.latticeDefect wt ratioB hratioB hwt_ratio
  have hopD : ‖opD‖ ≤ freq.im / 2 :=
    (AndersonAC.SolS9Inf.norm_latticeDefect_le wt ratioB hratioB hwt_ratio).trans hrate_small
  have hcomm := AndersonAC.SolS9Inf.lattice_weighted_equation coup omega freq wt boundM ratioB
    hboundM hwt_abs hwt_pos hratioB hwt_ratio
  have hest := AndersonAC.SolS9Inf.weighted_green_estimate
    (OAI.Anderson.hamiltonian coup omega)
    (OAI.Anderson.hamiltonian_isSelfAdjoint coup omega)
    freq hfreq_pos opW opD hcomm hopD (AndersonAC.SolS9Inf.basis 0)
  have hopW_basis : opW (AndersonAC.SolS9Inf.basis 0) = AndersonAC.SolS9Inf.basis 0 := by
    apply lp.ext
    funext site
    rw [AndersonAC.SolS9Inf.diagonalRealL2_apply]
    change (wt site : ℂ) * delta 0 site = delta 0 site
    rw [AndersonDiffusion.delta_apply]
    split_ifs with hsite
    · subst hsite; simp [wt, hwt0]
    · simp
  let uState : State d := resolventOp (hamiltonian coup omega) freq (delta 0)
  have hu_eq : uState = AndersonAC.SolS9Inf.green (OAI.Anderson.hamiltonian coup omega) freq
      (AndersonAC.SolS9Inf.basis 0) := by
    rw [← hamiltonian_eq coup omega]
    rfl
  have hnorm_opW : ‖opW uState‖ ≤ 2 / freq.im := by
    rw [hopW_basis] at hest
    have hnorm0 : ‖AndersonAC.SolS9Inf.basis (0 : Site d)‖ = 1 := AndersonDiffusion.norm_delta 0
    rw [hnorm0, mul_one] at hest
    rwa [hu_eq]
  have hnorm_sq : ∑' site : Site d, ‖(opW uState) site‖ ^ 2 ≤ 4 * freq.im⁻¹ ^ 2 := by
    rw [← AndersonDiffusion.norm_sq_eq_tsum (opW uState)]
    have hsq : ‖opW uState‖ ^ 2 ≤ (2 / freq.im) ^ 2 := by
      nlinarith [norm_nonneg (opW uState)]
    have hrew : (2 / freq.im) ^ 2 = 4 * freq.im⁻¹ ^ 2 := by
      rw [div_eq_mul_inv]; ring
    linarith
  have hpt : ∀ site : Site d,
      Real.exp (2 * rate * (rad : ℝ)) *
        (if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then ‖uState site‖ ^ 2 else 0) ≤
      ‖(opW uState) site‖ ^ 2 := by
    intro site
    rw [AndersonAC.SolS9Inf.diagonalRealL2_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hwt_pos site), mul_pow]
    split_ifs with hdist
    · have hwt_eq : wt site = Real.exp (rate * (rad : ℝ)) := by
        simp only [wt, AndersonAC.SolS9Inf.ctWeight, min_eq_right hdist]
      rw [hwt_eq, ← Real.exp_nat_mul]
      have hexp : (2 : ℕ) * (rate * (rad : ℝ)) = 2 * rate * (rad : ℝ) := by push_cast; ring
      rw [hexp]
    · rw [mul_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsumm_tail : Summable fun site : Site d =>
      if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then ‖uState site‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> simp [sq_nonneg]) (AndersonDiffusion.summable_sq uState)
  have htsum_le : Real.exp (2 * rate * (rad : ℝ)) *
      ∑' site : Site d,
        (if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then ‖uState site‖ ^ 2 else 0) ≤
      ∑' site : Site d, ‖(opW uState) site‖ ^ 2 := by
    have hdiff_nonneg : 0 ≤ ∑' site : Site d,
        (‖(opW uState) site‖ ^ 2 -
          Real.exp (2 * rate * (rad : ℝ)) *
            (if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then ‖uState site‖ ^ 2 else 0)) :=
      tsum_nonneg fun site => sub_nonneg.mpr (hpt site)
    rw [(AndersonDiffusion.summable_sq (opW uState)).tsum_sub (hsumm_tail.mul_left _),
      tsum_mul_left] at hdiff_nonneg
    linarith
  have hexp_pos : 0 < Real.exp (2 * rate * (rad : ℝ)) := Real.exp_pos _
  have hmul : Real.exp (2 * rate * (rad : ℝ)) *
      (∑' site : Site d,
        (if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then ‖uState site‖ ^ 2 else 0)) ≤
      Real.exp (2 * rate * (rad : ℝ)) *
        (4 * freq.im⁻¹ ^ 2 * Real.exp (-(2 * rate * (rad : ℝ)))) := by
    have hcancel : Real.exp (2 * rate * (rad : ℝ)) *
        (4 * freq.im⁻¹ ^ 2 * Real.exp (-(2 * rate * (rad : ℝ)))) = 4 * freq.im⁻¹ ^ 2 := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hcancel]
    exact le_trans htsum_le hnorm_sq
  exact le_of_mul_le_mul_left hmul hexp_pos

private noncomputable def transplant {level : ℕ} (coup : ℝ) (freq : ℂ) (omega : Disorder d)
    (pt : Torus d level) : ℂ := by
  classical
  exact if AndersonAC.SolS9Inf.inCube (sideLength level / 4) (rootRepresentative pt) then
    green (hamiltonian coup omega) freq (rootRepresentative pt) 0
  else 0

private lemma transplant_of_inCube {level : ℕ} (coup : ℝ) (freq : ℂ) (omega : Disorder d)
    {pt : Torus d level}
    (hin : AndersonAC.SolS9Inf.inCube (sideLength level / 4) (rootRepresentative pt)) :
    transplant coup freq omega pt =
      green (hamiltonian coup omega) freq (rootRepresentative pt) 0 := by
  classical
  simp [transplant, hin]

private lemma transplant_of_not_inCube {level : ℕ} (coup : ℝ) (freq : ℂ) (omega : Disorder d)
    {pt : Torus d level}
    (hout : ¬ AndersonAC.SolS9Inf.inCube (sideLength level / 4) (rootRepresentative pt)) :
    transplant coup freq omega pt = 0 := by
  classical
  simp [transplant, hout]

private lemma torusColumn_eq_matrixResolvent {level : ℕ} (coup : ℝ) (freq : ℂ)
    (omegaM : TorusConfiguration d level) (pt : Torus d level) :
    torusColumn coup freq omegaM pt =
      AndersonAC.S9.matrixResolvent (periodicHamiltonian coup omegaM) freq.re freq.im pt 0 := by
  simp only [torusColumn, AndersonAC.S9.matrixResolvent, Complex.re_add_im]

private lemma torus_column_mulVec {level : ℕ} (coup : ℝ) (freq : ℂ)
    (hfreq : 0 < freq.im) (omegaM : TorusConfiguration d level) (pt : Torus d level) :
    ((periodicHamiltonian coup omegaM -
      freq • (1 : Matrix (Torus d level) (Torus d level) ℂ)) *ᵥ
      (torusColumn coup freq omegaM)) pt = if pt = 0 then 1 else 0 := by
  have hmat_sub : ((periodicHamiltonian coup omegaM -
      freq • (1 : Matrix (Torus d level) (Torus d level) ℂ)) *ᵥ
      (torusColumn coup freq omegaM)) pt =
      (periodicHamiltonian coup omegaM *ᵥ torusColumn coup freq omegaM) pt -
        freq * torusColumn coup freq omegaM pt := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hmat_sub, AndersonAC.SolS9Inf.periodic_mulVec]
  have heq := AndersonAC.SolS9Inf.finite_column_equation coup freq.re freq.im hfreq omegaM pt
  simp only [Complex.re_add_im] at heq
  simp only [torusColumn_eq_matrixResolvent]
  linear_combination heq

private lemma torus_column_l2_bound {level : ℕ} (coup : ℝ) (freq : ℂ)
    (hfreq : 0 < freq.im) (omegaM : TorusConfiguration d level) :
    ∑ pt : Torus d level, ‖torusColumn coup freq omegaM pt‖ ^ 2 ≤ freq.im⁻¹ ^ 2 := by
  have hbound := hermitian_resolvent_l2_bound (periodicHamiltonian coup omegaM)
    (AndersonAC.SolS9.periodicHamiltonian_isHermitian_proof d level coup omegaM)
    freq hfreq (torusColumn coup freq omegaM)
  have hrhs : ∑ pt : Torus d level,
      ‖((periodicHamiltonian coup omegaM -
        freq • (1 : Matrix (Torus d level) (Torus d level) ℂ)) *ᵥ
        (torusColumn coup freq omegaM)) pt‖ ^ 2 = 1 := by
    have hpt : ∀ pt : Torus d level,
        ‖((periodicHamiltonian coup omegaM -
          freq • (1 : Matrix (Torus d level) (Torus d level) ℂ)) *ᵥ
          (torusColumn coup freq omegaM)) pt‖ ^ 2 = if pt = 0 then 1 else 0 := by
      intro pt
      rw [torus_column_mulVec coup freq hfreq omegaM pt]
      split_ifs <;> simp
    simp_rw [hpt]
    simp
  rw [hrhs] at hbound
  have hpos : 0 < freq.im ^ 2 := sq_pos_of_pos hfreq
  have hmul : freq.im ^ 2 * (∑ pt : Torus d level, ‖torusColumn coup freq omegaM pt‖ ^ 2) ≤
      freq.im ^ 2 * freq.im⁻¹ ^ 2 := by
    have h1 : freq.im ^ 2 * freq.im⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (ne_of_gt hfreq), one_pow]
    linarith
  exact le_of_mul_le_mul_left hmul hpos

private lemma transplant_l2_bound {level : ℕ} (coup : ℝ) (omega : Disorder d)
    (freq : ℂ) (hfreq : 0 < freq.im) :
    ∑ pt : Torus d level, ‖transplant coup freq omega pt‖ ^ 2 ≤ freq.im⁻¹ ^ 2 := by
  classical
  let uState : State d := resolventOp (hamiltonian coup omega) freq (delta 0)
  have hop : ‖resolventOp (hamiltonian coup omega) freq‖ ≤ |freq.im|⁻¹ :=
    AndersonDiffusion.norm_resolventOp_le
      (AndersonDiffusion.hamiltonian_isSelfAdjoint coup omega) (ne_of_gt hfreq)
  have hu_norm : ‖uState‖ ≤ freq.im⁻¹ := by
    calc ‖uState‖
        ≤ ‖resolventOp (hamiltonian coup omega) freq‖ * ‖delta (0 : Site d)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ |freq.im|⁻¹ * 1 := by
          rw [AndersonDiffusion.norm_delta]
          exact mul_le_mul_of_nonneg_right hop (by norm_num)
      _ = freq.im⁻¹ := by rw [abs_of_pos hfreq, mul_one]
  have hu_tsum : ∑' site : Site d, ‖uState site‖ ^ 2 ≤ freq.im⁻¹ ^ 2 := by
    rw [← AndersonDiffusion.norm_sq_eq_tsum uState]
    nlinarith [norm_nonneg uState]
  let domIn := Finset.univ.filter fun pt : Torus d level =>
    AndersonAC.SolS9Inf.inCube (sideLength level / 4) (rootRepresentative pt)
  have hfilt : ∑ pt : Torus d level, ‖transplant coup freq omega pt‖ ^ 2 =
      ∑ pt ∈ domIn, ‖uState (rootRepresentative pt)‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun pt _ => ?_
    by_cases hin : AndersonAC.SolS9Inf.inCube (sideLength level / 4) (rootRepresentative pt)
    · rw [if_pos hin, transplant_of_inCube coup freq omega hin]; rfl
    · rw [if_neg hin, transplant_of_not_inCube coup freq omega hin]; simp
  rw [hfilt]
  exact le_trans
    (sum_comp_le_tsum domIn rootRepresentative AndersonAC.SolS9Inf.rootRepresentative_injective
      (fun site => ‖uState site‖ ^ 2) (fun _ => sq_nonneg _) (AndersonDiffusion.summable_sq uState))
    hu_tsum

private lemma transplant_res_sq_bound {level : ℕ} (hlevel : 1 ≤ level)
    (coup : ℝ) (freq : ℂ) (hfreq_pos : 0 < freq.im) (hfreq_le : freq.im ≤ 1)
    (omegaM : TorusConfiguration d level) (omega : Disorder d)
    (hmatch : ∀ site : Site d, (∀ coord, |site coord| ≤ ((sideLength level / 4 : ℕ) : ℤ)) →
      (omegaM (fun coord => (site coord : ZMod (sideLength level))) : ℝ) = (omega site : ℝ)) :
    ∑ pt : Torus d level,
      ‖((periodicHamiltonian coup omegaM -
          freq • (1 : Matrix (Torus d level) (Torus d level) ℂ)) *ᵥ
        (transplant coup freq omega - torusColumn coup freq omegaM)) pt‖ ^ 2 ≤
      32 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 2 *
        Real.exp (-(2 * AndersonAC.SolS9Inf.ctRate d freq.im * ((sideLength level / 4 : ℕ) : ℝ))) := by
  classical
  let rad : ℕ := sideLength level / 4
  let uState : State d := resolventOp (hamiltonian coup omega) freq (delta 0)
  let mat : Matrix (Torus d level) (Torus d level) ℂ :=
    periodicHamiltonian coup omegaM - freq • (1 : Matrix (Torus d level) (Torus d level) ℂ)
  let resid : Torus d level → ℂ :=
    mat *ᵥ (transplant coup freq omega - torusColumn coup freq omegaM)
  have hresid_apply : ∀ pt : Torus d level,
      resid pt =
        -(∑ coord : Fin d,
          (transplant coup freq omega (pt + OAI.Anderson.torusBasisVector coord) +
           transplant coup freq omega (pt - OAI.Anderson.torusBasisVector coord))) +
        ((coup : ℂ) * ((omegaM pt : ℝ) : ℂ) - freq) * transplant coup freq omega pt -
          (if pt = 0 then 1 else 0) := by
    intro pt
    have hsub : resid pt = (mat *ᵥ transplant coup freq omega) pt -
        (mat *ᵥ torusColumn coup freq omegaM) pt := by
      simp only [resid, Matrix.mulVec_sub, Pi.sub_apply]
    have hmat_vv : (mat *ᵥ transplant coup freq omega) pt =
        (periodicHamiltonian coup omegaM *ᵥ transplant coup freq omega) pt -
          freq * transplant coup freq omega pt := by
      simp only [mat, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one,
        mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsub, hmat_vv, AndersonAC.SolS9Inf.periodic_mulVec,
      torus_column_mulVec coup freq hfreq_pos omegaM pt]
    push_cast
    ring
  let tailFn : Site d → ℝ := fun site =>
    if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then ‖uState site‖ ^ 2 else 0
  have htailFn_nonneg : ∀ site : Site d, 0 ≤ tailFn site := fun _ => by
    dsimp only [tailFn]; split_ifs <;> positivity
  have htailFn_summ : Summable tailFn :=
    Summable.of_nonneg_of_le htailFn_nonneg
      (fun _ => by dsimp only [tailFn]; split_ifs <;> simp [sq_nonneg])
      (AndersonDiffusion.summable_sq uState)
  let tailSum : ℝ := ∑' site : Site d, tailFn site
  let domIn := Finset.univ.filter fun pt : Torus d level =>
    AndersonAC.SolS9Inf.inCube rad (rootRepresentative pt)
  let domOut := Finset.univ.filter fun pt : Torus d level =>
    ¬ AndersonAC.SolS9Inf.inCube rad (rootRepresentative pt)
  have hsplit : ∑ pt : Torus d level, ‖resid pt‖ ^ 2 =
      (∑ pt ∈ domIn, ‖resid pt‖ ^ 2) + (∑ pt ∈ domOut, ‖resid pt‖ ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun pt : Torus d level => AndersonAC.SolS9Inf.inCube rad (rootRepresentative pt))
      (fun pt => ‖resid pt‖ ^ 2)).symm
  have hsum_in : ∑ pt ∈ domIn, ‖resid pt‖ ^ 2 ≤ 4 * (d : ℝ) ^ 2 * tailSum := by
    have hpt_in : ∀ pt ∈ domIn,
        ‖resid pt‖ ^ 2 ≤ 2 * (d : ℝ) * ∑ coord : Fin d,
          ((if AndersonAC.SolS9Inf.inCube rad
              (rootRepresentative pt + OAI.Anderson.basisVector coord)
            then (0 : ℝ)
            else ‖uState (rootRepresentative pt + OAI.Anderson.basisVector coord)‖ ^ 2) +
           (if AndersonAC.SolS9Inf.inCube rad
              (rootRepresentative pt - OAI.Anderson.basisVector coord)
            then (0 : ℝ)
            else ‖uState (rootRepresentative pt - OAI.Anderson.basisVector coord)‖ ^ 2)) := by
      intro pt hpt
      have hin : AndersonAC.SolS9Inf.inCube rad (rootRepresentative pt) := by
        simpa [domIn] using hpt
      have hpot : (omegaM pt : ℝ) = (omega (rootRepresentative pt) : ℝ) := by
        have hmt := hmatch (rootRepresentative pt) hin
        have htor : (fun coord => ((rootRepresentative pt coord : ℤ) : ZMod (sideLength level))) =
            pt := torusSite_rootRepresentative pt
        simpa [htor] using hmt
      have hzero_ite : (if pt = 0 then (1 : ℂ) else 0) =
          if rootRepresentative pt = 0 then 1 else 0 := by
        by_cases hpt0 : pt = 0
        · simp [hpt0, rootRepresentative_zero]
        · have hrep0 : rootRepresentative pt ≠ 0 := by
            rwa [ne_eq, rootRepresentative_eq_zero_iff]
          simp [hpt0, hrep0]
      have hlat := lattice_column_equation coup omega freq (ne_of_gt hfreq_pos)
        (rootRepresentative pt)
      have hres_eq : resid pt = ∑ coord : Fin d,
          ((if AndersonAC.SolS9Inf.inCube rad
              (rootRepresentative pt + OAI.Anderson.basisVector coord)
            then (0 : ℂ)
            else uState (rootRepresentative pt + OAI.Anderson.basisVector coord)) +
           (if AndersonAC.SolS9Inf.inCube rad
              (rootRepresentative pt - OAI.Anderson.basisVector coord)
            then (0 : ℂ)
            else uState (rootRepresentative pt - OAI.Anderson.basisVector coord))) := by
        have hdiff_sum : resid pt = ∑ coord : Fin d,
            ((uState (rootRepresentative pt + OAI.Anderson.basisVector coord) -
              transplant coup freq omega (pt + OAI.Anderson.torusBasisVector coord)) +
             (uState (rootRepresentative pt - OAI.Anderson.basisVector coord) -
              transplant coup freq omega (pt - OAI.Anderson.torusBasisVector coord))) := by
          rw [hresid_apply pt, transplant_of_inCube coup freq omega hin, hpot, hzero_ite]
          rw [← hlat]
          change -(∑ coord : Fin d,
              (transplant coup freq omega (pt + OAI.Anderson.torusBasisVector coord) +
               transplant coup freq omega (pt - OAI.Anderson.torusBasisVector coord))) +
            ((coup : ℂ) * ((omega (rootRepresentative pt) : ℝ) : ℂ) - freq) *
              uState (rootRepresentative pt) -
            (-(∑ coord : Fin d,
                (uState (rootRepresentative pt + OAI.Anderson.basisVector coord) +
                 uState (rootRepresentative pt - OAI.Anderson.basisVector coord))) +
              ((coup : ℂ) * ((omega (rootRepresentative pt) : ℝ) : ℂ) - freq) *
                uState (rootRepresentative pt)) = _
          have hcancel : ∀ (sum1 sum2 diag : ℂ),
              -(sum1) + diag - (-(sum2) + diag) = sum2 - sum1 := fun _ _ _ => by ring
          rw [hcancel, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun coord _ => by ring
        rw [hdiff_sum]
        refine Finset.sum_congr rfl fun coord _ => ?_
        have hrep_add := rootRepresentative_add_of_inCube hlevel hin coord
        have hrep_sub := rootRepresentative_sub_of_inCube hlevel hin coord
        congr 1
        · by_cases hnb : AndersonAC.SolS9Inf.inCube rad
              (rootRepresentative pt + OAI.Anderson.basisVector coord)
          · have hnb' : AndersonAC.SolS9Inf.inCube rad
                (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord)) := by
              rwa [hrep_add]
            rw [if_pos hnb, transplant_of_inCube coup freq omega hnb', hrep_add]
            exact sub_self _
          · have hnb' : ¬ AndersonAC.SolS9Inf.inCube rad
                (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord)) := by
              rwa [hrep_add]
            rw [if_neg hnb, transplant_of_not_inCube coup freq omega hnb', sub_zero]
        · by_cases hnb : AndersonAC.SolS9Inf.inCube rad
              (rootRepresentative pt - OAI.Anderson.basisVector coord)
          · have hnb' : AndersonAC.SolS9Inf.inCube rad
                (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord)) := by
              rwa [hrep_sub]
            rw [if_pos hnb, transplant_of_inCube coup freq omega hnb', hrep_sub]
            exact sub_self _
          · have hnb' : ¬ AndersonAC.SolS9Inf.inCube rad
                (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord)) := by
              rwa [hrep_sub]
            rw [if_neg hnb, transplant_of_not_inCube coup freq omega hnb', sub_zero]
      rw [hres_eq]
      refine le_trans (norm_sum_pair_sq_le _ _) ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum fun coord _ => ?_
      have hterm1 : ‖if AndersonAC.SolS9Inf.inCube rad
            (rootRepresentative pt + OAI.Anderson.basisVector coord)
          then (0 : ℂ) else uState (rootRepresentative pt + OAI.Anderson.basisVector coord)‖ ^ 2 =
          if AndersonAC.SolS9Inf.inCube rad
            (rootRepresentative pt + OAI.Anderson.basisVector coord)
          then (0 : ℝ) else ‖uState (rootRepresentative pt + OAI.Anderson.basisVector coord)‖ ^ 2 := by
        split_ifs <;> simp
      have hterm2 : ‖if AndersonAC.SolS9Inf.inCube rad
            (rootRepresentative pt - OAI.Anderson.basisVector coord)
          then (0 : ℂ) else uState (rootRepresentative pt - OAI.Anderson.basisVector coord)‖ ^ 2 =
          if AndersonAC.SolS9Inf.inCube rad
            (rootRepresentative pt - OAI.Anderson.basisVector coord)
          then (0 : ℝ) else ‖uState (rootRepresentative pt - OAI.Anderson.basisVector coord)‖ ^ 2 := by
        split_ifs <;> simp
      rw [hterm1, hterm2]
    have hplus_le : ∀ coord : Fin d,
        ∑ pt ∈ domIn,
          (if AndersonAC.SolS9Inf.inCube rad
              (rootRepresentative pt + OAI.Anderson.basisVector coord)
            then (0 : ℝ)
            else ‖uState (rootRepresentative pt + OAI.Anderson.basisVector coord)‖ ^ 2) ≤
          tailSum := by
      intro coord
      let domPlus := domIn.filter fun pt =>
        ¬ AndersonAC.SolS9Inf.inCube rad (rootRepresentative pt + OAI.Anderson.basisVector coord)
      have hfilt : ∑ pt ∈ domIn,
          (if AndersonAC.SolS9Inf.inCube rad
              (rootRepresentative pt + OAI.Anderson.basisVector coord)
            then (0 : ℝ)
            else ‖uState (rootRepresentative pt + OAI.Anderson.basisVector coord)‖ ^ 2) =
          ∑ pt ∈ domPlus, tailFn (rootRepresentative pt + OAI.Anderson.basisVector coord) := by
        rw [show ∑ pt ∈ domPlus, tailFn (rootRepresentative pt + OAI.Anderson.basisVector coord) =
            ∑ pt ∈ domIn,
              if ¬ AndersonAC.SolS9Inf.inCube rad
                  (rootRepresentative pt + OAI.Anderson.basisVector coord)
              then tailFn (rootRepresentative pt + OAI.Anderson.basisVector coord)
              else 0 from Finset.sum_filter _ _]
        refine Finset.sum_congr rfl fun pt _ => ?_
        by_cases hnb : AndersonAC.SolS9Inf.inCube rad
            (rootRepresentative pt + OAI.Anderson.basisVector coord)
        · simp [hnb]
        · have hdist := latticeDistance_ge_of_not_inCube hnb
          simp [hnb, tailFn, hdist]
      rw [hfilt]
      have hinj : Function.Injective fun pt : Torus d level =>
          rootRepresentative pt + OAI.Anderson.basisVector coord := fun pt1 pt2 heq =>
        AndersonAC.SolS9Inf.rootRepresentative_injective
          (by simpa using congrArg (· - OAI.Anderson.basisVector coord) heq)
      exact sum_comp_le_tsum domPlus _ hinj tailFn htailFn_nonneg htailFn_summ
    have hminus_le : ∀ coord : Fin d,
        ∑ pt ∈ domIn,
          (if AndersonAC.SolS9Inf.inCube rad
              (rootRepresentative pt - OAI.Anderson.basisVector coord)
            then (0 : ℝ)
            else ‖uState (rootRepresentative pt - OAI.Anderson.basisVector coord)‖ ^ 2) ≤
          tailSum := by
      intro coord
      let domMinus := domIn.filter fun pt =>
        ¬ AndersonAC.SolS9Inf.inCube rad (rootRepresentative pt - OAI.Anderson.basisVector coord)
      have hfilt : ∑ pt ∈ domIn,
          (if AndersonAC.SolS9Inf.inCube rad
              (rootRepresentative pt - OAI.Anderson.basisVector coord)
            then (0 : ℝ)
            else ‖uState (rootRepresentative pt - OAI.Anderson.basisVector coord)‖ ^ 2) =
          ∑ pt ∈ domMinus, tailFn (rootRepresentative pt - OAI.Anderson.basisVector coord) := by
        rw [show ∑ pt ∈ domMinus, tailFn (rootRepresentative pt - OAI.Anderson.basisVector coord) =
            ∑ pt ∈ domIn,
              if ¬ AndersonAC.SolS9Inf.inCube rad
                  (rootRepresentative pt - OAI.Anderson.basisVector coord)
              then tailFn (rootRepresentative pt - OAI.Anderson.basisVector coord)
              else 0 from Finset.sum_filter _ _]
        refine Finset.sum_congr rfl fun pt _ => ?_
        by_cases hnb : AndersonAC.SolS9Inf.inCube rad
            (rootRepresentative pt - OAI.Anderson.basisVector coord)
        · simp [hnb]
        · have hdist := latticeDistance_ge_of_not_inCube hnb
          simp [hnb, tailFn, hdist]
      rw [hfilt]
      have hinj : Function.Injective fun pt : Torus d level =>
          rootRepresentative pt - OAI.Anderson.basisVector coord := fun pt1 pt2 heq =>
        AndersonAC.SolS9Inf.rootRepresentative_injective
          (by simpa using congrArg (· + OAI.Anderson.basisVector coord) heq)
      exact sum_comp_le_tsum domMinus _ hinj tailFn htailFn_nonneg htailFn_summ
    calc ∑ pt ∈ domIn, ‖resid pt‖ ^ 2
        ≤ ∑ pt ∈ domIn, (2 * (d : ℝ) * ∑ coord : Fin d,
            ((if AndersonAC.SolS9Inf.inCube rad
                (rootRepresentative pt + OAI.Anderson.basisVector coord)
              then (0 : ℝ)
              else ‖uState (rootRepresentative pt + OAI.Anderson.basisVector coord)‖ ^ 2) +
             (if AndersonAC.SolS9Inf.inCube rad
                (rootRepresentative pt - OAI.Anderson.basisVector coord)
              then (0 : ℝ)
              else ‖uState (rootRepresentative pt - OAI.Anderson.basisVector coord)‖ ^ 2))) :=
          Finset.sum_le_sum hpt_in
      _ = 2 * (d : ℝ) * ∑ coord : Fin d,
            ((∑ pt ∈ domIn, if AndersonAC.SolS9Inf.inCube rad
                (rootRepresentative pt + OAI.Anderson.basisVector coord)
              then (0 : ℝ)
              else ‖uState (rootRepresentative pt + OAI.Anderson.basisVector coord)‖ ^ 2) +
             (∑ pt ∈ domIn, if AndersonAC.SolS9Inf.inCube rad
                (rootRepresentative pt - OAI.Anderson.basisVector coord)
              then (0 : ℝ)
              else ‖uState (rootRepresentative pt - OAI.Anderson.basisVector coord)‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun coord _ => Finset.sum_add_distrib
      _ ≤ 2 * (d : ℝ) * ∑ _coord : Fin d, (tailSum + tailSum) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun coord _ => add_le_add (hplus_le coord) (hminus_le coord)
      _ = 4 * (d : ℝ) ^ 2 * tailSum := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsum_out : ∑ pt ∈ domOut, ‖resid pt‖ ^ 2 ≤ 4 * (d : ℝ) ^ 2 * tailSum := by
    have hpt_out : ∀ pt ∈ domOut,
        ‖resid pt‖ ^ 2 ≤ 2 * (d : ℝ) * ∑ coord : Fin d,
          (‖transplant coup freq omega (pt + OAI.Anderson.torusBasisVector coord)‖ ^ 2 +
           ‖transplant coup freq omega (pt - OAI.Anderson.torusBasisVector coord)‖ ^ 2) := by
      intro pt hpt
      have hout : ¬ AndersonAC.SolS9Inf.inCube rad (rootRepresentative pt) := by
        simpa [domOut] using hpt
      have hne0 : pt ≠ 0 := by
        intro hpt0
        apply hout
        rw [hpt0, rootRepresentative_zero]
        intro coord
        simp
      have hres_eq : resid pt =
          -(∑ coord : Fin d,
            (transplant coup freq omega (pt + OAI.Anderson.torusBasisVector coord) +
             transplant coup freq omega (pt - OAI.Anderson.torusBasisVector coord))) := by
        rw [hresid_apply pt, transplant_of_not_inCube coup freq omega hout, if_neg hne0]
        ring
      rw [hres_eq, norm_neg]
      exact norm_sum_pair_sq_le _ _
    have hplus_le : ∀ coord : Fin d,
        ∑ pt ∈ domOut,
          ‖transplant coup freq omega (pt + OAI.Anderson.torusBasisVector coord)‖ ^ 2 ≤
          tailSum := by
      intro coord
      let domPlus := domOut.filter fun pt =>
        AndersonAC.SolS9Inf.inCube rad
          (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord))
      have hfilt : ∑ pt ∈ domOut,
          ‖transplant coup freq omega (pt + OAI.Anderson.torusBasisVector coord)‖ ^ 2 =
          ∑ pt ∈ domPlus,
            tailFn (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord)) := by
        rw [show ∑ pt ∈ domPlus,
              tailFn (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord)) =
            ∑ pt ∈ domOut,
              if AndersonAC.SolS9Inf.inCube rad
                  (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord))
              then tailFn (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord))
              else 0 from Finset.sum_filter _ _]
        refine Finset.sum_congr rfl fun pt hpt => ?_
        have hout : ¬ AndersonAC.SolS9Inf.inCube rad (rootRepresentative pt) := by
          simpa [domOut] using hpt
        by_cases hnb : AndersonAC.SolS9Inf.inCube rad
            (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord))
        · have hdist : rad ≤ AndersonAC.SolS9Inf.latticeDistance
              (rootRepresentative (pt + OAI.Anderson.torusBasisVector coord)) 0 :=
            latticeDistance_ge_of_out_add_in hlevel hout hnb
          rw [if_pos hnb, transplant_of_inCube coup freq omega hnb]
          simp only [tailFn, hdist, ↓reduceIte]
          rfl
        · rw [if_neg hnb, transplant_of_not_inCube coup freq omega hnb]
          simp
      rw [hfilt]
      have hinj : Function.Injective fun pt : Torus d level =>
          rootRepresentative (pt + OAI.Anderson.torusBasisVector coord) := by
        intro pt1 pt2 heq
        have h1 := AndersonAC.SolS9Inf.rootRepresentative_injective heq
        simpa using congrArg (· - OAI.Anderson.torusBasisVector coord) h1
      exact sum_comp_le_tsum domPlus _ hinj tailFn htailFn_nonneg htailFn_summ
    have hminus_le : ∀ coord : Fin d,
        ∑ pt ∈ domOut,
          ‖transplant coup freq omega (pt - OAI.Anderson.torusBasisVector coord)‖ ^ 2 ≤
          tailSum := by
      intro coord
      let domMinus := domOut.filter fun pt =>
        AndersonAC.SolS9Inf.inCube rad
          (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord))
      have hfilt : ∑ pt ∈ domOut,
          ‖transplant coup freq omega (pt - OAI.Anderson.torusBasisVector coord)‖ ^ 2 =
          ∑ pt ∈ domMinus,
            tailFn (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord)) := by
        rw [show ∑ pt ∈ domMinus,
              tailFn (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord)) =
            ∑ pt ∈ domOut,
              if AndersonAC.SolS9Inf.inCube rad
                  (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord))
              then tailFn (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord))
              else 0 from Finset.sum_filter _ _]
        refine Finset.sum_congr rfl fun pt hpt => ?_
        have hout : ¬ AndersonAC.SolS9Inf.inCube rad (rootRepresentative pt) := by
          simpa [domOut] using hpt
        by_cases hnb : AndersonAC.SolS9Inf.inCube rad
            (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord))
        · have hdist : rad ≤ AndersonAC.SolS9Inf.latticeDistance
              (rootRepresentative (pt - OAI.Anderson.torusBasisVector coord)) 0 :=
            latticeDistance_ge_of_out_sub_in hlevel hout hnb
          rw [if_pos hnb, transplant_of_inCube coup freq omega hnb]
          simp only [tailFn, hdist, ↓reduceIte]
          rfl
        · rw [if_neg hnb, transplant_of_not_inCube coup freq omega hnb]
          simp
      rw [hfilt]
      have hinj : Function.Injective fun pt : Torus d level =>
          rootRepresentative (pt - OAI.Anderson.torusBasisVector coord) := by
        intro pt1 pt2 heq
        have h1 := AndersonAC.SolS9Inf.rootRepresentative_injective heq
        simpa using congrArg (· + OAI.Anderson.torusBasisVector coord) h1
      exact sum_comp_le_tsum domMinus _ hinj tailFn htailFn_nonneg htailFn_summ
    calc ∑ pt ∈ domOut, ‖resid pt‖ ^ 2
        ≤ ∑ pt ∈ domOut, (2 * (d : ℝ) * ∑ coord : Fin d,
            (‖transplant coup freq omega (pt + OAI.Anderson.torusBasisVector coord)‖ ^ 2 +
             ‖transplant coup freq omega (pt - OAI.Anderson.torusBasisVector coord)‖ ^ 2)) :=
          Finset.sum_le_sum hpt_out
      _ = 2 * (d : ℝ) * ∑ coord : Fin d,
            ((∑ pt ∈ domOut,
                ‖transplant coup freq omega (pt + OAI.Anderson.torusBasisVector coord)‖ ^ 2) +
             (∑ pt ∈ domOut,
                ‖transplant coup freq omega (pt - OAI.Anderson.torusBasisVector coord)‖ ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun coord _ => Finset.sum_add_distrib
      _ ≤ 2 * (d : ℝ) * ∑ _coord : Fin d, (tailSum + tailSum) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun coord _ => add_le_add (hplus_le coord) (hminus_le coord)
      _ = 4 * (d : ℝ) ^ 2 * tailSum := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have htail := lattice_tail_sq_bound coup omega freq hfreq_pos hfreq_le rad
  calc ∑ pt : Torus d level, ‖resid pt‖ ^ 2
      = (∑ pt ∈ domIn, ‖resid pt‖ ^ 2) + (∑ pt ∈ domOut, ‖resid pt‖ ^ 2) := hsplit
    _ ≤ 4 * (d : ℝ) ^ 2 * tailSum + 4 * (d : ℝ) ^ 2 * tailSum := add_le_add hsum_in hsum_out
    _ = 8 * (d : ℝ) ^ 2 * tailSum := by ring
    _ ≤ 8 * (d : ℝ) ^ 2 *
          (4 * freq.im⁻¹ ^ 2 *
            Real.exp (-(2 * AndersonAC.SolS9Inf.ctRate d freq.im * (rad : ℝ)))) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 32 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 2 *
          Real.exp (-(2 * AndersonAC.SolS9Inf.ctRate d freq.im * (rad : ℝ))) := by ring

private lemma torus_midSum_eq_cubeSum {level : ℕ} (coup : ℝ) (freq : ℂ)
    (omega : Disorder d) (weight : Site d → ℂ) :
    ∑ pt : Torus d level,
      weight (rootRepresentative pt) * ((‖transplant coup freq omega pt‖ ^ 2 : ℝ) : ℂ) =
    ∑ site ∈ AndersonAC.SolS9Inf.cubeFinset d (sideLength level / 4),
      weight site * ((‖green (hamiltonian coup omega) freq site 0‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let rad : ℕ := sideLength level / 4
  have hfilt : ∑ pt : Torus d level,
      weight (rootRepresentative pt) * ((‖transplant coup freq omega pt‖ ^ 2 : ℝ) : ℂ) =
      ∑ pt ∈ Finset.univ.filter (fun pt : Torus d level =>
        AndersonAC.SolS9Inf.inCube rad (rootRepresentative pt)),
        weight (rootRepresentative pt) *
          ((‖green (hamiltonian coup omega) freq (rootRepresentative pt) 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun pt _ => ?_
    by_cases hin : AndersonAC.SolS9Inf.inCube rad (rootRepresentative pt)
    · rw [if_pos hin, transplant_of_inCube coup freq omega hin]
    · rw [if_neg hin, transplant_of_not_inCube coup freq omega hin]; simp
  rw [hfilt]
  refine Finset.sum_nbij' (fun pt => rootRepresentative pt)
    (fun site => AndersonAC.S9.torusSite (m := level) site)
    (fun pt hpt => ?_) (fun site hsite => ?_)
    (fun pt _ => torusSite_rootRepresentative pt)
    (fun site hsite => ?_)
    (fun _ _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpt
    exact (AndersonAC.SolS9Inf.mem_cubeFinset _).mpr hpt
  · have hin : AndersonAC.SolS9Inf.inCube rad site :=
      (AndersonAC.SolS9Inf.mem_cubeFinset site).mp hsite
    have hrep : rootRepresentative (AndersonAC.S9.torusSite (m := level) site) = site :=
      AndersonAC.SolS9Inf.rootRepresentative_torusSite (m := level) site hin
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [hrep]
  · have hin : AndersonAC.SolS9Inf.inCube rad site :=
      (AndersonAC.SolS9Inf.mem_cubeFinset site).mp hsite
    exact AndersonAC.SolS9Inf.rootRepresentative_torusSite (m := level) site hin

private lemma lattice_minus_cube_norm_le (coup : ℝ) (omega : Disorder d)
    (freq : ℂ) (weight : Site d → ℂ) (hweight : ∀ site, ‖weight site‖ ≤ 1) (rad : ℕ) :
    ‖(∑' site : Site d,
        weight site * ((‖green (hamiltonian coup omega) freq site 0‖ ^ 2 : ℝ) : ℂ)) -
      ∑ site ∈ AndersonAC.SolS9Inf.cubeFinset d rad,
        weight site * ((‖green (hamiltonian coup omega) freq site 0‖ ^ 2 : ℝ) : ℂ)‖ ≤
      ∑' site : Site d,
        (if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then
          ‖green (hamiltonian coup omega) freq site 0‖ ^ 2 else 0) := by
  classical
  let uState : State d := resolventOp (hamiltonian coup omega) freq (delta 0)
  let term : Site d → ℂ := fun site => weight site * ((‖uState site‖ ^ 2 : ℝ) : ℂ)
  have hnorm_le : ∀ site : Site d, ‖term site‖ ≤ ‖uState site‖ ^ 2 := by
    intro site
    simp only [term, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖uState site‖)]
    exact mul_le_of_le_one_left (sq_nonneg ‖uState site‖) (hweight site)
  have hsumm_norm : Summable fun site : Site d => ‖term site‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le (AndersonDiffusion.summable_sq uState)
  let cube := AndersonAC.SolS9Inf.cubeFinset d rad
  have hsumm_in : Summable fun site : Site d => if site ∈ cube then term site else 0 :=
    summable_of_ne_finset_zero (s := cube) fun _ hmem => if_neg hmem
  have hsumm_out_norm : Summable fun site : Site d =>
      ‖if site ∉ cube then term site else 0‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun site => by split_ifs <;> simp [norm_nonneg]) hsumm_norm
  have hsumm_out : Summable fun site : Site d => if site ∉ cube then term site else 0 :=
    hsumm_out_norm.of_norm
  have hsplit : ∑' site : Site d, term site =
      (∑ site ∈ cube, term site) + ∑' site : Site d, (if site ∉ cube then term site else 0) := by
    have hfun : term = fun site =>
        (if site ∈ cube then term site else 0) + (if site ∉ cube then term site else 0) := by
      funext site
      by_cases hmem : site ∈ cube <;> simp [hmem]
    conv_lhs => rw [hfun]
    rw [hsumm_in.tsum_add hsumm_out]
    congr 1
    rw [tsum_eq_sum (s := cube) (fun _ hmem => if_neg hmem)]
    exact Finset.sum_congr rfl fun _ hmem => if_pos hmem
  have hsub_eq : (∑' site : Site d, term site) - ∑ site ∈ cube, term site =
      ∑' site : Site d, (if site ∉ cube then term site else 0) := by
    rw [hsplit, add_sub_cancel_left]
  change ‖(∑' site : Site d, term site) - ∑ site ∈ cube, term site‖ ≤ _
  rw [hsub_eq]
  have hnorm_tsum : ‖∑' site : Site d, (if site ∉ cube then term site else 0)‖ ≤
      ∑' site : Site d, ‖if site ∉ cube then term site else 0‖ :=
    norm_tsum_le_tsum_norm hsumm_out_norm
  have hsumm_tail : Summable fun site : Site d =>
      if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then ‖uState site‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> simp [sq_nonneg]) (AndersonDiffusion.summable_sq uState)
  have hpt : ∀ site : Site d,
      ‖if site ∉ cube then term site else 0‖ ≤
        if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then ‖uState site‖ ^ 2 else 0 := by
    intro site
    by_cases hmem : site ∈ cube
    · simp only [hmem, not_true_eq_false, ↓reduceIte, norm_zero]
      split_ifs <;> positivity
    · simp only [hmem, not_false_eq_true, ↓reduceIte]
      have hout : ¬ AndersonAC.SolS9Inf.inCube rad site := by
        rwa [← AndersonAC.SolS9Inf.mem_cubeFinset]
      have hdist : rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 :=
        latticeDistance_ge_of_not_inCube hout
      simp only [hdist, ↓reduceIte]
      exact hnorm_le site
  have hdiff_nonneg : 0 ≤ ∑' site : Site d,
      ((if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then ‖uState site‖ ^ 2 else 0) -
        ‖if site ∉ cube then term site else 0‖) :=
    tsum_nonneg fun site => sub_nonneg.mpr (hpt site)
  rw [hsumm_tail.tsum_sub hsumm_out_norm] at hdiff_nonneg
  change ‖∑' site : Site d, if site ∉ cube then term site else 0‖ ≤
    ∑' site : Site d,
      if rad ≤ AndersonAC.SolS9Inf.latticeDistance site 0 then ‖uState site‖ ^ 2 else 0
  linarith

end TorusLatticeHelpers

/-- For `d ≥ 1`, `m ≥ 1`, `g ∈ [0,1]` and `0 < Im z ≤ 1`: if the potentials agree on the cube of radius `L/4`,
the two weighted sums differ by at most `C L^d (Im z)⁻⁴ exp(-c L Im z)`, for all weights of absolute value at
most one. -/
theorem torus_lattice (hd : 1 ≤ d) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (m : ℕ), 1 ≤ m → ∀ g ∈ Set.Icc (0 : ℝ) 1,
    ∀ z : ℂ, 0 < z.im → z.im ≤ 1 → ∀ (ωm : TorusConfiguration d m) (ω : Disorder d),
      (∀ x : Site d, (∀ j, |x j| ≤ ((sideLength m / 4 : ℕ) : ℤ)) →
        (ωm (fun j => (x j : ZMod (sideLength m))) : ℝ) = (ω x : ℝ)) →
      ∀ w : Site d → ℂ, (∀ x, ‖w x‖ ≤ 1) →
        ‖latticeSum g z w ω - torusSum g z w ωm‖ ≤
          C * (sideLength m : ℝ) ^ d * z.im⁻¹ ^ 4 * Real.exp (-(c * z.im * sideLength m)) := by
  refine ⟨16 * (d : ℝ), 1 / (32 * ((d : ℝ) + 1)), ?_, ?_, ?_⟩
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  · positivity
  intro level hlevel coup _hcoupl freq hfreq_pos hfreq_le omegaM omega hmatch weight hweight
  let rad : ℕ := sideLength level / 4
  let rate : ℝ := AndersonAC.SolS9Inf.ctRate d freq.im
  obtain ⟨hrate_pos, _, hrate_lb⟩ :=
    AndersonAC.SolS9Inf.ctRate_bounds d freq.im ⟨hfreq_pos, hfreq_le⟩
  let transVec : Torus d level → ℂ := transplant (level := level) coup freq omega
  let diffVec : Torus d level → ℂ := transVec - torusColumn coup freq omegaM
  let midSum : ℂ := (freq.im : ℂ) * ∑ pt : Torus d level,
    weight (rootRepresentative pt) * ((‖transVec pt‖ ^ 2 : ℝ) : ℂ)
  let diffBound : ℝ := 6 * (d : ℝ) * freq.im⁻¹ ^ 2 * Real.exp (-(rate * (rad : ℝ)))
  have hdiffBound_nonneg : 0 ≤ diffBound := by
    dsimp only [diffBound]
    positivity
  have hinv_nonneg : 0 ≤ freq.im⁻¹ := by positivity
  have hdiff_l2 : ∑ pt : Torus d level, ‖diffVec pt‖ ^ 2 ≤ diffBound ^ 2 := by
    have hlow := hermitian_resolvent_l2_bound (periodicHamiltonian coup omegaM)
      (AndersonAC.SolS9.periodicHamiltonian_isHermitian_proof d level coup omegaM)
      freq hfreq_pos diffVec
    have hres := transplant_res_sq_bound hlevel coup freq hfreq_pos hfreq_le omegaM omega hmatch
    have hcomb : freq.im ^ 2 * ∑ pt : Torus d level, ‖diffVec pt‖ ^ 2 ≤
        32 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 2 * Real.exp (-(2 * rate * (rad : ℝ))) :=
      le_trans hlow hres
    have hpos : 0 < freq.im ^ 2 := sq_pos_of_pos hfreq_pos
    have hdiv : ∑ pt : Torus d level, ‖diffVec pt‖ ^ 2 ≤
        32 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ))) := by
      have hmul : freq.im ^ 2 * ∑ pt : Torus d level, ‖diffVec pt‖ ^ 2 ≤
          freq.im ^ 2 * (32 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ)))) := by
        have hrew : freq.im ^ 2 *
            (32 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ)))) =
            32 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 2 * Real.exp (-(2 * rate * (rad : ℝ))) := by
          have hinv : freq.im ^ 2 * freq.im⁻¹ ^ 4 = freq.im⁻¹ ^ 2 := by
            have h1 : freq.im * freq.im⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hfreq_pos)
            calc freq.im ^ 2 * freq.im⁻¹ ^ 4
                = (freq.im * freq.im⁻¹) ^ 2 * freq.im⁻¹ ^ 2 := by ring
              _ = freq.im⁻¹ ^ 2 := by rw [h1, one_pow, one_mul]
          calc freq.im ^ 2 *
                (32 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ))))
              = 32 * (d : ℝ) ^ 2 * (freq.im ^ 2 * freq.im⁻¹ ^ 4) *
                  Real.exp (-(2 * rate * (rad : ℝ))) := by ring
            _ = 32 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 2 * Real.exp (-(2 * rate * (rad : ℝ))) := by
                rw [hinv]
        rw [hrew]
        exact hcomb
      exact le_of_mul_le_mul_left hmul hpos
    have hexp_sq : Real.exp (-(rate * (rad : ℝ))) ^ 2 = Real.exp (-(2 * rate * (rad : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h36 : diffBound ^ 2 =
        36 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ))) := by
      calc diffBound ^ 2
          = 36 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(rate * (rad : ℝ))) ^ 2 := by
              dsimp only [diffBound]; ring
        _ = 36 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ))) := by
            rw [hexp_sq]
    rw [h36]
    have hnonneg_fac : 0 ≤ (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ))) := by
      positivity
    have h32_le_36 :
        32 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ))) ≤
        36 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ))) := by
      calc 32 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ)))
          = 32 * ((d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ)))) := by ring
        _ ≤ 36 * ((d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ)))) :=
            mul_le_mul_of_nonneg_right (by norm_num) hnonneg_fac
        _ = 36 * (d : ℝ) ^ 2 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ))) := by ring
    exact le_trans hdiv h32_le_36
  have hvv_l2 : ∑ pt : Torus d level, ‖transVec pt‖ ^ 2 ≤ freq.im⁻¹ ^ 2 :=
    transplant_l2_bound (level := level) coup omega freq hfreq_pos
  have hv_l2 := torus_column_l2_bound coup freq hfreq_pos omegaM
  have hcs_vv := sum_mul_norm_le_of_sq_bounds diffVec transVec
    (boundL := diffBound) (boundR := freq.im⁻¹) hdiffBound_nonneg hinv_nonneg hdiff_l2 hvv_l2
  have hcs_v := sum_mul_norm_le_of_sq_bounds diffVec (torusColumn coup freq omegaM)
    (boundL := diffBound) (boundR := freq.im⁻¹) hdiffBound_nonneg hinv_nonneg hdiff_l2 hv_l2
  have hmid_torus : ‖midSum - torusSum coup freq weight omegaM‖ ≤
      12 * (d : ℝ) * freq.im⁻¹ ^ 2 * Real.exp (-(rate * (rad : ℝ))) := by
    have hmid_diff : midSum - torusSum coup freq weight omegaM =
        (freq.im : ℂ) * ∑ pt : Torus d level,
          weight (rootRepresentative pt) *
            (((‖transVec pt‖ ^ 2 - ‖torusColumn coup freq omegaM pt‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp only [midSum, torusSum]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun pt _ => ?_
      rw [← mul_sub, Complex.ofReal_sub]
    rw [hmid_diff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hfreq_pos]
    have hsum_le : ‖∑ pt : Torus d level,
        weight (rootRepresentative pt) *
          (((‖transVec pt‖ ^ 2 - ‖torusColumn coup freq omegaM pt‖ ^ 2 : ℝ) : ℂ))‖ ≤
        ∑ pt : Torus d level,
          (‖diffVec pt‖ * ‖transVec pt‖ + ‖diffVec pt‖ * ‖torusColumn coup freq omegaM pt‖) := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun pt _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hw1 : ‖weight (rootRepresentative pt)‖ *
          |‖transVec pt‖ ^ 2 - ‖torusColumn coup freq omegaM pt‖ ^ 2| ≤
          |‖transVec pt‖ ^ 2 - ‖torusColumn coup freq omegaM pt‖ ^ 2| :=
        mul_le_of_le_one_left
          (abs_nonneg (‖transVec pt‖ ^ 2 - ‖torusColumn coup freq omegaM pt‖ ^ 2))
          (hweight (rootRepresentative pt))
      have hfac : ‖transVec pt‖ ^ 2 - ‖torusColumn coup freq omegaM pt‖ ^ 2 =
          (‖transVec pt‖ - ‖torusColumn coup freq omegaM pt‖) *
            (‖transVec pt‖ + ‖torusColumn coup freq omegaM pt‖) := by ring
      have hdiff_pt :
          |‖transVec pt‖ ^ 2 - ‖torusColumn coup freq omegaM pt‖ ^ 2| ≤
          ‖diffVec pt‖ * ‖transVec pt‖ + ‖diffVec pt‖ * ‖torusColumn coup freq omegaM pt‖ := by
        rw [hfac, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg (transVec pt))
            (norm_nonneg (torusColumn coup freq omegaM pt)))]
        have habs_sub : |‖transVec pt‖ - ‖torusColumn coup freq omegaM pt‖| ≤ ‖diffVec pt‖ :=
          abs_norm_sub_norm_le (transVec pt) (torusColumn coup freq omegaM pt)
        have hmul_sub := mul_le_mul_of_nonneg_right habs_sub
          (add_nonneg (norm_nonneg (transVec pt))
            (norm_nonneg (torusColumn coup freq omegaM pt)))
        linarith
      exact le_trans hw1 hdiff_pt
    have hsum_bound : ∑ pt : Torus d level,
        (‖diffVec pt‖ * ‖transVec pt‖ + ‖diffVec pt‖ * ‖torusColumn coup freq omegaM pt‖) ≤
        12 * (d : ℝ) * freq.im⁻¹ ^ 3 * Real.exp (-(rate * (rad : ℝ))) := by
      rw [Finset.sum_add_distrib]
      have hadd := add_le_add hcs_vv hcs_v
      have hrew : diffBound * freq.im⁻¹ + diffBound * freq.im⁻¹ =
          12 * (d : ℝ) * freq.im⁻¹ ^ 3 * Real.exp (-(rate * (rad : ℝ))) := by
        dsimp only [diffBound]
        ring
      exact le_trans hadd (le_of_eq hrew)
    have hmul := mul_le_mul_of_nonneg_left (le_trans hsum_le hsum_bound) (le_of_lt hfreq_pos)
    have hcancel : freq.im * (12 * (d : ℝ) * freq.im⁻¹ ^ 3 * Real.exp (-(rate * (rad : ℝ)))) =
        12 * (d : ℝ) * freq.im⁻¹ ^ 2 * Real.exp (-(rate * (rad : ℝ))) := by
      have h1 : freq.im * freq.im⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hfreq_pos)
      calc freq.im * (12 * (d : ℝ) * freq.im⁻¹ ^ 3 * Real.exp (-(rate * (rad : ℝ))))
          = 12 * (d : ℝ) * (freq.im * freq.im⁻¹) * freq.im⁻¹ ^ 2 *
              Real.exp (-(rate * (rad : ℝ))) := by ring
        _ = 12 * (d : ℝ) * freq.im⁻¹ ^ 2 * Real.exp (-(rate * (rad : ℝ))) := by
            rw [h1, mul_one]
    exact le_trans hmul (le_of_eq hcancel)
  have hlatt_mid : ‖latticeSum coup freq weight omega - midSum‖ ≤
      4 * freq.im⁻¹ * Real.exp (-(2 * rate * (rad : ℝ))) := by
    have hlatt_mid_eq : latticeSum coup freq weight omega - midSum =
        (freq.im : ℂ) *
          ((∑' site : Site d,
              weight site * ((‖green (hamiltonian coup omega) freq site 0‖ ^ 2 : ℝ) : ℂ)) -
            ∑ site ∈ AndersonAC.SolS9Inf.cubeFinset d rad,
              weight site * ((‖green (hamiltonian coup omega) freq site 0‖ ^ 2 : ℝ) : ℂ)) := by
      dsimp only [latticeSum, midSum]
      rw [← mul_sub, show (∑ pt : Torus d level,
          weight (rootRepresentative pt) * ((‖transVec pt‖ ^ 2 : ℝ) : ℂ)) =
          ∑ site ∈ AndersonAC.SolS9Inf.cubeFinset d rad,
            weight site * ((‖green (hamiltonian coup omega) freq site 0‖ ^ 2 : ℝ) : ℂ) from
          torus_midSum_eq_cubeSum coup freq omega weight]
    rw [hlatt_mid_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hfreq_pos]
    have htail_le := le_trans
      (lattice_minus_cube_norm_le coup omega freq weight hweight rad)
      (lattice_tail_sq_bound coup omega freq hfreq_pos hfreq_le rad)
    have hmul := mul_le_mul_of_nonneg_left htail_le (le_of_lt hfreq_pos)
    have hcancel : freq.im * (4 * freq.im⁻¹ ^ 2 * Real.exp (-(2 * rate * (rad : ℝ)))) =
        4 * freq.im⁻¹ * Real.exp (-(2 * rate * (rad : ℝ))) := by
      have h1 : freq.im * freq.im⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hfreq_pos)
      calc freq.im * (4 * freq.im⁻¹ ^ 2 * Real.exp (-(2 * rate * (rad : ℝ))))
          = 4 * (freq.im * freq.im⁻¹) * freq.im⁻¹ * Real.exp (-(2 * rate * (rad : ℝ))) := by ring
        _ = 4 * freq.im⁻¹ * Real.exp (-(2 * rate * (rad : ℝ))) := by rw [h1, mul_one]
    exact le_trans hmul (le_of_eq hcancel)
  have hscale : 4 * rad = sideLength level := (AndersonAC.SolS9Inf.root_cube_scale level hlevel).1
  have hscale_real : 4 * (rad : ℝ) = (sideLength level : ℝ) := by exact_mod_cast hscale
  have hexp_cmp : 1 / (32 * ((d : ℝ) + 1)) * freq.im * (sideLength level : ℝ) ≤
      rate * (rad : ℝ) := by
    rw [← hscale_real]
    have hrew : 1 / (32 * ((d : ℝ) + 1)) * freq.im * (4 * (rad : ℝ)) =
        (freq.im / (8 * ((d : ℝ) + 1))) * (rad : ℝ) := by
      have hden : 32 * ((d : ℝ) + 1) = 4 * (8 * ((d : ℝ) + 1)) := by ring
      rw [hden, one_div, mul_inv_rev, div_eq_mul_inv]
      have h4 : (4 : ℝ)⁻¹ * 4 = 1 := by norm_num
      calc (8 * ((d : ℝ) + 1))⁻¹ * (4 : ℝ)⁻¹ * freq.im * (4 * (rad : ℝ))
          = ((4 : ℝ)⁻¹ * 4) * (freq.im * (8 * ((d : ℝ) + 1))⁻¹ * (rad : ℝ)) := by ring
        _ = freq.im * (8 * ((d : ℝ) + 1))⁻¹ * (rad : ℝ) := by rw [h4, one_mul]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hrate_lb (Nat.cast_nonneg rad)
  let expTarget : ℝ := Real.exp (-(1 / (32 * ((d : ℝ) + 1)) * freq.im * (sideLength level : ℝ)))
  have hexpTarget_nonneg : 0 ≤ expTarget := Real.exp_nonneg _
  have hexp1 : Real.exp (-(rate * (rad : ℝ))) ≤ expTarget :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp2 : Real.exp (-(2 * rate * (rad : ℝ))) ≤ expTarget := by
    refine Real.exp_le_exp.mpr ?_
    have hrr : 0 ≤ rate * (rad : ℝ) := mul_nonneg (le_of_lt hrate_pos) (Nat.cast_nonneg rad)
    have h2 : rate * (rad : ℝ) ≤ 2 * rate * (rad : ℝ) := by
      have hrew : 2 * rate * (rad : ℝ) = rate * (rad : ℝ) + rate * (rad : ℝ) := by ring
      linarith
    linarith [hexp_cmp, h2]
  have hyinv : (1 : ℝ) ≤ freq.im⁻¹ := by
    have hmul : freq.im * 1 ≤ freq.im * freq.im⁻¹ := by
      rw [mul_one, mul_inv_cancel₀ (ne_of_gt hfreq_pos)]
      exact hfreq_le
    exact le_of_mul_le_mul_left hmul hfreq_pos
  have hyinv_sq : freq.im⁻¹ ≤ freq.im⁻¹ ^ 2 := by nlinarith [hyinv]
  have hyinv_sq_ge : (1 : ℝ) ≤ freq.im⁻¹ ^ 2 := by nlinarith [hyinv]
  have hyinv_p2_p4 : freq.im⁻¹ ^ 2 ≤ freq.im⁻¹ ^ 4 := by
    have hrew : freq.im⁻¹ ^ 4 = freq.im⁻¹ ^ 2 * freq.im⁻¹ ^ 2 := by ring
    nlinarith [hyinv_sq_ge]
  have hyinv_p1_p4 : freq.im⁻¹ ≤ freq.im⁻¹ ^ 4 := le_trans hyinv_sq hyinv_p2_p4
  have hside_pow : (1 : ℝ) ≤ (sideLength level : ℝ) ^ d := by
    have hnat : 1 ≤ sideLength level ^ d := by
      refine Nat.one_le_pow d (sideLength level) ?_
      change 0 < 4 ^ (20 * level)
      positivity
    exact_mod_cast hnat
  have hterm1 : ‖midSum - torusSum coup freq weight omegaM‖ ≤
      12 * (d : ℝ) * freq.im⁻¹ ^ 4 * expTarget := by
    calc ‖midSum - torusSum coup freq weight omegaM‖
        ≤ 12 * (d : ℝ) * freq.im⁻¹ ^ 2 * Real.exp (-(rate * (rad : ℝ))) := hmid_torus
      _ ≤ 12 * (d : ℝ) * freq.im⁻¹ ^ 4 * Real.exp (-(rate * (rad : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hyinv_p2_p4 (by positivity))
            (Real.exp_nonneg _)
      _ ≤ 12 * (d : ℝ) * freq.im⁻¹ ^ 4 * expTarget :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have hterm2 : ‖latticeSum coup freq weight omega - midSum‖ ≤
      4 * freq.im⁻¹ ^ 4 * expTarget := by
    calc ‖latticeSum coup freq weight omega - midSum‖
        ≤ 4 * freq.im⁻¹ * Real.exp (-(2 * rate * (rad : ℝ))) := hlatt_mid
      _ ≤ 4 * freq.im⁻¹ ^ 4 * Real.exp (-(2 * rate * (rad : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hyinv_p1_p4 (by positivity))
            (Real.exp_nonneg _)
      _ ≤ 4 * freq.im⁻¹ ^ 4 * expTarget :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  calc ‖latticeSum coup freq weight omega - torusSum coup freq weight omegaM‖
      = ‖(latticeSum coup freq weight omega - midSum) +
          (midSum - torusSum coup freq weight omegaM)‖ := congrArg norm (by ring)
    _ ≤ ‖latticeSum coup freq weight omega - midSum‖ +
          ‖midSum - torusSum coup freq weight omegaM‖ := norm_add_le _ _
    _ ≤ 4 * freq.im⁻¹ ^ 4 * expTarget + 12 * (d : ℝ) * freq.im⁻¹ ^ 4 * expTarget :=
        add_le_add hterm2 hterm1
    _ = (12 * (d : ℝ) + 4) * (1 * (freq.im⁻¹ ^ 4 * expTarget)) := by ring
    _ ≤ (16 * (d : ℝ)) * ((sideLength level : ℝ) ^ d * (freq.im⁻¹ ^ 4 * expTarget)) := by
        have hcoef : 12 * (d : ℝ) + 4 ≤ 16 * (d : ℝ) := by linarith
        have hfac : 1 * (freq.im⁻¹ ^ 4 * expTarget) ≤
            (sideLength level : ℝ) ^ d * (freq.im⁻¹ ^ 4 * expTarget) :=
          mul_le_mul_of_nonneg_right hside_pow (by positivity)
        exact mul_le_mul hcoef hfac (by positivity) (by positivity)
    _ = 16 * (d : ℝ) * (sideLength level : ℝ) ^ d * freq.im⁻¹ ^ 4 * expTarget := by ring

end AndersonDiffusion.Bridge
