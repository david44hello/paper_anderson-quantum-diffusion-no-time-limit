-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.H1JointTarget_v001
public import QuantumEscape.H1Aggregate_v001
@[expose] public section
/- Adapted from Yao Xu, S9Fin/Basic.lean and Schur.lean,
anderson-ac-lean4 27247591f6ccabad193e530c2babcffe4fc7fd96, Apache-2.0. -/
open MeasureTheory AndersonAC.AgentS78 AndersonAC.S78
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace IV
open OAI.Anderson in
theorem periodicHamiltonian_isHermitian_proof (d m : ℕ) (coupling : ℝ)
    (ω : TorusConfiguration d m) : (periodicHamiltonian coupling ω).IsHermitian := by
  classical
  ext x y
  change star (periodicHamiltonian coupling ω y x) = periodicHamiltonian coupling ω x y
  have hplus (j : Fin d) : (x = y + torusBasisVector j) ↔
      (y = x - torusBasisVector j) := by
    constructor <;> intro h <;> simp [h]
  have hminus (j : Fin d) : (x = y - torusBasisVector j) ↔
      (y = x + torusBasisVector j) := by
    constructor <;> intro h <;> simp [h]
  have hstar (p : Prop) [Decidable p] (a b : ℂ) :
      star (if p then a else b) = if p then star a else star b := by
    split_ifs <;> rfl
  simp only [periodicHamiltonian, star_add, star_neg, star_sum, hstar,
    star_one, star_zero, Complex.star_def, hplus, hminus]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    exact add_comm _ _
  · by_cases h : x = y <;> simp [h, eq_comm]


theorem Trace.physical [AndersonAC.S78.Ratio] {d m : ℕ} {R : Trace d m} {F : Factors} {l : ℝ}
    (hl : 0 < l) (hn : R.P.n₀ = n0 l) (hu : R.P.u = u l) (ha : R.Analytic F) :
    R.Physical l := by
  classical
  filter_upwards [ha.1] with ω hx
  let S := OAI.Anderson.periodicHamiltonian l (trueConfig ω) - (R.E : ℂ) • 1
  have hH : S.IsHermitian :=
    (periodicHamiltonian_isHermitian_proof d m l _).sub (by simp [Matrix.IsHermitian])
  have hS : IsUnit S := by
    let U : Finset (Torus d m) := Finset.univ
    let e : U ≃ Torus d m := Equiv.ofBijective (fun x => x.val)
      ⟨Subtype.coe_injective,fun x => ⟨⟨x,Finset.mem_univ _⟩,rfl⟩⟩
    have hall : ∀ V : Finset (Torus d m), IsUnit
        ((trueShifted R.P.n₀ R.P.u R.E (trueConfig ω)).submatrix
        (fun i : V => i.val) (fun i : V => i.val)) := by
      by_contra h
      exact hx h
    have h := hall U
    have hc : OAI.Anderson.scaleCoupling (n0 l) (u l) = l := coupling hl
    rw [trueShifted,hn,hu,hc] at h
    exact (Matrix.isUnit_submatrix_equiv e e).mp (show IsUnit (S.submatrix e e) from h)
  refine ⟨hS,?_⟩
  intro A
  have H (k : Torus d m) := Compression.physical S hH hS (eta l m) (eta_pos hl m) A
    (wave k) (fun x => (AndersonAC.S3.character_norm_eq
      (d := d) (L := OAI.Anderson.sideLength m) k x).le)
  exact ⟨(H 0).1,fun k => (H k).2⟩

/-- The finite-volume result, on the actual completion event at one energy at a time.
There is no spectral, history, Fourier, mask or probability assumption. -/
theorem exact_physical_inputs (d : ℕ) (hd : 3 ≤ d) (e : ℝ) (he : e ∈ Set.Ioo (0:ℝ) (1/100)) :
    PhysicalInputs d e := by
  obtain ⟨F,c,ch,C,hc,hch,hC,q,hq,K,hK,h⟩ := exact_modes d hd e he
  refine ⟨F,c,ch,C,hc,hch,hC,q,hq,K,hK,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro _ l hl hlt E hE m hm
  obtain ⟨hcoupling,hη,hp,hu,hn,hPlan,hR⟩ := H l hl hlt E hE m hm
  refine ⟨hcoupling,hη,hp,hu,hn,hPlan,?_⟩
  intro P hn₀ hPu hf
  obtain ⟨hLaw,ρ,hρ,hmS,hb,hr,hfin,hx,hused,h2,ha,hmodes,hj,hs⟩ := hR P hn₀ hPu hf
  exact ⟨hLaw,ρ,hρ,hmS,hb,hr,hfin,hx,hused,h2,ha,hmodes,
    Trace.physical hl hn₀ hPu ha,hj,hs⟩

end IV
