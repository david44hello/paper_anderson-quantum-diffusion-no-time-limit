-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVPairs_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time
open scoped Matrix ComplexConjugate Topology NNReal
open IV.Compression
namespace Pairs

open OAI.Anderson
variable {d : ℕ}

/-- Finite weighted sample of true Hamiltonians at one torus frequency. -/
structure Sample (d : ℕ) where
  m : ℕ
  k : Torus d m
  n : ℕ
  ω : Fin n → TorusConfiguration d m
  a : Fin n → ℝ
  pos : ∀ i, 0 ≤ a i
  mass : ∑ i, a i = 1

def traceD (g : ℝ → ℝ) (l : ℝ) (V : Sample d) (t : ℝ) : ℝ :=
  ∑ i, V.a i * matrixD (periodicHamiltonian l (V.ω i))
    (periodicHamiltonian_isHermitian_proof d V.m l _) g (wave V.k) t

theorem trace_rep {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (l : ℝ) (V : Sample d) :
    Rep (traceD g l V) := by
  refine sum Finset.univ (fun i t => V.a i *
    matrixD (periodicHamiltonian l (V.ω i)) (periodicHamiltonian_isHermitian_proof d V.m l _)
    g (wave V.k) t) ?_
  intro i
  exact mul (matrix_rep _ _ hg _) (V.pos i)

/-- The remaining fixed-time comparison in terms of finite traces only.
The same sample and mode must approximate all three quantities. -/
def TraceLimit (d : ℕ) (g : ℝ → ℝ) (l : ℝ) : Prop :=
  ∀ (i : Fin d) (v t T L : ℝ), 0 < t → t ≤ T → 1 ≤ L →
    ∃ V : ℕ → Sample d,
    Tendsto (fun n => traceD g l (V n) t) atTop (𝓝 (D (packet d g) l i v t)) ∧
    Tendsto (fun n => average (traceD g l (V n)) T) atTop (𝓝 (average (D (packet d g) l i v) T)) ∧
    Tendsto (fun n => average (traceD g l (V n)) (L*T)) atTop
      (𝓝 (average (D (packet d g) l i v) (L*T)))

theorem spectral_of_trace {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) {l : ℝ}
    (h : TraceLimit d g l) : SpectralLimit (packet d g) l := by
  intro i v t T L ht hT hL
  obtain ⟨V,hD,hA,hB⟩ := h i v t T L ht hT hL
  choose c ν hc hν he using (fun n => trace_rep hg l (V n))
  simp_rw [he] at hD hA hB
  exact ⟨c,ν,hν,hc,hD,hA,hB⟩

theorem of_traces (hd : 3 ≤ d) {e : ℝ} (he : e ∈ Set.Ioo (0:ℝ) (1/100))
    {g : ℝ → ℝ} (hc : Continuous g) (hg : ∀ x, 0 ≤ g x) (hb : ∀ x, |g x| ≤ 1)
    (hE : EnergyLink (packet d g) e) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ l, 0 < l → l < δ → TraceLimit d g l) : TheoremIV d :=
  of_dynamics hd he ⟨g,hc,hb,hE,δ,hδ,fun l hl hs => spectral_of_trace hg (h l hl hs)⟩


end Pairs
end IV.Time
