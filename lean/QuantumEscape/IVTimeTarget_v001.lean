-- This file was changed from its original, see THIRD_PARTY.md.
module
public import QuantumEscape.IVRatio_v001
@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace IV.Time

open OAI.Anderson
open scoped Topology
variable {d : ℕ}
abbrev Packet (d : ℕ) := ℝ → ℝ → Measure (Site d)
def coord (i : Fin d) (x : Site d) := (x i : ℝ)
def D (P : Packet d) (l : ℝ) (i : Fin d) (v t : ℝ) := test (P l t) (coord i) v
def A (P : Packet d) (l : ℝ) (i : Fin d) (v : ℝ) (m : ℕ) :=
  average (D P l i v) (clock l m)

/-- The three limits compare one observable, with the same approximating
spectral measures in each of the three slots. -/
def SpectralLimit (P : Packet d) (l : ℝ) : Prop :=
  ∀ (i : Fin d) (v t T L : ℝ), 0 < t → t ≤ T → 1 ≤ L →
    ∃ (c : ℕ → ℝ) (ν : ℕ → Measure ℝ), (∀ n, IsFiniteMeasure (ν n)) ∧ (∀ n, 0 ≤ c n) ∧
    Tendsto (fun n => deficit (ν n) (c n) t) atTop (𝓝 (D P l i v t)) ∧
    Tendsto (fun n => average (deficit (ν n) (c n)) T) atTop (𝓝 (average (D P l i v) T)) ∧
    Tendsto (fun n => average (deficit (ν n) (c n)) (L*T)) atTop
      (𝓝 (average (D P l i v) (L*T)))

/-- The target for passing from a physical torus to the infinite packet.
β incorporates the integral of g² and the reciprocal normalization.
The energy probability is concentrated on the fixed window. -/
def EnergyLink (P : Packet d) (e : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ l : ℝ, 0 < l → l < δ → ∀ m : ℕ, 4*n0 l ≤ m → ∀ (i : Fin d) (v : ℝ),
    ∃ (k : Torus d m) (β : ℝ) (ν : Measure ℝ), IsProbabilityMeasure ν ∧
      (∀ᵐ E ∂ν, E ∈ window d e) ∧ Integrable (fun E => JG l E k) ν ∧
      a ≤ β ∧ β ≤ b ∧ |response l k - ratio l m v| ≤ ε ∧
      |A P l i v m - β * (∫ E, JG l E k ∂ν)| ≤ ε

def Abel (P : Packet d) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ l : ℝ, 0 < l → l < δ → ∀ m : ℕ, 4*n0 l ≤ m → ∀ (i : Fin d) (v : ℝ),
    c * ratio l m v - ε ≤ A P l i v m ∧ A P l i v m ≤ C * ratio l m v + ε

def ShellConclusion (P : Packet d) : Prop :=
  ∃ a b p δ : ℝ, 0 < a ∧ a < b ∧ 0 < p ∧ 0 < δ ∧
    ∀ l : ℝ, 0 < l → l < δ → ∀ t : ℝ, 41/l^8 ≤ t →
      p ≤ (P l t).real (shell coord (a * scale l t) (b * scale l t))

end IV.Time
