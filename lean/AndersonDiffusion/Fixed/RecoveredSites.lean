-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonDiffusion.Fixed.TerminalRank
public import AndersonDiffusion.Fixed.Approx
public import AndersonAC.S78Moment.Geometry

/-!
# The terminal sites that can be recovered

`Z` are the terminal sites of an early stage and `A` are the sites that are active at the end. A
site of `Z` with the rank `n` is kept if all sites within the distance `2(n + 1)` belong to `A ∪ Z`.
The kept sites can be recovered as in Lemma 5.1. A site that is neither active nor kept is close to
a site that is lost after the early stage.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Fixed

open OAI.Anderson (Torus sideLength)
open AndersonAC.S78 (nnGraph)

variable {d m : ℕ}

theorem dist_step (x : Torus d m) (j : Fin d) :
    (nnGraph d m).dist x (x + Pi.single j 1) ≤ 1 ∧ (nnGraph d m).dist x (x - Pi.single j 1) ≤ 1 := by
  have key : ∀ y : Torus d m, (y = x + Pi.single j 1 ∨ y = x - Pi.single j 1) → (nnGraph d m).dist x y ≤ 1 := by
    intro y hy
    by_cases h : x = y
    · rw [h, SimpleGraph.dist_self]
      exact zero_le_one
    · have ha : (nnGraph d m).Adj x y := by
        unfold nnGraph
        rw [SimpleGraph.fromRel_adj]
        exact ⟨h, Or.inl ⟨j, hy⟩⟩
      exact (SimpleGraph.dist_eq_one_iff_adj.2 ha).le
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

theorem dist_successor (j₀ : Fin d) (x y : Torus d m) (h : y ∈ successors j₀ x) :
    (nnGraph d m).dist x y ≤ 2 := by
  have tri := fun w : Torus d m => (AndersonAC.SolS78.nnGraph_connected_proof (d := d) (m := m)).dist_triangle
    (u := x) (v := x + Pi.single j₀ 1) (w := w)
  have h1 := (dist_step x j₀).1
  rcases h with h | ⟨j, h | ⟨h, -⟩⟩
  · rw [h]
    omega
  · have h2 := (dist_step (x + Pi.single j₀ 1) j).1
    have h3 := tri y
    rw [← h] at h2
    omega
  · have h2 := (dist_step (x + Pi.single j₀ 1) j).2
    have h3 := tri y
    rw [← h] at h2
    omega

/-- The terminal sites that are kept. -/
noncomputable def keptSites (A Z : Finset (Torus d m)) (rank : Torus d m → ℕ) : Finset (Torus d m) := by
  classical
  exact (Z \ A).filter fun x => ∀ y, (nnGraph d m).dist x y ≤ 2 * (rank x + 1) → y ∈ A ∪ Z

theorem mem_keptSites (A Z : Finset (Torus d m)) (rank : Torus d m → ℕ) (x : Torus d m) :
    x ∈ keptSites A Z rank ↔
      (x ∈ Z ∧ x ∉ A) ∧ ∀ y, (nnGraph d m).dist x y ≤ 2 * (rank x + 1) → y ∈ A ∨ y ∈ Z := by
  unfold keptSites
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]

theorem kept_recoverable (j₀ : Fin d) {n : ℕ} (A Z : Finset (Torus d m)) (rank : Torus d m → ℕ)
    (hn : ∀ x ∈ Z, rank x ≤ n) (hdec : ∀ x ∈ Z, ∀ y ∈ successors j₀ x, y ∈ Z → rank y < rank x) :
    Recoverable j₀ n A (keptSites A Z rank) rank where
  disjoint := Finset.disjoint_right.2 fun x hx => ((mem_keptSites A Z rank x).1 hx).1.2
  bounded x hx := hn x ((mem_keptSites A Z rank x).1 hx).1.1
  closed x hx y hy := by
    obtain ⟨⟨hxZ, -⟩, hx⟩ := (mem_keptSites A Z rank x).1 hx
    have h2 := dist_successor j₀ x y hy
    by_cases hA : y ∈ A
    · exact Or.inl hA
    have hyZ : y ∈ Z := (hx y (by omega)).resolve_left hA
    have hr := hdec x hxZ y hy hyZ
    refine Or.inr ⟨(mem_keptSites A Z rank y).2 ⟨⟨hyZ, hA⟩, fun w hw => hx w ?_⟩, hr⟩
    have h3 := (AndersonAC.SolS78.nnGraph_connected_proof (d := d) (m := m)).dist_triangle
      (u := x) (v := y) (w := w)
    omega

/-- A site that is neither active nor kept is close to a site that is neither active nor early terminal. -/
theorem lost_near {n : ℕ} (A Z : Finset (Torus d m)) (rank : Torus d m → ℕ) (hn : ∀ x ∈ Z, rank x ≤ n)
    (i : Torus d m) (hA : i ∉ A) (hK : i ∉ keptSites A Z rank) :
    ∃ z, z ∉ A ∧ z ∉ Z ∧ (nnGraph d m).dist i z ≤ 2 * (n + 1) := by
  by_cases hZ : i ∈ Z
  · rw [mem_keptSites] at hK
    push Not at hK
    obtain ⟨y, hy, hyA, hyZ⟩ := hK ⟨hZ, hA⟩
    exact ⟨y, hyA, hyZ, hy.trans (by have := hn i hZ; omega)⟩
  · exact ⟨i, hA, hZ, by rw [SimpleGraph.dist_self]; omega⟩

end AndersonDiffusion.Fixed
