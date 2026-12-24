-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import AndersonAC.AgentS78Geo.TerminalMetric
public import AndersonDiffusion.Fixed.Recovery

/-!
# Chains of terminal sites are short

The lower bound (2.7) for the collapsed metric bounds the length of every chain of terminal sites
in which the first coordinate increases. For this reason the recovery of Lemma 5.1 ends after a
bounded number of steps.
-/

@[expose] public section
attribute [local instance] AndersonAC.S78.unitRatio

namespace AndersonDiffusion.Fixed

open OAI.Anderson (Torus sideLength)
open AndersonAC.S78 (nnGraph physicalDistance terminalDistance)
open AndersonAC.AgentS78Geo
  (pathCost_cons_cons' pathCost_singleton'
    terminalDistance_nonneg terminalDistance_le_of_chain)

/-- From `start` there is a chain of successors of the given length in the terminal set. -/
private def terminalChain {dimension scale : ℕ} (coordinate : Fin dimension)
    (terminals : Finset (Torus dimension scale)) :
    ℕ → Torus dimension scale → Prop
  | 0, start => start ∈ terminals
  | length + 1, start =>
      start ∈ terminals ∧
        ∃ following ∈ successors coordinate start,
          terminalChain coordinate terminals length following

/-- If chains of all lengths in a finite set start at a terminal site, then a chain of the largest
length starts there. -/
private theorem terminalChain_finset_sup {dimension scale : ℕ}
    (coordinate : Fin dimension) (terminals : Finset (Torus dimension scale))
    (start : Torus dimension scale) (start_mem : start ∈ terminals)
    (lengths : Finset ℕ)
    (all_chains : ∀ length ∈ lengths, terminalChain coordinate terminals length start) :
    terminalChain coordinate terminals (lengths.sup id) start := by
  classical
  revert all_chains
  induction lengths using Finset.induction_on with
  | empty =>
      intro all_chains
      simpa only [Finset.sup_empty, terminalChain] using start_mem
  | @insert length remaining length_not_mem inductionHypothesis =>
      intro all_chains
      have first_chain : terminalChain coordinate terminals length start :=
        all_chains length (Finset.mem_insert_self length remaining)
      have remaining_chain :
          terminalChain coordinate terminals (remaining.sup id) start :=
        inductionHypothesis (by
          intro other_length other_mem
          exact all_chains other_length (Finset.mem_insert_of_mem other_mem))
      rw [Finset.sup_insert]
      change terminalChain coordinate terminals (max length (remaining.sup id)) start
      rcases le_total length (remaining.sup id) with comparison | comparison
      · simpa only [max_eq_right comparison] using remaining_chain
      · simpa only [max_eq_left comparison] using first_chain

private theorem terminalChain_start_mem {dimension scale : ℕ}
    {coordinate : Fin dimension} {terminals : Finset (Torus dimension scale)}
    {length : ℕ} {start : Torus dimension scale}
    (chain : terminalChain coordinate terminals length start) :
    start ∈ terminals := by
  cases length with
  | zero => exact chain
  | succ length => exact chain.1

/-- Every successor advances the distinguished coordinate by one or two. -/
private theorem terminal_successor_coordinate {dimension scale : ℕ}
    (coordinate : Fin dimension) {start following : Torus dimension scale}
    (successor_mem : following ∈ successors coordinate start) :
    ∃ increment : ℕ, 1 ≤ increment ∧ increment ≤ 2 ∧
      following coordinate =
        start coordinate + (increment : ZMod (sideLength scale)) := by
  rcases successor_mem with direct |
      ⟨direction, forward | ⟨backward, different⟩⟩
  · refine ⟨1, by omega, by omega, ?_⟩
    rw [direct]
    simp
  · by_cases same : direction = coordinate
    · subst direction
      refine ⟨2, by omega, by omega, ?_⟩
      rw [forward]
      norm_num [Pi.single_apply, add_assoc]
    · refine ⟨1, by omega, by omega, ?_⟩
      rw [forward]
      simp [Pi.single_apply, same, Ne.symm same]
  · refine ⟨1, by omega, by omega, ?_⟩
    rw [backward]
    simp [Pi.single_apply, different, Ne.symm different]

private theorem terminal_unit_ne_zero {scale : ℕ}
    (side_bound : 2 ≤ sideLength scale) :
    (1 : ZMod (sideLength scale)) ≠ 0 := by
  intro equality
  have modulus_divides : (sideLength scale : ℤ) ∣ (1 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 1 (sideLength scale)).mp
      (by simpa using equality)
  have modulus_upper : (sideLength scale : ℤ) ≤ 1 :=
    Int.le_of_dvd (by norm_num) modulus_divides
  have modulus_lower : (2 : ℤ) ≤ (sideLength scale : ℤ) := by
    exact_mod_cast side_bound
  omega

private theorem terminal_nn_adj_add {dimension scale : ℕ}
    (coordinate : Fin dimension) (side_bound : 2 ≤ sideLength scale)
    (site : Torus dimension scale) :
    (nnGraph dimension scale).Adj site (site + Pi.single coordinate 1) := by
  change site ≠ site + Pi.single coordinate 1 ∧ _
  refine ⟨?_, Or.inl ⟨coordinate, Or.inl rfl⟩⟩
  intro equality
  have at_coordinate :
      site coordinate = site coordinate + (1 : ZMod (sideLength scale)) := by
    simpa using congrFun equality coordinate
  apply terminal_unit_ne_zero side_bound
  exact add_left_cancel
    (show site coordinate + (1 : ZMod (sideLength scale)) =
        site coordinate + 0 by
      simpa using at_coordinate.symm)

/-- A path of cost zero in the terminal set can be extended by one step of the recovery at its
start. -/
private theorem terminal_successor_prepend {dimension scale : ℕ}
    (coordinate : Fin dimension) (terminals : Finset (Torus dimension scale))
    (side_bound : 2 ≤ sideLength scale)
    {start following finish : Torus dimension scale}
    (start_mem : start ∈ terminals) (following_mem : following ∈ terminals)
    (successor_mem : following ∈ successors coordinate start)
    (remaining : List (Torus dimension scale))
    (remaining_chain : (following :: remaining).IsChain (nnGraph dimension scale).Adj)
    (remaining_last : (following :: remaining).getLast? = some finish)
    (remaining_cost : AndersonAC.S78.pathCost terminals (following :: remaining) = 0) :
    ∃ sites : List (Torus dimension scale),
      sites.IsChain (nnGraph dimension scale).Adj ∧
      sites.head? = some start ∧ sites.getLast? = some finish ∧
      AndersonAC.S78.pathCost terminals sites = 0 := by
  let middle : Torus dimension scale := start + Pi.single coordinate 1
  have first_adj : (nnGraph dimension scale).Adj start middle :=
    terminal_nn_adj_add coordinate side_bound start
  have first_cost : AndersonAC.SolS78.edgeCost terminals start middle = 0 := by
    simp [AndersonAC.SolS78.edgeCost, start_mem]
  have following_step :
      following = middle ∨ (nnGraph dimension scale).Adj middle following := by
    change following = middle ∨
      ∃ direction : Fin dimension,
        following = middle + Pi.single direction 1 ∨
          (following = middle - Pi.single direction 1 ∧ direction ≠ coordinate)
      at successor_mem
    rcases successor_mem with direct |
        ⟨direction, forward | ⟨backward, different⟩⟩
    · exact Or.inl direct
    · right
      rw [forward]
      exact terminal_nn_adj_add direction side_bound middle
    · right
      rw [backward]
      have reverse_adj :=
        terminal_nn_adj_add direction side_bound (middle - Pi.single direction 1)
      simpa only [sub_add_cancel] using reverse_adj.symm
  rcases following_step with same | second_adj
  · subst following
    refine ⟨start :: middle :: remaining, ?_, rfl, ?_, ?_⟩
    · simpa using And.intro first_adj remaining_chain
    · simpa using remaining_last
    · simp only [pathCost_cons_cons', first_cost, remaining_cost, zero_add]
  · have second_cost :
        AndersonAC.SolS78.edgeCost terminals middle following = 0 := by
      simp [AndersonAC.SolS78.edgeCost, following_mem]
    refine ⟨start :: middle :: following :: remaining, ?_, rfl, ?_, ?_⟩
    · simpa using And.intro first_adj (And.intro second_adj remaining_chain)
    · simpa using remaining_last
    · simp only [pathCost_cons_cons', first_cost, second_cost, remaining_cost, zero_add]

/-- A chain supplies both a controlled coordinate advance and a zero-cost graph path
to the same terminal endpoint. -/
private theorem terminalChain_data {dimension scale : ℕ}
    (coordinate : Fin dimension) (terminals : Finset (Torus dimension scale))
    (side_bound : 2 ≤ sideLength scale) :
    ∀ {length : ℕ} {start : Torus dimension scale},
      terminalChain coordinate terminals length start →
      ∃ finish : Torus dimension scale, finish ∈ terminals ∧
        ∃ advance : ℕ, length ≤ advance ∧ advance ≤ 2 * length ∧
          finish coordinate =
            start coordinate + (advance : ZMod (sideLength scale)) ∧
          ∃ sites : List (Torus dimension scale),
            sites.IsChain (nnGraph dimension scale).Adj ∧
            sites.head? = some start ∧ sites.getLast? = some finish ∧
            AndersonAC.S78.pathCost terminals sites = 0 := by
  intro length
  induction length with
  | zero =>
      intro start chain
      refine ⟨start, chain, 0, by omega, by omega, ?_,
        [start], ?_, rfl, rfl, ?_⟩
      · simp
      · simp
      · exact pathCost_singleton' terminals start
  | succ length inductionHypothesis =>
      intro start chain
      obtain ⟨start_mem, following, successor_mem, following_chain⟩ := chain
      have following_mem : following ∈ terminals :=
        terminalChain_start_mem following_chain
      obtain ⟨finish, finish_mem, advance, advance_lower, advance_upper,
        endpoint_coordinate, sites, sites_chain, sites_head, sites_last, sites_zero⟩ :=
        inductionHypothesis following_chain
      obtain ⟨increment, increment_lower, increment_upper, step_coordinate⟩ :=
        terminal_successor_coordinate coordinate successor_mem
      refine ⟨finish, finish_mem, increment + advance, by omega, by omega, ?_, ?_⟩
      · rw [endpoint_coordinate, step_coordinate, Nat.cast_add, add_assoc]
      · cases sites with
        | nil =>
            simp at sites_head
        | cons first remaining =>
            have first_eq : first = following := by
              simpa using sites_head
            subst first
            exact terminal_successor_prepend coordinate terminals side_bound
              start_mem following_mem successor_mem remaining
              sites_chain sites_last sites_zero

/-- An oriented nearest-neighbour step has an integer coordinate increment
between minus one and one. -/
private theorem terminal_direct_coordinate {dimension scale : ℕ}
    (coordinate : Fin dimension) {start finish : Torus dimension scale}
    (step : ∃ direction : Fin dimension,
      finish = start + Pi.single direction 1 ∨
        finish = start - Pi.single direction 1) :
    ∃ increment : ℤ, -1 ≤ increment ∧ increment ≤ 1 ∧
      finish coordinate =
        start coordinate + (increment : ZMod (sideLength scale)) := by
  obtain ⟨direction, forward | backward⟩ := step
  · by_cases same : direction = coordinate
    · subst direction
      refine ⟨1, by omega, by omega, ?_⟩
      rw [forward]
      simp
    · refine ⟨0, by omega, by omega, ?_⟩
      rw [forward]
      simp [Pi.single_apply, same, Ne.symm same]
  · by_cases same : direction = coordinate
    · subst direction
      refine ⟨-1, by omega, by omega, ?_⟩
      rw [backward]
      simp [sub_eq_add_neg]
    · refine ⟨0, by omega, by omega, ?_⟩
      rw [backward]
      simp [Pi.single_apply, same, Ne.symm same]

/-- The same coordinate bound holds for the undirected nearest-neighbour graph. -/
private theorem terminal_adj_coordinate {dimension scale : ℕ}
    (coordinate : Fin dimension) {start finish : Torus dimension scale}
    (adjacency : (nnGraph dimension scale).Adj start finish) :
    ∃ increment : ℤ, -1 ≤ increment ∧ increment ≤ 1 ∧
      finish coordinate =
        start coordinate + (increment : ZMod (sideLength scale)) := by
  change start ≠ finish ∧
    ((∃ direction : Fin dimension,
      finish = start + Pi.single direction 1 ∨
        finish = start - Pi.single direction 1) ∨
     (∃ direction : Fin dimension,
      start = finish + Pi.single direction 1 ∨
        start = finish - Pi.single direction 1)) at adjacency
  rcases adjacency.2 with direct | reverse
  · exact terminal_direct_coordinate coordinate direct
  · obtain ⟨increment, increment_lower, increment_upper, coordinate_eq⟩ :=
      terminal_direct_coordinate coordinate reverse
    refine ⟨-increment, by omega, by omega, ?_⟩
    rw [coordinate_eq, Int.cast_neg]
    simp [add_assoc]

/-- Along a walk the coordinate changes by an integer of absolute value at most the length of the
walk. -/
private theorem terminal_walk_coordinate {dimension scale : ℕ}
    (coordinate : Fin dimension) {start finish : Torus dimension scale}
    (walk : (nnGraph dimension scale).Walk start finish) :
    ∃ displacement : ℤ,
      -(walk.length : ℤ) ≤ displacement ∧ displacement ≤ (walk.length : ℤ) ∧
      finish coordinate =
        start coordinate + (displacement : ZMod (sideLength scale)) := by
  induction walk with
  | nil =>
      exact ⟨0, by simp, by simp, by simp⟩
  | cons adjacency remaining inductionHypothesis =>
      obtain ⟨increment, increment_lower, increment_upper, step_coordinate⟩ :=
        terminal_adj_coordinate coordinate adjacency
      obtain ⟨displacement, displacement_lower, displacement_upper,
        endpoint_coordinate⟩ := inductionHypothesis
      refine ⟨increment + displacement, ?_, ?_, ?_⟩
      · simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · rw [endpoint_coordinate, step_coordinate, Int.cast_add, add_assoc]

/-- The two ends of a list of neighbouring sites are connected in the graph. -/
private theorem terminal_chain_reachable {dimension scale : ℕ} :
    ∀ (sites : List (Torus dimension scale)) (start finish : Torus dimension scale),
      sites.IsChain (nnGraph dimension scale).Adj →
      sites.head? = some start →
      sites.getLast? = some finish →
      (nnGraph dimension scale).Reachable start finish := by
  intro sites
  induction sites with
  | nil =>
      intro start finish sites_chain sites_head sites_last
      simp at sites_head
  | cons first remaining inductionHypothesis =>
      intro start finish sites_chain sites_head sites_last
      have first_eq : first = start := by
        simpa using sites_head
      subst first
      cases remaining with
      | nil =>
          have finish_eq : start = finish := by
            simpa using sites_last
          subst finish
          exact ⟨SimpleGraph.Walk.nil⟩
      | cons following remaining =>
          have split_chain :
              (nnGraph dimension scale).Adj start following ∧
                (following :: remaining).IsChain (nnGraph dimension scale).Adj := by
            simpa using sites_chain
          have remaining_last :
              (following :: remaining).getLast? = some finish := by
            simpa using sites_last
          obtain ⟨remaining_walk⟩ :=
            inductionHypothesis following finish split_chain.2 rfl remaining_last
          exact ⟨SimpleGraph.Walk.cons split_chain.1 remaining_walk⟩

/-- Let `length ≤ limit`, and let the side of the torus be at least `4 limit + 8`. If the coordinate advances
by at least `length` and by at most `2 length`, then the graph distance of the two sites is at least `length`.
-/
private theorem terminal_coordinate_physical_lower {dimension scale : ℕ}
    (coordinate : Fin dimension)
    (limit : ℕ) (side_bound : 4 * limit + 8 ≤ sideLength scale)
    {length advance : ℕ} (length_bound : length ≤ limit)
    (advance_lower : length ≤ advance) (advance_upper : advance ≤ 2 * length)
    {start finish : Torus dimension scale}
    (coordinate_eq :
      finish coordinate = start coordinate + (advance : ZMod (sideLength scale)))
    (sites : List (Torus dimension scale))
    (sites_chain : sites.IsChain (nnGraph dimension scale).Adj)
    (sites_head : sites.head? = some start)
    (sites_last : sites.getLast? = some finish) :
    (length : ℝ) ≤ physicalDistance dimension scale start finish := by
  change (length : ℝ) ≤ ((nnGraph dimension scale).dist start finish : ℝ)
  by_contra not_lower
  have distance_short :
      (nnGraph dimension scale).dist start finish < length := by
    exact_mod_cast (lt_of_not_ge not_lower)
  have reachable :=
    terminal_chain_reachable sites start finish sites_chain sites_head sites_last
  obtain ⟨shortest, shortest_length⟩ :=
    reachable.exists_walk_length_eq_dist
  obtain ⟨displacement, displacement_lower, displacement_upper,
    endpoint_coordinate⟩ :=
    terminal_walk_coordinate coordinate shortest
  have walk_short : shortest.length < length := by
    omega
  have cast_eq :
      (displacement : ZMod (sideLength scale)) =
        (advance : ZMod (sideLength scale)) :=
    add_left_cancel (endpoint_coordinate.symm.trans coordinate_eq)
  have modulus_divides :
      (sideLength scale : ℤ) ∣ (advance : ℤ) - displacement := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub
      displacement (advance : ℤ) (sideLength scale)).mp
    simpa only [Int.cast_natCast] using cast_eq
  have walk_short_int : (shortest.length : ℤ) < (length : ℤ) := by
    exact_mod_cast walk_short
  have length_bound_int : (length : ℤ) ≤ (limit : ℤ) := by
    exact_mod_cast length_bound
  have advance_lower_int : (length : ℤ) ≤ (advance : ℤ) := by
    exact_mod_cast advance_lower
  have advance_upper_int : (advance : ℤ) ≤ 2 * (length : ℤ) := by
    exact_mod_cast advance_upper
  have side_bound_int :
      4 * (limit : ℤ) + 8 ≤ (sideLength scale : ℤ) := by
    exact_mod_cast side_bound
  have positive_difference : 0 < (advance : ℤ) - displacement := by
    omega
  have modulus_upper :
      (sideLength scale : ℤ) ≤ (advance : ℤ) - displacement :=
    Int.le_of_dvd positive_difference modulus_divides
  omega

/-- The two ends of a short chain have collapsed distance zero, and their graph distance is at least
the length of the chain. -/
private theorem terminalChain_endpoint {dimension scale : ℕ}
    (coordinate : Fin dimension) (terminals : Finset (Torus dimension scale))
    (limit : ℕ) (side_bound : 4 * limit + 8 ≤ sideLength scale)
    {length : ℕ} (length_bound : length ≤ limit)
    {start : Torus dimension scale}
    (chain : terminalChain coordinate terminals length start) :
    ∃ finish : Torus dimension scale, finish ∈ terminals ∧
      terminalDistance (nnGraph dimension scale) terminals start finish = 0 ∧
      (length : ℝ) ≤ physicalDistance dimension scale start finish := by
  obtain ⟨finish, finish_mem, advance, advance_lower, advance_upper,
    coordinate_eq, sites, sites_chain, sites_head, sites_last, sites_zero⟩ :=
    terminalChain_data coordinate terminals (by omega) chain
  refine ⟨finish, finish_mem, ?_, ?_⟩
  · apply le_antisymm
    · have distance_upper :=
        terminalDistance_le_of_chain (nnGraph dimension scale) terminals
          sites sites_chain sites_head sites_last
      simpa only [sites_zero, Nat.cast_zero] using distance_upper
    · exact terminalDistance_nonneg (nnGraph dimension scale) terminals start finish
  · exact terminal_coordinate_physical_lower coordinate limit side_bound
      length_bound advance_lower advance_upper coordinate_eq
      sites sites_chain sites_head sites_last

/-- If no chain has the length `limit`, the largest length of a chain that starts at a site is a
rank that decreases along the successors. -/
private theorem terminal_rank_of_no_chain {dimension scale : ℕ}
    (coordinate : Fin dimension) (terminals : Finset (Torus dimension scale))
    (limit : ℕ)
    (no_chain : ∀ start : Torus dimension scale,
      ¬ terminalChain coordinate terminals limit start) :
    ∃ rank : Torus dimension scale → ℕ,
      (∀ start ∈ terminals, rank start ≤ limit) ∧
      ∀ start ∈ terminals, ∀ following ∈ successors coordinate start,
        following ∈ terminals → rank following < rank start := by
  classical
  let lengths : Torus dimension scale → Finset ℕ := fun start =>
    (Finset.range (limit + 1)).filter
      (fun length => terminalChain coordinate terminals length start)
  let rank : Torus dimension scale → ℕ := fun start => (lengths start).sup id
  have rank_bound : ∀ start, rank start ≤ limit := by
    intro start
    change (lengths start).sup id ≤ limit
    apply Finset.sup_le
    intro length length_mem
    have length_lt : length < limit + 1 :=
      Finset.mem_range.mp (Finset.mem_filter.mp length_mem).1
    change length ≤ limit
    omega
  have rank_chain : ∀ start, start ∈ terminals →
      terminalChain coordinate terminals (rank start) start := by
    intro start start_mem
    change terminalChain coordinate terminals ((lengths start).sup id) start
    apply terminalChain_finset_sup coordinate terminals start start_mem (lengths start)
    intro length length_mem
    exact (Finset.mem_filter.mp length_mem).2
  refine ⟨rank, (fun start _ => rank_bound start), ?_⟩
  intro start start_mem following successor_mem following_mem
  have following_rank_ne : rank following ≠ limit := by
    intro rank_eq
    apply no_chain following
    rw [← rank_eq]
    exact rank_chain following following_mem
  have following_rank_lt : rank following < limit := by
    have following_bound := rank_bound following
    omega
  have extended_chain :
      terminalChain coordinate terminals (rank following + 1) start :=
    ⟨start_mem, following, successor_mem, rank_chain following following_mem⟩
  have extended_mem : rank following + 1 ∈ lengths start := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, extended_chain⟩
    omega
  have extended_le : rank following + 1 ≤ rank start := by
    exact Finset.le_sup (f := id) extended_mem
  omega

/-- Let `0 ≤ ℓ` and `2ℓ < n`, and let the side of the torus be at least `4n + 8`. If the collapsed metric
satisfies the lower bound (2.7) with the loss `ℓ`, there is a rank on the terminal sites `T` that is at most
`n` and decreases along the successors of the recovery. -/
theorem terminal_rank {d m : ℕ} (j₀ : Fin d) (T : Finset (Torus d m)) (ℓ : ℝ) (n : ℕ) (hℓ : 0 ≤ ℓ)
    (hn : 2 * ℓ < n) (hL : 4 * n + 8 ≤ sideLength m)
    (hmetric : ∀ x y : Torus d m, physicalDistance d m x y / 2 - ℓ ≤ terminalDistance (nnGraph d m) T x y) :
    ∃ rank : Torus d m → ℕ, (∀ x ∈ T, rank x ≤ n) ∧
      ∀ x ∈ T, ∀ y ∈ successors j₀ x, y ∈ T → rank y < rank x := by
  apply terminal_rank_of_no_chain j₀ T n
  intro start chain
  obtain ⟨finish, _finish_mem, collapsed_zero, distance_lower⟩ :=
    terminalChain_endpoint j₀ T n hL (Nat.le_refl n) chain
  have metric_bound := hmetric start finish
  rw [collapsed_zero] at metric_bound
  linarith

end AndersonDiffusion.Fixed
