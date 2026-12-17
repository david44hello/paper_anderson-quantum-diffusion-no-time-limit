# Kernel axiom audit

Lean reported dependencies for 54 distinct declarations in 54 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 11.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `AndersonDiffusion.commutator_comparison` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.conductivity_lorentzian` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.current_measure_existsUnique` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_1_1_hamiltonian` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_2_10` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_2_11` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_2_13_step` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_2_1_schedule` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_3_1_symbol` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_3_8_step` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_3_9` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_4_1_plancherel` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_4_2_filter_replacement` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_4_4_laplace` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_4_5_truncation` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_6_1` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_7_2_ballistic` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.evolution_group` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.exponentials_dense` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.fourth_moment` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.free_spectral` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.hamiltonian_selfAdjoint` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.kubo_identity` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_2_2_series_decay` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_3_2_1_recursion` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_3_2_2` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_3_2_3` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_1_1_mass` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_1_1_operator` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_1_2` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_3` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_4_1` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_4_2` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_4_3` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_4_4` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_4_5` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_5_2_identity` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.mass_positive` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_3_3_lorentzian` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_3_3_second_derivative` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_3_4_1` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_3_4_2_decay` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_5_4_damping` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_5_4_hs_comparison` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.resolvent_inverse` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.resolvent_shift` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.sweep_ratios` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.thm_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.thm_1_2_1_cesaro` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.thm_1_2_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.thm_1_2_3_conductivity` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.thm_1_2_3_drude` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.trace_cyclic` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.velocity_commutator` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
