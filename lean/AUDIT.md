# Kernel axiom audit

Lean reported dependencies for 82 distinct declarations in 81 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `AndersonAC.Blueprint.paperTheorem_blueprint` | 81 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Bridge.band_ac` | 81 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Bridge.damped_walk` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Fixed.abel_quantiles` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Fixed.abel_scale` | 67 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Fixed.energy_mean` | 66 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Fixed.excess_energy` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Fixed.kept_of_run` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Fixed.local_recovery` | 62 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Fixed.recovery_approx` | 63 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.IsLaw.exists_quantile` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Shells.align_energy` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Shells.coarea_real` | 83 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Shells.shell_disintegration` | 83 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Shells.shell_regularity` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Walk.grid_average_limit` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Walk.row_from_forms` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Walk.row_limit_of_damped` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Walk.symbol_quadratic` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Walk.transfer_matrix` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.Walk.walk_limit` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.commutator_comparison` | 76 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.conductivity_lorentzian` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.current_measure_existsUnique` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_1_1_hamiltonian` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_2_10` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_2_11` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_2_13_step` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_2_1_schedule` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_3_1_symbol` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_3_8_step` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_3_9` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_4_1_plancherel` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_4_2_filter_replacement` | 52 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_4_4_laplace` | 59 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_4_5_truncation` | 61 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_6_1` | 72 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.eq_7_2_ballistic` | 79 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.evolution_group` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.exponentials_dense` | 60 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.fourth_moment` | 78 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.free_spectral` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.hamiltonian_selfAdjoint` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.kubo_identity` | 77 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_2_2_series_decay` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_3_2_1_recursion` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_3_2_2` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_3_2_3` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_1_1_mass` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_1_1_operator` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_1_2` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_3` | 53 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_4_1` | 54 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_4_2` | 55 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_4_3` | 56 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_4_4` | 57 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_4_4_5` | 58 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.lemma_5_2_identity` | 64 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.mass_positive` | 71 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_3_3_lorentzian` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_3_3_second_derivative` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_3_4_1` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_3_4_2_decay` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_5_4_damping` | 69 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.prop_5_4_hs_comparison` | 70 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.remark_1_2_no_ballistic` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.resolvent_inverse` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.resolvent_shift` | 75 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.sweep_ratios` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.theorem_1_1` | 2, 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.theorem_1_1_uniform` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.theorem_1_2_1_quantiles` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.theorem_1_2_corollary_6_1` | 4, 5, 7, 8, 9, 10, 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.thm_1_2_1_cesaro` | 68 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.thm_1_2_2` | 73 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.thm_1_2_3_drude` | 80 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.trace_cyclic` | 74 | `Classical.choice`, `Quot.sound`, `propext` |
| `AndersonDiffusion.velocity_commutator` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `IV.Time.Limit.exact_theorem_IV` | 82 | `Classical.choice`, `Quot.sound`, `propext` |
| `IV.active_tails` | 65 | `Classical.choice`, `Quot.sound`, `propext` |
| `IV.every_eta` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `IV.exact_every_damping` | 25, 27, 34, 35 | `Classical.choice`, `Quot.sound`, `propext` |
