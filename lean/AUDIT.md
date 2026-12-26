# Kernel axiom audit

Lean reported dependencies for 18 distinct declarations in 18 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `DistinctAreas.abstract_main_sentence` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.abstract_widths_sentence` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.corollary_1_2_a` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.corollary_1_2_b` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.corollary_1_2_c` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.corollary_1_2_d` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.corollary_1_2_e` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.exists_finite_reduction` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.theorem_1_3_a` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.theorem_1_3_a_general` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.theorem_1_3_b` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.theorem_1_3_b_general` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.theorem_1_3_c_general` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.theorem_1_4` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.theorem_1_4_general` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.varifold_relation_of_weights` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `DistinctAreas.volume_sard_rough` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
