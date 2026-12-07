# Formalization of `arXiv:2303.08904v2`

## Source & Attribution

- **Title:** *Process Equivalence Problems as Energy Games*
- **Author:** Benjamin Bisping
- **Copyright:** Copyright © 2023 Benjamin Bisping.
- **Source:** <https://arxiv.org/abs/2303.08904> (`arXiv:2303.08904v2`); DOI: <https://doi.org/10.1007/978-3-031-37706-8_5>.
- **Source paper license:** [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/).
- **Disclaimer:** The paper is provided without warranties; see the [license terms](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation:** This is an AI-generated Lean formalization adapted from the paper; no endorsement by the author is implied.
- **Formalization license:** Apache-2.0.

## Formalization Notes

This package is incomplete and is not ready for submission.
Definition 1's labeled transition system and initially enabled actions use `SetRel` and `SetRel.initActions` from PaperLib; its lifting to sets is `Papers.arxiv_2303_08904.setStep` in `Papers/arxiv_2303_08904/Main.lean`.

| Paper | Formalization |
| --- | --- |
| Definitions 2–3 | Finite-width Hennessy–Milner syntax, satisfaction, distinction, and language preorders in `Logic.lean` |
| Definitions 4–5 | Extended budgets and finite formula prices in `Logic.lean` and `Game.lean` |
| Example 2 | Both stated prices are proved in `Logic.lean` |
| Definition 6, Proposition 2 | Updates used by the spectroscopy game and their pointwise decrease, monotonicity, and legality properties in `Game.lean` |
| Definition 10 | Spectroscopy game positions and all six kinds of moves in `Game.lean` |
| Proposition 3 | Upward closure of well-founded attacker-winning strategy trees in `Game.lean` |
| Lemma 1 | Bisimilarity is equivalent to defender safety and to the absence of an unlimited-energy attacker win, for arbitrary process types, in `Completeness.lean` |
| Section 3.1 | Existence and finiteness of minimal winning budgets in `Game.lean` |
| Section 3.2, distinction completeness | `Formula.winning_price` proves every finite-width distinguishing formula yields a game win at its exact price, without finiteness assumptions |
| Section 3.2, distinction soundness | On image-finite systems, winning trees with finite initial opponent sets give unpriced distinctions; wins without negation energy give positive distinctions, in `Soundness.lean` |
| Proposition 1, trace coordinate | `trace_preorder_iff_trace_inclusion` identifies the bounded-language preorder with finite trace inclusion in `Completeness.lean` |
| Proposition 1, enabledness coordinate | `enabledness_preorder_iff` identifies the bounded-language preorder with inclusion of initially enabled actions in `Completeness.lean` |
| Proposition 1, simulation coordinate | `simulation_language_iff_positive` identifies the language as positive Hennessy–Milner logic, and `simulation_preorder_iff_simulated_imageFinite` characterizes its preorder by simulation on image-finite systems |
| Simulation game | `simulated_iff_no_winning_simulation` characterizes simulation by the game for arbitrary process types |
| Theorem 3.1 | `spectroscopy_correctness_depth_le_one` proves the result for all budgets with conjunction coordinate at most one, including the trace and enabledness coordinates, without finiteness assumptions; `spectroscopy_correctness_simulation_imageFinite` and `spectroscopy_correctness_top_imageFinite` prove the simulation and all-infinite instances on image-finite systems |
| Theorem 3.1, no negation | `spectroscopy_correctness_no_negation_imageFinite` also covers budgets with unrestricted positive coordinates, zero negation depth, and any negative-observation coordinate |
| Theorem 3.1, general case | `preorder_of_no_minimal_winning_below` proves one direction for all budgets; `spectroscopy_correctness_of_soundness` reduces the remaining direction to price-bounded game soundness |
| Infinite branching | `infiniteBranching_counterexample` and `infiniteBranching_simulation_counterexample` exhibit a winning position that cannot be distinguished by any finite-width formula |

Conjunctions are represented by finite indexed families, with a Boolean indicating whether each clause is negated.
The fourth price coordinate is computed as the maximum of the pairwise minima of positive clause depths; `secondPositiveDepth_eq` proves that this agrees with removing any one maximal positive clause.
Indices may contain duplicate clauses, which can change the price, so this representation does not identify conjunctions differing only by repeated identical clauses.

The winning predicate uses well-founded strategy trees and forbids illegal energy updates.
Defender safety is formulated as a position invariant; its equivalence to history-based strategies and plays has not been proved.
General price-bounded soundness remains unproved.
Other named spectrum preorder characterizations, the clever game, algorithm, and complexity results remain to be formalized.

### Infinite-branching caveat

The paper defines finite-width conjunctions, but its price-completeness lemma and distinction-soundness lemma are stated without an explicit finiteness hypothesis.
In `InfiniteBranching.lean`, two roots are equivalent for every finite-width formula, although the attacker wins from the first against the second at the finite budget `(2, 2, 1, 1, 0, 0)`.
Both roots can transition to every finite approximant; the first can additionally transition to a limit that enables every numbered action, while approximant `n` enables only actions numbered below `n`.
The defender's opponent set after the start action is infinite, as proved by `infiniteBranching_right_successors_infinite`, allowing the attacker to choose a different missing action for each approximant.
In particular, `limit_not_distinguishable_from_approximants` proves that no finite-width formula simultaneously separates the limit from all approximants.
Thus, under the formalized strategy-tree interpretation, the unrestricted game-to-finite-width-language correspondence fails, including at the simulation coordinate.
The paper's strategy-formula definition and its history-based winning strategies have not been independently formalized here, so the counterexample does not by itself identify which individual strategy-formula lemma fails under the paper's exact definitions.
Proposition 1 explicitly concerns finite systems and is not contradicted by this example.
Image-finiteness and finite initial opponent sets suffice for the unpriced extraction proved here, and image-finiteness suffices for the simulation and all-infinite coordinate results; this is not yet a proof of price-bounded soundness for arbitrary budgets.
