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
Statement and section numbers refer to the [arXiv v2 PDF](https://arxiv.org/pdf/2303.08904v2).
Definition 1's labeled transition system and initially enabled actions use `SetRel` and `SetRel.initActions` from PaperLib; its lifting to sets is `Papers.arxiv_2303_08904.setStep` in `Papers/arxiv_2303_08904/Main.lean`.

### Where to start

- For the named notions in Proposition 1 and Figure 3, start in [Spectrum/](Papers/arxiv_2303_08904/Spectrum/); these proofs use labeled transitions, formula satisfaction, and prices, not games or strategies.
- [Logic.lean](Papers/arxiv_2303_08904/Logic.lean) and [Language.lean](Papers/arxiv_2303_08904/Language.lean) provide the shared formula and bounded-language definitions.
- For Theorem 1, [Soundness.lean](Papers/arxiv_2303_08904/Soundness.lean) goes from wins to distinguishing formulas and [Completeness.lean](Papers/arxiv_2303_08904/Completeness.lean) proves the converse and combines them; [Clever.lean](Papers/arxiv_2303_08904/Clever.lean) proves Theorem 2.

### Paper correspondence

| Paper | Formalization |
| --- | --- |
| Definitions 2–3 | Finite-width Hennessy–Milner syntax, satisfaction, distinction, and language preorders in `Logic.lean` |
| Definitions 4–5 | Finite formula prices in `Logic.lean` and extended budgets in `Language.lean` |
| Example 2 | Both stated prices are proved in `Logic.lean` |
| Definition 6, Proposition 2 | Updates used by the spectroscopy game and their pointwise decrease, monotonicity, and legality properties in `Game.lean` |
| Definition 10 | Spectroscopy game positions and all six kinds of moves in `Game.lean` |
| Proposition 3 | Upward closure of well-founded attacker-winning strategy trees in `Game.lean` |
| Lemma 1 | Bisimilarity is equivalent to defender safety and to the absence of an unlimited-energy attacker win, for arbitrary process types, in `Completeness.lean` |
| Section 3.1 | Existence and finiteness of minimal winning budgets in `Game.lean` |
| Lemma 5 (Distinction completeness) | `Formula.winning_price` proves every finite-width distinguishing formula yields a game win at its exact price, without finiteness assumptions |
| Section 3.3, direct alternative to Lemmas 2–4 | `Winning.boundedDistinction_imageFinite` constructs a finite-width distinction within all six bounds on image-finite systems with finite initial opponent sets; `minimalWinning_realized_imageFinite` gives a distinction of exactly the stated price for every minimal winning budget |
| Proposition 1, enabledness and traces (E, T) | [Traces.lean](Papers/arxiv_2303_08904/Spectrum/Traces.lean): inclusion of enabled actions and executable traces |
| Proposition 1, failures, readiness, impossible and possible futures (F, R, IF, PF) | [Futures.lean](Papers/arxiv_2303_08904/Spectrum/Futures.lean): after a trace, a single reachable state must realize the refusal set, ready set, impossible future, or possible future, respectively; image-finiteness suffices even for infinite test sets |
| Proposition 1, revivals (RV) | [Revivals.lean](Papers/arxiv_2303_08904/Spectrum/Revivals.lean): `(∞, 2, 1, 0, 1, 1)` characterizes inclusion of revival triples and deadlock traces on image-finite systems; one endpoint must both refuse the set and enable the offered action |
| Proposition 1, failure and readiness traces (FT, RT) | [DecoratedTraces.lean](Papers/arxiv_2303_08904/Spectrum/DecoratedTraces.lean): `failureTrace_preorder_iff` and `readinessTrace_preorder_iff` characterize trace inclusion with a refusal set or an exact ready set at each state on a single finite execution, on image-finite systems |
| Proposition 1, simulation and bisimulation (1S, B) | [Simulation.lean](Papers/arxiv_2303_08904/Spectrum/Simulation.lean): on image-finite systems, the positive-language preorder is simulation and the unrestricted preorder is bisimilarity |
| Proposition 1, ready simulation (RS) | [ReadySimulation.lean](Papers/arxiv_2303_08904/Spectrum/ReadySimulation.lean): the Figure 3 budget `(∞, ∞, ∞, ∞, 1, 1)` characterizes simulation preserving enabled actions at every related pair, on image-finite systems |
| Proposition 1, two-nested simulation (2S) | [NestedSimulation.lean](Papers/arxiv_2303_08904/Spectrum/NestedSimulation.lean): one negation characterizes two-nested simulation; the proof also covers iterated reverse-simulation preorders |
| Simulation game | `simulated_iff_no_winning_simulation` characterizes simulation by the game for arbitrary process types |
| Theorem 1 | `spectroscopy_correctness` proves both directions for every budget on finite systems; `spectroscopy_correctness_imageFinite` extends the result to image-finite systems |
| Theorem 1, conjunction depth at most one | `spectroscopy_correctness_depth_le_one` needs no finiteness hypothesis for these budgets, including the trace and enabledness coordinates |
| Definition 12 and Theorem 2 (Correctness of cleverness) | `clever_spectroscopy_correctness` in `Clever.lean` proves that restricting challenges to the four enabled-action splits preserves wins at the same budget under the paper's three coordinate conditions, for arbitrary transition systems and initial opponent sets |
| Infinite branching | `infiniteBranching_counterexample` and `infiniteBranching_simulation_counterexample` exhibit a winning position that cannot be distinguished by any finite-width formula |

### Deviations and open coverage

**Representation (Definitions 2 and 5).** Conjunctions are represented by finite indexed families, with a Boolean indicating whether each clause is negated.
The fourth price coordinate is computed as the maximum of the pairwise minima of positive clause depths; `secondPositiveDepth_eq` proves that this agrees with removing any one maximal positive clause.
Indices may contain duplicate clauses, which can change the price, so this representation does not identify conjunctions differing only by repeated identical clauses.

**Strategies (Definitions 8–9).** The winning predicate uses well-founded strategy trees and forbids illegal energy updates.
Defender safety is formulated as a position invariant; its equivalence to history-based strategies and plays has not been proved.
**Proof route (Definition 11, Lemmas 2–4).** The extraction proof constructs distinguishing formulas directly, without formalizing the paper's separate strategy-formula predicate: it takes one signed clause per ordinary answer and one shared positive clause for the entire nonempty revival set.

**Proof route (Theorem 2).** The clever game reuses the full game's winning trees and energy updates.
When the two positive depth bounds agree, no revival is needed; when ordinary positive and negative clauses have observation depth at most one, their wins transfer to any pair exhibiting the same direction of enabled-action mismatch.
This proves correctness of the restriction without assuming that winning strategies avoid consecutive conjunctions.

**Representation (Proposition 1, RV).** The endpoint test uses an optional offered action, so it also expresses failures with no offer.
`revivalObservations_subset_iff` proves that this gives exactly the preorder obtained from ordinary revival triples and deadlock traces.

**Representation (Proposition 1, FT and RT).** A decorated trace has one set before each action and one final set; it may contain no actions.
Failure observations can use the empty refusal to leave a state untested; readiness observations record its exact enabled set.
The proofs allow infinite observation sets without introducing infinite formulas: at each step, one mismatching action per incompatible candidate state suffices, and image-finiteness keeps the set of candidates finite.

**Open coverage, not manuscript errors.** All named rows of Figure 3 now have game-independent characterizations.
The strategy correspondences noted above and Section 4's algorithm and complexity results remain open.

### Manuscript scope: finite width and infinite branching

Proposition 1 concerns finite systems; the infinite-branching example is not a counterexample to it.
What fails on arbitrary systems is the inference from a game win to a *finite-width* distinguishing formula.
In the example, only the left root has a `start` successor enabling every numbered action; each right successor enables just a finite prefix.
Lean verifies both the game win at `(2, 2, 1, 1, 0, 0)` and the satisfaction test for the countable witness `⟨start⟩ (⋀ k : ℕ, ⟨k⟩ true)` (`infiniteBranching_countable_witness`).

For an infinite cardinal `κ` bounding the number of successors per action, opponent sets reached from a singleton have size at most `κ`, so width `≤ κ` accommodates the conjunction over opponents.
The fourth price coordinate does not require a deepest positive clause: a bound `b` permits at most one positive clause deeper than `b` (`pairwise_depth_bound_iff_exception`), precisely the clause the attacker can reserve for revival.
Taking suprema in `ℕ∞`, including the supremum of pairwise minima for that coordinate, gives the indicated witness the same price as the game win; this price calculation and the general infinitary correspondence are not formalized here.
