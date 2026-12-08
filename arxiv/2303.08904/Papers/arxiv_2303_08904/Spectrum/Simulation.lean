module

/- Released under Apache 2.0 license as described in the file LICENSE. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bisping, "Process Equivalence
   Problems as Energy Games", arXiv:2303.08904 (v2), https://arxiv.org/abs/2303.08904, DOI:
   https://doi.org/10.1007/978-3-031-37706-8_5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08904.Language
import Mathlib.Tactic.FinCases

namespace Papers.arxiv_2303_08904

public section

universe u v

variable {Action : Type u} {Process : Type v}

/-- Closure under observations and finite positive conjunctions makes the preorder a simulation. -/
theorem languagePreorder_is_simulation (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (L : Set (Formula Action))
    (observe : ∀ a φ, φ ∈ L → Formula.observe a φ ∈ L)
    (conj : ∀ n f, (∀ i, f i ∈ L) → Formula.conj n (fun _ => false) f ∈ L) :
    SetRel.IsSimulation T T {pq | languagePreorder T L pq.1 pq.2} := by
  classical
  intro p q related a p' step
  by_contra noMatch
  let Q : Set Process := {q' | (q, q') ∈ T a}
  have different : ∀ q' ∈ Q, ∃ φ ∈ L, φ.distinguishes T p' q' := by
    intro q' step'
    have notRelated : ¬ languagePreorder T L p' q' := by
      intro h
      exact noMatch ⟨q', step', h⟩
    rw [languagePreorder_iff] at notRelated
    push Not at notRelated
    exact notRelated
  obtain ⟨φ, bound, hp, hn⟩ :=
    Formula.finite_distinguish_of T (· ∈ L) conj p' Q (imageFinite a q) different
  have sat := (languagePreorder_iff T _ p q).1 related (.observe a φ)
    (observe a φ bound) ⟨p', step, hp⟩
  obtain ⟨q', step', sat'⟩ := sat
  exact hn q' step' sat'

/-- Every Hennessy–Milner formula is invariant under labeled bisimulation. -/
theorem Formula.satisfies_bisimulation (T : Action → SetRel Process Process)
    (B : SetRel Process Process) (hB : SetRel.IsLabeledBisimulation T T B)
    (φ : Formula Action) {p q : Process} (hpq : (p, q) ∈ B) :
    φ.satisfies T p ↔ φ.satisfies T q := by
  induction φ generalizing p q with
  | observe a φ ih =>
      constructor
      · rintro ⟨p', step, sat⟩
        obtain ⟨q', step', related⟩ := hB.1.step hpq step
        exact ⟨q', step', (ih related).1 sat⟩
      · rintro ⟨q', step, sat⟩
        obtain ⟨p', step', related⟩ := hB.2.step hpq step
        exact ⟨p', step', (ih related).2 sat⟩
  | conj n negative clauses ih =>
      constructor <;> intro sat i
      · have heq := ih i hpq
        cases h : negative i <;> simpa [h, heq] using sat i
      · have heq := ih i hpq
        cases h : negative i <;> simpa [h, heq] using sat i

/-- The simulation coordinate from the paper's spectrum. -/
@[expose] def simulationBudget : Budget := ![⊤, ⊤, ⊤, ⊤, 0, 0]

/-- The simulation coordinate selects exactly the positive Hennessy–Milner fragment. -/
theorem simulation_language_iff_positive (φ : Formula Action) :
    φ ∈ boundedLanguage simulationBudget ↔ φ.positive := by
  constructor
  · intro h
    have h5 := h 5
    have zero : φ.price 5 = 0 := by
      simpa [priceBudget, simulationBudget] using h5
    exact φ.positive_of_price_zero zero
  · intro positive
    obtain ⟨h4, h5⟩ := φ.positive_price positive
    intro k
    fin_cases k <;> simp [priceBudget, simulationBudget, h4, h5]

/-- Positive formulas are preserved by simulation, without finiteness assumptions. -/
theorem Formula.satisfies_simulation (T : Action → SetRel Process Process)
    (S : SetRel Process Process) (sim : SetRel.IsSimulation T T S)
    (φ : Formula Action) (positive : φ.positive) {p q : Process} (related : (p, q) ∈ S)
    (sat : φ.satisfies T p) : φ.satisfies T q := by
  induction φ generalizing p q with
  | observe a φ ih =>
      obtain ⟨p', step, sat'⟩ := sat
      obtain ⟨q', step', related'⟩ := sim.step related step
      exact ⟨q', step', ih positive related' sat'⟩
  | conj n negative clauses ih =>
      intro i
      have hi := positive i
      simpa [hi.1] using ih i hi.2 related (by simpa [hi.1] using sat i)

/-- Simulation implies the positive-language preorder on arbitrary transition systems. -/
theorem simulation_preorder_of_simulated (T : Action → SetRel Process Process) (p q : Process)
    (h : ∃ S : SetRel Process Process, SetRel.IsSimulation T T S ∧ (p, q) ∈ S) :
    languagePreorder T (boundedLanguage simulationBudget) p q := by
  obtain ⟨S, sim, related⟩ := h
  rw [languagePreorder_iff]
  intro φ hφ hp
  exact φ.satisfies_simulation T S sim ((simulation_language_iff_positive φ).1 hφ) related hp

/-- On image-finite systems, the positive-language preorder is simulation. -/
theorem simulation_preorder_iff_simulated_imageFinite (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage simulationBudget) p q ↔
      ∃ S : SetRel Process Process, SetRel.IsSimulation T T S ∧ (p, q) ∈ S := by
  constructor
  · intro related
    refine ⟨_, languagePreorder_is_simulation T imageFinite _ ?_ ?_, related⟩
    · intro a φ member
      exact (simulation_language_iff_positive _).2 ((simulation_language_iff_positive φ).1 member)
    · intro n f h
      exact (simulation_language_iff_positive _).2
        (fun i => ⟨rfl, (simulation_language_iff_positive _).1 (h i)⟩)
  · exact simulation_preorder_of_simulated T p q

/-- On finite-state systems, the positive-language preorder is simulation. -/
theorem simulation_preorder_iff_simulated (T : Action → SetRel Process Process)
    [Finite Process] (p q : Process) :
    languagePreorder T (boundedLanguage simulationBudget) p q ↔
      ∃ S : SetRel Process Process, SetRel.IsSimulation T T S ∧ (p, q) ∈ S :=
  simulation_preorder_iff_simulated_imageFinite T (fun _ _ => Set.toFinite _) p q

/-- Proposition 1 (B): unrestricted HML characterizes bisimilarity on image-finite systems. -/
theorem bisimulation_preorder_iff (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage ⊤) p q ↔ SetRel.LabeledBisimilar T p T q := by
  let B : SetRel Process Process := {xy | languagePreorder T (boundedLanguage ⊤) xy.1 xy.2}
  have sim : SetRel.IsSimulation T T B :=
    languagePreorder_is_simulation T imageFinite (boundedLanguage ⊤)
      (fun _ _ _ => by simp [boundedLanguage]) (fun _ _ _ => by simp [boundedLanguage])
  have sym {x y : Process} (h : (x, y) ∈ B) : (y, x) ∈ B := by
    apply (languagePreorder_iff T _ y x).2
    intro φ _ hy
    by_contra hx
    have neg := (languagePreorder_iff T _ x y).1 h (.notClause φ) (by simp [boundedLanguage])
      ((Formula.notClause_satisfies T φ x).2 hx)
    exact (Formula.notClause_satisfies T φ y).1 neg hy
  constructor
  · intro h
    apply SetRel.labeledBisimilar_iff.mpr
    refine ⟨B, ⟨sim, ?_⟩, h⟩
    intro x y hxy a x' step
    obtain ⟨y', step', h'⟩ := sim.step (sym hxy) step
    exact ⟨y', step', sym h'⟩
  · intro h
    obtain ⟨S, bisim, pair⟩ := SetRel.labeledBisimilar_iff.mp h
    exact (languagePreorder_iff T _ p q).2 fun φ _ => (φ.satisfies_bisimulation T S bisim pair).1

end

end Papers.arxiv_2303_08904
