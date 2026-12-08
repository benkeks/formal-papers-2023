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

public import Papers.arxiv_2303_08904.Spectrum.Simulation
import Mathlib.Tactic.FinCases

namespace Papers.arxiv_2303_08904

public section

universe u v

variable {Action : Type u} {Process : Type v}

/-- Budgets restricting only negation depth, including the two-nested-simulation coordinate. -/
@[expose] def negationBudget (depth : ℕ∞) : Budget := ![⊤, ⊤, ⊤, ⊤, ⊤, depth]

/-- A simulation whose related pairs are matched by simulation in reverse. -/
def IsTwoNestedSimulation (T : Action → SetRel Process Process)
    (S : SetRel Process Process) : Prop :=
  SetRel.IsSimulation T T S ∧
    ∀ p q, (p, q) ∈ S →
      ∃ R : SetRel Process Process, SetRel.IsSimulation T T R ∧ (q, p) ∈ R

/-- A negation-depth-only budget bounds precisely the negation price. -/
theorem negationBudget_language_iff (φ : Formula Action) (depth : ℕ∞) :
    φ ∈ boundedLanguage (negationBudget depth) ↔ (φ.price 5 : ℕ∞) ≤ depth := by
  constructor
  · intro h
    simpa [priceBudget, negationBudget] using h 5
  · intro h k
    fin_cases k <;> simp_all [priceBudget, negationBudget]

/-- Zero negation depth describes exactly the positive-formula preorder. -/
theorem negation_zero_language_iff_positive (φ : Formula Action) :
    φ ∈ boundedLanguage (negationBudget 0) ↔ φ.positive := by
  constructor
  · intro h
    have h5 := (negationBudget_language_iff φ 0).1 h
    have hNat : φ.price 5 ≤ 0 := by exact_mod_cast h5
    exact φ.positive_of_price_zero (Nat.eq_zero_of_le_zero hNat)
  · intro positive
    obtain ⟨h4, h5⟩ := φ.positive_price positive
    intro k
    fin_cases k <;> simp_all [priceBudget, negationBudget]

/-- On image-finite systems, each negation-bounded logical preorder is a simulation. -/
theorem negation_preorder_is_simulation (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (depth : ℕ∞) :
    SetRel.IsSimulation T T
      {pq | languagePreorder T (boundedLanguage (negationBudget depth)) pq.1 pq.2} := by
  apply languagePreorder_is_simulation T imageFinite
  · intro a φ h
    exact (negationBudget_language_iff _ _).2 ((negationBudget_language_iff φ _).1 h)
  · intro n f h
    apply (negationBudget_language_iff _ _).2
    exact Formula.positive_conjunction_negation_bound n f depth
      (fun i => (negationBudget_language_iff _ _).1 (h i))

/-- One more negation reverses the preceding negation-bounded logical preorder. -/
theorem negation_preorder_reverse (T : Action → SetRel Process Process) (depth : ℕ∞)
    {p q : Process} (related : languagePreorder T (boundedLanguage (negationBudget (depth + 1)))
      p q) :
    languagePreorder T (boundedLanguage (negationBudget depth)) q p := by
  classical
  rw [languagePreorder_iff] at related ⊢
  intro φ bound hq
  by_contra hp
  have hbound := (negationBudget_language_iff φ depth).1 bound
  have negBound : (Formula.notClause φ).price 5 ≤ depth + 1 := by
    rw [Formula.notClause_negation_price, Nat.cast_add, Nat.cast_one]
    simpa [add_comm] using add_le_add_right hbound 1
  have sat := related (Formula.notClause φ)
    ((negationBudget_language_iff _ (depth + 1)).2 negBound)
    ((Formula.notClause_satisfies T φ p).2 hp)
  exact (Formula.notClause_satisfies T φ q).1 sat hq

/-- A simulation respecting the reversed lower-level preorder preserves the next language. -/
theorem Formula.satisfies_nested_simulation (T : Action → SetRel Process Process)
    (S : SetRel Process Process) (sim : SetRel.IsSimulation T T S) (depth : ℕ)
    (reverse : ∀ p q, (p, q) ∈ S →
      languagePreorder T (boundedLanguage (negationBudget depth)) q p)
    (φ : Formula Action) (bound : φ.price 5 ≤ depth + 1)
    {p q : Process} (related : (p, q) ∈ S) (sat : φ.satisfies T p) :
    φ.satisfies T q := by
  induction φ generalizing p q with
  | observe a φ ih =>
      obtain ⟨p', step, sat'⟩ := sat
      obtain ⟨q', step', related'⟩ := sim.step related step
      refine ⟨q', step', ih ?_ related' sat'⟩
      simpa [Formula.price] using bound
  | conj n negative clauses ih =>
      intro i
      change conjunctionPrice n negative (fun j => (clauses j).price) 5 ≤ depth + 1 at bound
      cases hi : negative i with
      | false =>
          have childBound : (clauses i).price 5 ≤ depth + 1 :=
            le_trans (conjunctionPrice_child_le n negative (fun j => (clauses j).price) i 5) bound
          simpa [hi] using ih i childBound related (by simpa [hi] using sat i)
      | true =>
          have childBound : (clauses i).price 5 ≤ depth := by
            have h := conjunctionPrice_negative_negations n negative
              (fun j => (clauses j).price) i hi
            omega
          have lowerBound : clauses i ∈ boundedLanguage (negationBudget depth) := by
            apply (negationBudget_language_iff _ depth).2
            exact_mod_cast childBound
          have notSat : ¬ (clauses i).satisfies T p := by simpa [hi] using sat i
          have lower := (languagePreorder_iff T _ q p).1 (reverse p q related)
          have negq : ¬ (clauses i).satisfies T q := fun hq =>
            notSat (lower (clauses i) lowerBound hq)
          simpa [hi] using negq

/-- The successor negation language is the corresponding nested-simulation preorder. -/
theorem negation_preorder_iff_nested_simulation (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (depth : ℕ) (p q : Process) :
    languagePreorder T (boundedLanguage (negationBudget (depth + 1))) p q ↔
      ∃ S : SetRel Process Process, SetRel.IsSimulation T T S ∧
        (∀ x y, (x, y) ∈ S →
          languagePreorder T (boundedLanguage (negationBudget depth)) y x) ∧ (p, q) ∈ S := by
  constructor
  · intro related
    let S : SetRel Process Process :=
      {pq | languagePreorder T (boundedLanguage (negationBudget (depth + 1))) pq.1 pq.2}
    refine ⟨S, negation_preorder_is_simulation T imageFinite (depth + 1), ?_, related⟩
    intro x y h
    exact negation_preorder_reverse T depth h
  · rintro ⟨S, sim, reverse, related⟩
    rw [languagePreorder_iff]
    intro φ hφ hp
    have hbound := (negationBudget_language_iff φ (depth + 1)).1 hφ
    have bound : φ.price 5 ≤ depth + 1 := by exact_mod_cast hbound
    exact φ.satisfies_nested_simulation T S sim depth reverse bound related hp

/-- The paper's two-nested-simulation coordinate, for image-finite systems. -/
theorem negation_one_preorder_iff_twoNested (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage (negationBudget 1)) p q ↔
      ∃ S : SetRel Process Process, IsTwoNestedSimulation T S ∧ (p, q) ∈ S := by
  have languageEq :
      (boundedLanguage (negationBudget 0) : Set (Formula Action)) =
        boundedLanguage simulationBudget := by
    ext φ
    rw [negation_zero_language_iff_positive, simulation_language_iff_positive]
  constructor
  · intro h
    have h' := (negation_preorder_iff_nested_simulation T imageFinite 0 p q).1
      (by simpa using h)
    obtain ⟨S, sim, reverse, related⟩ := h'
    refine ⟨S, ⟨sim, ?_⟩, related⟩
    intro x y hxy
    have reverse' : languagePreorder T (boundedLanguage simulationBudget) y x := by
      simpa [languageEq] using reverse x y hxy
    exact (simulation_preorder_iff_simulated_imageFinite T imageFinite y x).1
      reverse'
  · rintro ⟨S, ⟨sim, nested⟩, related⟩
    apply (negation_preorder_iff_nested_simulation T imageFinite 0 p q).2
    refine ⟨S, sim, ?_, related⟩
    intro x y hxy
    obtain ⟨R, reverseSimulation, reverseRelated⟩ := nested x y hxy
    have reverseLanguage : languagePreorder T (boundedLanguage simulationBudget) y x :=
      (simulation_preorder_iff_simulated_imageFinite T imageFinite y x).2
        ⟨R, reverseSimulation, reverseRelated⟩
    simpa [languageEq] using reverseLanguage

end

end Papers.arxiv_2303_08904
