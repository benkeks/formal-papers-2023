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

/-- Figure 3: ready simulation permits depth one in negative observations and negations. -/
def readySimulationBudget : Budget := ![⊤, ⊤, ⊤, ⊤, 1, 1]

/-- A ready simulation matches transitions and preserves the set of enabled actions exactly. -/
def IsReadySimulation (T : Action → SetRel Process Process) (S : SetRel Process Process) : Prop :=
  SetRel.IsSimulation T T S ∧ ∀ p q, (p, q) ∈ S → SetRel.initActions T p = SetRel.initActions T q

private theorem ready_bound (φ : Formula Action) :
    φ ∈ boundedLanguage readySimulationBudget ↔ φ.price 4 ≤ 1 ∧ φ.price 5 ≤ 1 := by
  constructor
  · intro h
    exact ⟨by simpa [priceBudget, readySimulationBudget] using h 4,
      by simpa [priceBudget, readySimulationBudget] using h 5⟩
  · rintro ⟨negObs, neg⟩ k
    fin_cases k <;> simp_all [priceBudget, readySimulationBudget]

/-- A formula of modal depth zero cannot distinguish any states. -/
theorem Formula.sat_of_no_observations (T : Action → SetRel Process Process)
    (φ : Formula Action) (zero : φ.price 0 ≤ 0) (p q : Process) :
    φ.satisfies T p ↔ φ.satisfies T q := by
  induction φ with
  | observe a φ ih => simp [Formula.price] at zero
  | conj n neg f ih =>
    unfold Formula.satisfies
    apply forall_congr'
    intro i
    have same := ih i ((conjunctionPrice_child_le n neg _ i 0).trans zero)
    cases neg i <;> simp [same]

/-- At modal depth one, even nested Boolean tests depend only on initially enabled actions. -/
theorem Formula.sat_of_same_ready_set (T : Action → SetRel Process Process)
    (φ : Formula Action) (depth : φ.price 0 ≤ 1) {p q : Process}
    (ready : SetRel.initActions T p = SetRel.initActions T q) :
    φ.satisfies T p ↔ φ.satisfies T q := by
  induction φ with
  | observe a φ ih =>
    have zero : φ.price 0 ≤ 0 := by simpa [Formula.price] using depth
    have transfer {x y : Process} (sub : SetRel.initActions T x ⊆ SetRel.initActions T y)
        (sat : (Formula.observe a φ).satisfies T x) : (Formula.observe a φ).satisfies T y := by
      obtain ⟨x', step, hx⟩ := sat
      obtain ⟨y', step'⟩ := SetRel.mem_initActions_iff.mp
        (sub (SetRel.mem_initActions_iff.mpr ⟨_, step⟩))
      exact ⟨y', step', (φ.sat_of_no_observations T zero x' y').mp hx⟩
    exact ⟨transfer ready.le, transfer ready.ge⟩
  | conj n neg f ih =>
    unfold Formula.satisfies
    apply forall_congr'
    intro i
    have same := ih i ((conjunctionPrice_child_le n neg _ i 0).trans depth)
    cases neg i <;> simp [same]

private theorem Formula.sat_of_ready_simulation (T : Action → SetRel Process Process)
    {S : SetRel Process Process} (sim : IsReadySimulation T S) (φ : Formula Action)
    (bound : φ.price 4 ≤ 1) {p q : Process} (rel : (p, q) ∈ S) (sat : φ.satisfies T p) :
    φ.satisfies T q := by
  induction φ generalizing p q with
  | observe a φ ih =>
    obtain ⟨p', step, hp⟩ := sat
    obtain ⟨q', step', rel'⟩ := sim.1.step rel step
    exact ⟨q', step', ih bound rel' hp⟩
  | conj n neg f ih =>
    intro i
    cases sign : neg i with
    | false =>
      have h := ih i ((conjunctionPrice_child_le n neg _ i 4).trans bound) rel
      simpa [sign] using h (by simpa [sign] using sat i)
    | true =>
      have depth := (conjunctionPrice_negative_depth n neg _ i sign).trans bound
      have same := (f i).sat_of_same_ready_set T depth (sim.2 p q rel)
      simpa [sign, ← same] using sat i

/-- Proposition 1, ready simulation: the RS preorder is simulation respecting ready sets. -/
theorem readySimulation_preorder_iff (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage readySimulationBudget) p q ↔
      ∃ S : SetRel Process Process, IsReadySimulation T S ∧ (p, q) ∈ S := by
  constructor
  · intro related
    let S : SetRel Process Process :=
      {xy | languagePreorder T (boundedLanguage readySimulationBudget) xy.1 xy.2}
    have sim : SetRel.IsSimulation T T S := by
      apply languagePreorder_is_simulation T imageFinite
      · intro a φ h
        exact (ready_bound _).2 ((ready_bound φ).1 h)
      · intro n f h
        apply (ready_bound _).2
        have child := fun i => (ready_bound _).1 (h i)
        constructor
        · simpa [Formula.price, conjunctionPrice] using
            (Finset.sup_le (fun i (_ : i ∈ Finset.univ) => (child i).1))
        · rw [Formula.positive_conjunction_negation_price]
          exact Finset.sup_le (fun i _ => (child i).2)
    refine ⟨S, ⟨sim, ?_⟩, related⟩
    intro x y rel
    refine Set.Subset.antisymm (SetRel.Simulates.initActions_subset ⟨S, sim, rel⟩) ?_
    intro a hy
    by_contra hx
    let ψ : Formula Action := .notClause (.observe a .truth)
    have member : ψ ∈ boundedLanguage readySimulationBudget := by
      simp [ready_bound, ψ, not_observation_truth_price]
    have test (z : Process) : ψ.satisfies T z ↔ a ∉ SetRel.initActions T z := by
      simp [ψ, Formula.notClause_satisfies, Formula.satisfies, Formula.truth_satisfies]
    exact (test y).mp ((languagePreorder_iff T _ x y).1 rel ψ member ((test x).mpr hx)) hy
  · rintro ⟨S, sim, rel⟩
    rw [languagePreorder_iff]
    intro φ member hp
    exact φ.sat_of_ready_simulation T sim ((ready_bound φ).1 member).1 rel hp

example :
    let T : Unit → SetRel (Fin 3) (Fin 3) := fun _ => {(0, 2), (1, 1)}
    SetRel.initActions T 0 = SetRel.initActions T 1 ∧ SetRel.Simulates T 0 T 1 ∧
      ¬ ∃ S : SetRel (Fin 3) (Fin 3), IsReadySimulation T S ∧ (0, 1) ∈ S := by
  intro T
  refine ⟨?_, ?_, ?_⟩
  · ext a
    simp [T, SetRel.mem_initActions_iff]
  · let S : SetRel (Fin 3) (Fin 3) := {(0, 1), (2, 1)}
    refine ⟨S, ?_, by simp [S]⟩
    intro p q rel a p' step
    have pairs : (p = 0 ∧ q = 1) ∨ (p = 2 ∧ q = 1) := by simpa [S] using rel
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := pairs <;> simp_all [T, S]
  · apply mt (readySimulation_preorder_iff T (fun _ _ => Set.toFinite _) 0 1).2
    intro related
    let φ : Formula Unit := .observe () (.notClause (.observe () .truth))
    have bound : φ ∈ boundedLanguage readySimulationBudget := by
      simp [ready_bound, φ, example_price]
    have hp : φ.satisfies T 0 := by
      simp [φ, Formula.satisfies, Formula.notClause_satisfies, Formula.truth_satisfies, T]
    have hq := (languagePreorder_iff T _ 0 1).1 related φ bound hp
    simp [φ, Formula.satisfies, Formula.notClause_satisfies, Formula.truth_satisfies, T] at hq

end

end Papers.arxiv_2303_08904
