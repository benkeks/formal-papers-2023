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

public import Papers.arxiv_2303_08904.Spectrum.Futures
import Mathlib.Tactic.FinCases

namespace Papers.arxiv_2303_08904

public section

universe u v

variable {Action : Type u} {Process : Type v}

/-- The revivals coordinate in Figure 3. -/
def revivalBudget : Budget := ![⊤, 2, 1, 0, 1, 1]

/-- A refusal and an optional enabled action at the same endpoint of a trace.
With no action these are failures, including refusal of the whole alphabet at deadlock. -/
def revivalObservations (T : Action → SetRel Process Process) (p : Process) :
    Set (List Action × Set Action × Option Action) :=
  {obs | ∃ x ∈ afterTrace T p obs.1, Disjoint (SetRel.initActions T x) obs.2.1 ∧
    ∀ a ∈ obs.2.2, a ∈ SetRel.initActions T x}

private theorem offered_sat (T : Action → SetRel Process Process) (x : Process)
    (o : Option Action) :
    (traceFormula o.toList).satisfies T x ↔ ∀ a ∈ o, a ∈ SetRel.initActions T x := by
  cases o <;> simp [traceFormula_satisfies_iff, hasTrace, SetRel.mem_initActions_iff]

private theorem terminal_normal (T : Action → SetRel Process Process) (n : ℕ)
    (s : Fin n → Bool) (f : Fin n → Formula Action)
    (bound : Formula.conj n s f ∈ boundedLanguage revivalBudget)
    {x : Process} (sat : (Formula.conj n s f).satisfies T x) :
    ∃ (A : Set Action) (o : Option Action), ∀ y, (Formula.conj n s f).satisfies T y ↔
      Disjoint (SetRel.initActions T y) A ∧ ∀ a ∈ o, a ∈ SetRel.initActions T y := by
  classical
  let cost := fun i => (f i).price
  have limit (k : Fin 6) : (conjunctionPrice n s cost k : ℕ∞) ≤ revivalBudget k := bound k
  have tests (i : Fin n) : ∃ t : Option Action, f i = traceFormula t.toList := by
    have total : conjunctionPrice n s cost 1 ≤ 2 := by simpa [revivalBudget] using limit 1
    have d := conjunctionPrice_child_depth n s cost i
    obtain ⟨w, hw⟩ := (f i).eq_trace_of_price_depth_le_one (by change cost i 1 ≤ 1; omega)
    have len : w.length ≤ 1 := by
      cases h : s i with
      | false =>
        have h' : conjunctionPrice n s cost 2 ≤ 1 := by simpa [revivalBudget] using limit 2
        simpa [cost, hw, traceFormula_price] using
          (conjunctionPrice_positive_depth n s cost i h).trans h'
      | true =>
        have h' : conjunctionPrice n s cost 4 ≤ 1 := by simpa [revivalBudget] using limit 4
        simpa [cost, hw, traceFormula_price] using
          (conjunctionPrice_negative_depth n s cost i h).trans h'
    cases w with
    | nil => exact ⟨none, hw⟩
    | cons a w =>
      have empty : w = [] := by simpa using len
      exact ⟨some a, by simpa [empty] using hw⟩
  choose t ht using tests
  obtain ⟨r, positive, others⟩ := conjunctionPrice_exception n s cost
  have zero : conjunctionPrice n s cost 3 ≤ 0 := by simpa [revivalBudget] using limit 3
  have none (i : Fin n) (hi : s i = false) (other : r ≠ some i) : t i = none := by
    have z := (others i hi other).trans zero
    cases h : t i <;> simp_all [cost, traceFormula_price]
  let A := {a | ∃ i, s i = true ∧ t i = some a}
  have hasAction (i : Fin n) (hi : s i = true) : ∃ a, t i = some a := by
    cases h : t i with
    | some a => exact ⟨a, rfl⟩
    | none => simpa [hi, ht, h, traceFormula_satisfies_iff, hasTrace] using sat i
  refine ⟨A, r.bind t, fun y => ⟨?_, ?_⟩⟩
  · intro satisfied
    constructor
    · apply Set.disjoint_left.mpr
      rintro a enabled ⟨i, hi, h⟩
      have no := satisfied i
      exact (by simpa [ht, hi, h, traceFormula_satisfies_iff, hasTrace,
        ← SetRel.mem_initActions_iff] using no : a ∉ SetRel.initActions T y) enabled
    · cases hr : r with
      | none => simp
      | some i =>
        simpa [ht, positive i hr, offered_sat] using satisfied i
  · rintro ⟨refused, offered⟩ i
    cases hi : s i with
    | false =>
      by_cases hr : r = some i
      · simpa [hr, ht, hi, offered_sat] using offered
      · simp [ht, none i hi hr, traceFormula_satisfies_iff, hasTrace]
    | true =>
      obtain ⟨a, ha⟩ := hasAction i hi
      have absent : a ∉ SetRel.initActions T y := fun h =>
        Set.disjoint_left.mp refused h ⟨i, hi, ha⟩
      simpa [ht, ha, traceFormula_satisfies_iff, hasTrace, SetRel.mem_initActions_iff] using absent

private theorem finite_refusal_test (T : Action → SetRel Process Process) (o : Option Action)
    (n : ℕ) (actions : Fin n → Action) :
    ∃ ψ ∈ boundedLanguage revivalBudget, ∀ x, ψ.satisfies T x ↔
      (∀ a ∈ o, a ∈ SetRel.initActions T x) ∧ ∀ i, actions i ∉ SetRel.initActions T x := by
  let s : Fin (n + 1) → Bool := Fin.cons false (fun _ => true)
  let w : Fin (n + 1) → List Action := Fin.cons o.toList (fun i => [actions i])
  refine ⟨.conj (n + 1) s (fun i => traceFormula (w i)), ?_, ?_⟩
  · let e : Budget := ![⊤, 1, 1, 0, 1, 1]
    apply signed_conjunction_bound (e := e)
    · intro k
      fin_cases k <;> simp [e, revivalBudget]
    · exact le_rfl
    · intro i k
      cases s i <;> fin_cases k <;> simp [signedCost, negativePrice, traceFormula_price, e]
    · intro i
      cases i using Fin.cases with
      | zero => cases o <;> simp [w, s, traceFormula_price, e]
      | succ => simp [w, s, traceFormula_price, e]
    · intro i j ne hi hj
      have only (k : Fin (n + 1)) (h : s k = false) : k = 0 := by
        cases k using Fin.cases <;> simp_all [s]
      exact (ne ((only i hi).trans (only j hj).symm)).elim
  · intro x
    change (∀ i, if s i then ¬ (traceFormula (w i)).satisfies T x else _) ↔ _
    simp [Fin.forall_fin_succ, s, w, traceFormula_satisfies_iff, hasTrace,
      SetRel.mem_initActions_iff, Option.toList]
    cases o <;> simp [hasTrace]

/-- Proposition 1 (RV): the revival budget characterizes refusal/offer observations. -/
theorem revivals_preorder_iff (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage revivalBudget) p q ↔
      revivalObservations T p ⊆ revivalObservations T q := by
  classical
  rw [languagePreorder_iff]
  constructor
  · rintro pre ⟨w, A, o⟩ ⟨x, path, refused, offered⟩
    let bad := {y ∈ afterTrace T q w | ¬ Disjoint (SetRel.initActions T y) A}
    have finite : bad.Finite := (afterTrace_finite T imageFinite q w).subset (fun _ h => h.1)
    let : Fintype bad := finite.fintype
    let eqv := Fintype.equivFin bad
    have witness (y : bad) : ∃ a ∈ SetRel.initActions T y.val, a ∈ A :=
      Set.not_disjoint_iff.mp y.property.2
    choose a enabled mem using witness
    obtain ⟨ψ, bound, test⟩ := finite_refusal_test T o _ (a ∘ eqv.symm)
    have sat := (test x).2 ⟨offered, fun i h => Set.disjoint_left.mp refused h (mem _)⟩
    have hq := pre _ (prefix_bound w rfl bound) ((prefix_sat T w ψ p).2 ⟨x, path, sat⟩)
    obtain ⟨y, path', sat'⟩ := (prefix_sat T w ψ q).1 hq
    refine ⟨y, path', ?_, ((test y).1 sat').1⟩
    by_contra clash
    let b : bad := ⟨y, path', clash⟩
    apply ((test y).1 sat').2 (eqv b)
    simpa [Function.comp_def] using enabled b
  · intro sub φ bound hp
    obtain ⟨w, n, s, f, rfl, cost⟩ := φ.prefix_conjunction bound
    obtain ⟨x, path, hx⟩ := (prefix_sat T w _ p).1 hp
    obtain ⟨A, o, test⟩ := terminal_normal T n s f cost hx
    obtain ⟨y, path', hy⟩ := sub (a := (w, A, o)) ⟨x, path, (test x).1 hx⟩
    exact (prefix_sat T w _ q).2 ⟨y, path', (test y).2 hy⟩

/-- Ordinary revival triples together with deadlock traces suffice for the optional-offer form. -/
theorem revivalObservations_subset_iff (T : Action → SetRel Process Process) (p q : Process) :
    revivalObservations T p ⊆ revivalObservations T q ↔
      (∀ w A a, (w, A, some a) ∈ revivalObservations T p →
        (w, A, some a) ∈ revivalObservations T q) ∧
      (∀ w, (∃ x ∈ afterTrace T p w, SetRel.initActions T x = ∅) →
        ∃ y ∈ afterTrace T q w, SetRel.initActions T y = ∅) := by
  constructor
  · intro sub
    refine ⟨fun _ _ _ h => sub h, ?_⟩
    rintro w ⟨x, path, empty⟩
    have h : (w, Set.univ, none) ∈ revivalObservations T p :=
      ⟨x, path, by simp [empty], by simp⟩
    obtain ⟨y, path', refused, _⟩ := sub h
    exact ⟨y, path', by simpa using refused⟩
  · rintro ⟨triples, deadlocks⟩ ⟨w, A, o⟩ mem
    cases o with
    | some a => exact triples w A a mem
    | none =>
      obtain ⟨x, path, refused, _⟩ := mem
      by_cases enabled : (SetRel.initActions T x).Nonempty
      · obtain ⟨a, ha⟩ := enabled
        have h : (w, A, some a) ∈ revivalObservations T p :=
          ⟨x, path, refused, by simpa using ha⟩
        obtain ⟨y, path', refused', _⟩ := triples w A a h
        exact ⟨y, path', refused', by simp⟩
      · obtain ⟨y, path', empty⟩ := deadlocks w ⟨x, path, Set.not_nonempty_iff_eq_empty.mp enabled⟩
        exact ⟨y, path', by simp [empty], by simp⟩

/-- Separately matching a refusal and a subsequent offer does not realize the revival. -/
example :
    let T : Bool → SetRel (Fin 5) (Fin 5) := fun a => {xy | xy = (3, 3) ∨
      (a = true ∧ xy = (4, 4)) ∨ (a = false ∧ (xy = (0, 4) ∨ xy = (1, 2) ∨ xy = (1, 3)))}
    ([false], {false}, some true) ∈ revivalObservations T 0 ∧
      ([false], {false}, none) ∈ revivalObservations T 1 ∧ hasTrace T 1 [false, true] ∧
      ([false], {false}, some true) ∉ revivalObservations T 1 := by
  intro T
  have path (p x : Fin 5) : x ∈ afterTrace T p [false] ↔ (p, x) ∈ T false := by
    simp [after_cons, after_nil]
  refine ⟨⟨4, (path ..).2 (by simp [T]), ?_, ?_⟩,
    ⟨2, (path ..).2 (by simp [T]), ?_, by simp⟩, ?_, ?_⟩
  · simp [Set.disjoint_singleton_right, SetRel.mem_initActions_iff, T]
  · simp [SetRel.mem_initActions_iff, T]
  · simp [Set.disjoint_singleton_right, SetRel.mem_initActions_iff, T]
  · simp [hasTrace, T]
  · rintro ⟨y, hy, refused, offered⟩
    have casesY : y = 2 ∨ y = 3 := by simpa [path, T] using hy
    rcases casesY with rfl | rfl
    · have h := offered true rfl
      simp [SetRel.mem_initActions_iff, T] at h
    · simp [Set.disjoint_singleton_right, SetRel.mem_initActions_iff, T] at refused

end

end Papers.arxiv_2303_08904
