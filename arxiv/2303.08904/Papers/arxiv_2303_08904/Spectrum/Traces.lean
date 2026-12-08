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

/-- The formula observing exactly a finite trace. -/
@[expose] def traceFormula : List Action → Formula Action
  | [] => Formula.truth
  | a :: actions => .observe a (traceFormula actions)

/-- A process can perform a finite sequence of actions. -/
@[expose] def hasTrace (T : Action → SetRel Process Process) : Process → List Action → Prop
  | _, [] => True
  | p, a :: actions => ∃ p', (p, p') ∈ T a ∧ hasTrace T p' actions

theorem traceFormula_satisfies_iff (T : Action → SetRel Process Process)
    (actions : List Action) (p : Process) :
    (traceFormula actions).satisfies T p ↔ hasTrace T p actions := by
  induction actions generalizing p with
  | nil => simp [traceFormula, hasTrace, Formula.truth_satisfies]
  | cons a actions ih => simp [traceFormula, hasTrace, Formula.satisfies, ih]

/-- Trace formulas cost their length in observations and one conjunction. -/
theorem traceFormula_price (actions : List Action) :
    (traceFormula actions).price = ![actions.length, 1, 0, 0, 0, 0] := by
  induction actions with
  | nil => exact Formula.truth_price
  | cons a actions ih =>
      funext k
      fin_cases k <;> simp [traceFormula, Formula.price, ih]

/-- The formulas of conjunction depth at most one are exactly the trace formulas. -/
theorem Formula.eq_trace_of_price_depth_le_one (φ : Formula Action) (depth : φ.price 1 ≤ 1) :
    ∃ actions : List Action, φ = traceFormula actions := by
  induction φ with
  | observe a φ ih =>
      have h : φ.price 1 ≤ 1 := by simpa [Formula.price] using depth
      obtain ⟨actions, eq⟩ := ih h
      exact ⟨a :: actions, by simp [traceFormula, eq]⟩
  | conj n negative clauses ih =>
      have empty : n = 0 := by
        by_contra hn
        let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        have hsup : (clauses i).price 1 ≤ Finset.univ.sup (fun j => (clauses j).price 1) :=
          Finset.le_sup (f := fun j : Fin n => (clauses j).price 1) (Finset.mem_univ i)
        have hsup' : 1 ≤ Finset.univ.sup (fun j => (clauses j).price 1) :=
          le_trans (Formula.price_depth_pos (clauses i)) hsup
        rw [Formula.conj_price_depth] at depth
        exact (Nat.not_succ_le_self 1) (le_trans (Nat.add_le_add_left hsup' 1) depth)
      subst n
      have hneg : negative = Fin.elim0 := Subsingleton.elim _ _
      have hclauses : clauses = Fin.elim0 := Subsingleton.elim _ _
      subst negative
      subst clauses
      exact ⟨[], rfl⟩

/-- The trace coordinate from the paper's spectrum (Figure 3). -/
@[expose] def traceBudget : Budget := ![⊤, 1, 0, 0, 0, 0]

theorem traceFormula_price_le (actions : List Action) :
    priceBudget (traceFormula actions) ≤ traceBudget := by
  intro k
  fin_cases k <;> simp [priceBudget, traceFormula_price, traceBudget]

/-- Proposition 1 at the trace coordinate: its bounded language is exactly the trace language. -/
theorem trace_language_iff (φ : Formula Action) :
    φ ∈ boundedLanguage traceBudget ↔ ∃ actions : List Action, φ = traceFormula actions := by
  constructor
  · intro h
    have hprice : priceBudget φ ≤ traceBudget := h
    have hdepth : φ.price 1 ≤ 1 := by
      have hcoord := hprice 1
      simpa [priceBudget, traceBudget] using hcoord
    exact φ.eq_trace_of_price_depth_le_one hdepth
  · rintro ⟨actions, rfl⟩
    exact traceFormula_price_le actions

/-- The trace-coordinate language preorder is inclusion of finite executable traces. -/
theorem trace_preorder_iff_trace_inclusion (T : Action → SetRel Process Process) (p q : Process) :
    languagePreorder T (boundedLanguage traceBudget) p q ↔
      ∀ actions, hasTrace T p actions → hasTrace T q actions := by
  rw [languagePreorder_iff]
  constructor
  · intro preorder actions hp
    apply (traceFormula_satisfies_iff T actions q).1
    exact preorder _ ((trace_language_iff _).2 ⟨actions, rfl⟩)
      ((traceFormula_satisfies_iff T actions p).2 hp)
  · intro included φ hφ hp
    obtain ⟨actions, rfl⟩ := (trace_language_iff φ).1 hφ
    exact (traceFormula_satisfies_iff T actions q).2
      (included actions ((traceFormula_satisfies_iff T actions p).1 hp))

/-- The enabledness coordinate from the paper's spectrum. -/
@[expose] def enablednessBudget : Budget := ![1, 1, 0, 0, 0, 0]

/-- Enabledness formulas are truth and single-action observations. -/
theorem enabledness_language_iff (φ : Formula Action) :
    φ ∈ boundedLanguage enablednessBudget ↔
      φ = Formula.truth ∨ ∃ a : Action, φ = traceFormula [a] := by
  constructor
  · intro h
    have hdepth : φ.price 1 ≤ 1 := by
      have h1 := h 1
      simpa [priceBudget, enablednessBudget] using h1
    obtain ⟨actions, rfl⟩ := φ.eq_trace_of_price_depth_le_one hdepth
    have hlength : actions.length ≤ 1 := by
      have h0 := h 0
      simpa [priceBudget, traceFormula_price, enablednessBudget] using h0
    cases actions with
    | nil => exact Or.inl rfl
    | cons a rest =>
        cases rest with
        | nil => exact Or.inr ⟨a, rfl⟩
        | cons b rest => simp at hlength
  · rintro (rfl | ⟨a, rfl⟩)
    · intro k
      fin_cases k <;> simp [priceBudget, Formula.truth_price, enablednessBudget]
    · intro k
      fin_cases k <;> simp [priceBudget, traceFormula_price, enablednessBudget]

/-- The enabledness-coordinate preorder is inclusion of initially enabled actions. -/
theorem enabledness_preorder_iff (T : Action → SetRel Process Process) (p q : Process) :
    languagePreorder T (boundedLanguage enablednessBudget) p q ↔
      SetRel.initActions T p ⊆ SetRel.initActions T q := by
  rw [languagePreorder_iff]
  constructor
  · intro preorder a ha
    rw [SetRel.mem_initActions_iff] at ha ⊢
    have hp : (traceFormula [a]).satisfies T p := by
      rw [traceFormula_satisfies_iff]
      simpa [hasTrace] using ha
    have hq := preorder _ ((enabledness_language_iff _).2 (Or.inr ⟨a, rfl⟩)) hp
    rw [traceFormula_satisfies_iff] at hq
    simpa [hasTrace] using hq
  · intro inclusion φ hφ hp
    rcases (enabledness_language_iff φ).1 hφ with rfl | ⟨a, rfl⟩
    · exact Formula.truth_satisfies T q
    · rw [traceFormula_satisfies_iff] at hp ⊢
      have hp' : a ∈ SetRel.initActions T p := by
        rw [SetRel.mem_initActions_iff]
        simpa [hasTrace] using hp
      have hq := inclusion hp'
      rw [SetRel.mem_initActions_iff] at hq
      simpa [hasTrace] using hq

end

end Papers.arxiv_2303_08904
