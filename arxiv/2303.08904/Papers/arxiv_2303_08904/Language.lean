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

public import Papers.arxiv_2303_08904.Logic
public import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.FinCases

namespace Papers.arxiv_2303_08904

public section

universe u v

variable {Action : Type u} {Process : Type v}

/-- Definition 4: a six-dimensional extended energy budget. -/
abbrev Budget := Fin 6 → ℕ∞

/-- Embed a finite formula price into the extended energies. -/
@[expose] def priceBudget (φ : Formula Action) : Budget := fun k => φ.price k

/-- The language determined by an expressiveness budget. -/
@[expose] def boundedLanguage (e : Budget) : Set (Formula Action) :=
  {φ | priceBudget φ ≤ e}

theorem boundedLanguage_mono {e f : Budget} (h : e ≤ f) :
    (boundedLanguage e : Set (Formula Action)) ⊆ boundedLanguage f :=
  fun _ hφ => le_trans hφ h

/-- Finite conjunction preserves any property closed under positive conjunction. -/
theorem Formula.finite_distinguish_of (T : Action → SetRel Process Process)
    (P : Formula Action → Prop)
    (conj : ∀ n clauses, (∀ i, P (clauses i)) → P (.conj n (fun _ => false) clauses))
    (p : Process) (Q : Set Process) (finiteQ : Q.Finite)
    (h : ∀ q ∈ Q, ∃ φ : Formula Action, P φ ∧ φ.distinguishes T p q) :
    ∃ φ : Formula Action, P φ ∧ φ.satisfies T p ∧ ∀ q ∈ Q, ¬ φ.satisfies T q := by
  classical
  let : Fintype Q := finiteQ.fintype
  let ψ : Q → Formula Action := fun q => Classical.choose (h q q.property)
  let equiv := Fintype.equivFin Q
  refine ⟨.conj (Fintype.card Q) (fun _ => false) (fun i => ψ (equiv.symm i)),
    conj _ _ (fun i => (Classical.choose_spec (h _ (equiv.symm i).property)).1), ?_, ?_⟩
  · intro i
    exact (Classical.choose_spec (h _ (equiv.symm i).property)).2.1
  · intro q hq hconj
    have sat := hconj (equiv ⟨q, hq⟩)
    exact (Classical.choose_spec (h q hq)).2.2 (by simpa [ψ] using sat)

/-- A finite set of pairwise distinctions can be combined into one distinction. -/
theorem Formula.finite_distinguish_set (T : Action → SetRel Process Process)
    (p : Process) (Q : Set Process) (finiteQ : Q.Finite)
    (h : ∀ q ∈ Q, ∃ φ : Formula Action, φ.distinguishes T p q) :
    ∃ φ : Formula Action, φ.satisfies T p ∧ ∀ q ∈ Q, ¬ φ.satisfies T q := by
  obtain ⟨φ, _, hp, hQ⟩ := Formula.finite_distinguish_of T (fun _ => True)
    (fun _ _ _ => trivial) p Q finiteQ (fun q hq => by
      obtain ⟨φ, hφ⟩ := h q hq
      exact ⟨φ, trivial, hφ⟩)
  exact ⟨φ, hp, hQ⟩

/-- A finite family of pairwise distinguishing formulas can be conjoined. -/
theorem Formula.finite_distinguish (T : Action → SetRel Process Process) [Finite Process]
    (p : Process) (Q : Set Process)
    (h : ∀ q ∈ Q, ∃ φ : Formula Action, φ.distinguishes T p q) :
    ∃ φ : Formula Action, φ.satisfies T p ∧ ∀ q ∈ Q, ¬ φ.satisfies T q := by
  exact Formula.finite_distinguish_set T p Q (Set.toFinite Q) h

/-- A finite set of positive pairwise distinctions can be combined positively. -/
theorem Formula.finite_positive_distinguish_set (T : Action → SetRel Process Process)
    (p : Process) (Q : Set Process) (finiteQ : Q.Finite)
    (h : ∀ q ∈ Q, ∃ φ : Formula Action, φ.positive ∧ φ.distinguishes T p q) :
    ∃ φ : Formula Action, φ.positive ∧ φ.satisfies T p ∧
      ∀ q ∈ Q, ¬ φ.satisfies T q :=
  Formula.finite_distinguish_of T Formula.positive
    (fun _ _ h i => ⟨rfl, h i⟩) p Q finiteQ h

/-- Finite-state positive pairwise distinctions can be combined positively. -/
theorem Formula.finite_positive_distinguish (T : Action → SetRel Process Process) [Finite Process]
    (p : Process) (Q : Set Process)
    (h : ∀ q ∈ Q, ∃ φ : Formula Action, φ.positive ∧ φ.distinguishes T p q) :
    ∃ φ : Formula Action, φ.positive ∧ φ.satisfies T p ∧
      ∀ q ∈ Q, ¬ φ.satisfies T q :=
  Formula.finite_positive_distinguish_set T p Q (Set.toFinite Q) h

private theorem cast_max (x y : ℕ) : ((max x y : ℕ) : ℕ∞) = max (x : ℕ∞) y :=
  (show Monotone (fun z : ℕ => (z : ℕ∞)) from fun _ _ h => ENat.natCast_le_natCast.mpr h).map_max

private theorem cast_sup_bound {ι : Type*} (s : Finset ι) (f : ι → ℕ) {b : ℕ∞}
    (h : ∀ i ∈ s, (f i : ℕ∞) ≤ b) : ((s.sup f : ℕ) : ℕ∞) ≤ b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sup_cons, cast_max, max_le_iff]
    exact ⟨h i (by simp), ih (fun j hj => h j (by simp [hj]))⟩

/-- A positive conjunction preserves a common bound on its clauses' negation depth. -/
theorem Formula.positive_conjunction_negation_bound (n : ℕ)
    (clauses : Fin n → Formula Action) (bound : ℕ∞)
    (h : ∀ i, ((clauses i).price 5 : ℕ∞) ≤ bound) :
    (((Formula.conj n (fun _ => false) clauses).price 5 : ℕ) : ℕ∞) ≤ bound := by
  rw [Formula.positive_conjunction_negation_price]
  exact cast_sup_bound _ _ (fun i _ => h i)

/-- Contribution of one signed clause to the maximum over child prices. -/
abbrev signedCost (neg : Bool) (φ : Formula Action) (k : Fin 6) : ℕ :=
  if neg then negativePrice φ.price k else φ.price k

/-- Bound a conjunction by its signed child prices and positive/negative observation depths. -/
theorem signed_conjunction_bound (n : ℕ) (s : Fin n → Bool)
    (f : Fin n → Formula Action) {e b : Budget} (le : e ≤ b) (paid : e 1 + 1 ≤ b 1)
    (cost : ∀ i k, (signedCost (s i) (f i) k : ℕ∞) ≤ e k)
    (obs : ∀ i, ((f i).price 0 : ℕ∞) ≤ if s i then e 4 else e 2)
    (pair : ∀ i j, i ≠ j → s i = false → s j = false →
      (min ((f i).price 0) ((f j).price 0) : ℕ∞) ≤ e 3) :
    priceBudget (.conj n s f) ≤ b := by
  intro k
  unfold priceBudget Formula.price conjunctionPrice
  rw [cast_max, max_le_iff]
  refine ⟨(cast_sup_bound _ _ (fun i _ => cost i k)).trans (le k), ?_⟩
  split_ifs with h₁ h₂ h₃ h₄
  · subst k
    rw [add_comm, Nat.cast_add, Nat.cast_one]
    apply le_trans _ paid
    apply add_le_add_left
    apply cast_sup_bound
    intro i _
    have h := cost i 1
    cases hs : s i <;> simpa [signedCost, hs, negativePrice] using h
  · subst k
    apply le_trans _ (le 2)
    apply cast_sup_bound
    intro i _
    have := obs i
    cases hs : s i <;> simp_all
  · subst k
    apply le_trans _ (le 3)
    unfold secondPositiveDepth
    apply cast_sup_bound
    rintro ⟨i, j⟩ _
    split_ifs with h
    · exact_mod_cast pair i j h.1 h.2.1 h.2.2
    · simp
  · subst k
    apply le_trans _ (le 4)
    apply cast_sup_bound
    intro i _
    have := obs i
    cases hs : s i <;> simp_all
  · simp

end

end Papers.arxiv_2303_08904
