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

public import Papers.arxiv_2303_08904.Main
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases

namespace Papers.arxiv_2303_08904

public section

universe u v

/-- Definition 2: finite-width Hennessy–Milner formulas. A true polarity denotes negation. -/
inductive Formula (Action : Type u) : Type u
  | observe (action : Action) (continuation : Formula Action)
  | conj (width : ℕ) (negative : Fin width → Bool) (clauses : Fin width → Formula Action)

variable {Action : Type u} {Process : Type v}

/-- Definition 2: satisfaction in a labeled transition system. -/
@[expose] def Formula.satisfies (T : Action → SetRel Process Process) :
    Formula Action → Process → Prop
  | .observe a φ, p => ∃ q, (p, q) ∈ T a ∧ φ.satisfies T q
  | .conj _ negative clauses, p =>
      ∀ i, if negative i then ¬ (clauses i).satisfies T p else (clauses i).satisfies T p

/-- The positive Hennessy–Milner fragment contains no negative clauses. -/
@[expose] def Formula.positive : Formula Action → Prop
  | .observe _ φ => φ.positive
  | .conj _ negative clauses => ∀ i, negative i = false ∧ (clauses i).positive

/-- Definition 3: a formula distinguishes its first process from its second. -/
@[expose] def Formula.distinguishes (T : Action → SetRel Process Process) (φ : Formula Action)
    (p q : Process) : Prop :=
  φ.satisfies T p ∧ ¬ φ.satisfies T q

/-- Definition 3: the preorder induced by a language of formulas. -/
def languagePreorder (T : Action → SetRel Process Process) (L : Set (Formula Action))
    (p q : Process) : Prop :=
  ∀ φ ∈ L, ¬ φ.distinguishes T p q

/-- Definition 3: equivalence is the intersection of the preorder and its converse. -/
def languageEquiv (T : Action → SetRel Process Process) (L : Set (Formula Action))
    (p q : Process) : Prop :=
  languagePreorder T L p q ∧ languagePreorder T L q p

theorem languagePreorder_iff (T : Action → SetRel Process Process) (L : Set (Formula Action))
    (p q : Process) :
    languagePreorder T L p q ↔ ∀ φ ∈ L, φ.satisfies T p → φ.satisfies T q := by
  classical
  simp [languagePreorder, Formula.distinguishes]

theorem languagePreorder_refl (T : Action → SetRel Process Process) (L : Set (Formula Action))
    (p : Process) : languagePreorder T L p p := by
  rw [languagePreorder_iff]
  intro _ _ h
  exact h

theorem languagePreorder_trans (T : Action → SetRel Process Process) (L : Set (Formula Action))
    {p q r : Process} (hpq : languagePreorder T L p q) (hqr : languagePreorder T L q r) :
    languagePreorder T L p r := by
  rw [languagePreorder_iff] at hpq hqr ⊢
  exact fun φ hφ hp => hqr φ hφ (hpq φ hφ hp)

theorem languagePreorder_of_subset (T : Action → SetRel Process Process)
    {L M : Set (Formula Action)} (hLM : L ⊆ M) {p q : Process}
    (hpq : languagePreorder T M p q) : languagePreorder T L p q := by
  intro φ hφ
  exact hpq φ (hLM hφ)

/-- The empty conjunction is true at every process. -/
@[expose] def Formula.truth : Formula Action := .conj 0 Fin.elim0 Fin.elim0

theorem Formula.truth_satisfies (T : Action → SetRel Process Process) (p : Process) :
    (Formula.truth : Formula Action).satisfies T p := by
  intro i
  exact Fin.elim0 i

/-- A conjunction containing exactly one negative clause. -/
def Formula.notClause (φ : Formula Action) : Formula Action :=
  .conj 1 (fun _ => true) (fun _ => φ)

theorem Formula.notClause_satisfies (T : Action → SetRel Process Process)
    (φ : Formula Action) (p : Process) :
    (Formula.notClause φ).satisfies T p ↔ ¬ φ.satisfies T p := by
  simp [Formula.notClause, Formula.satisfies]

/-- The observation case of distinction soundness. -/
theorem Formula.observe_distinguishes (T : Action → SetRel Process Process)
    {a : Action} {φ : Formula Action} {p p' : Process} {Q : Set Process}
    (step : (p, p') ∈ T a) (sat : φ.satisfies T p')
    (notSat : ∀ q ∈ setStep T Q a, ¬ φ.satisfies T q) :
    ∀ q ∈ Q, (Formula.observe a φ).distinguishes T p q := by
  intro q hq
  constructor
  · exact ⟨p', step, sat⟩
  · rintro ⟨q', step', sat'⟩
    exact notSat q' ⟨q, hq, step'⟩ sat'

/-- Definition 4: a six-dimensional finite expressiveness price. -/
abbrev Price := Fin 6 → ℕ

/-- The price of a negated clause. -/
@[expose] def negativePrice (e : Price) : Price :=
  fun k => if k = 5 then e k + 1 else e k

/-- The largest depth remaining after one deepest positive clause is removed. -/
@[expose] def secondPositiveDepth (n : ℕ) (negative : Fin n → Bool) (prices : Fin n → Price) : ℕ :=
  (Finset.univ : Finset (Fin n × Fin n)).sup fun ij =>
    if ij.1 ≠ ij.2 ∧ negative ij.1 = false ∧ negative ij.2 = false then
      min (prices ij.1 0) (prices ij.2 0)
    else 0

/-- The other-positive budget allows at most one exceptional clause, even for infinite families. -/
theorem pairwise_depth_bound_iff_exception {ι α : Type*} [LinearOrder α]
    (positive : ι → Prop) (depth : ι → α) (b : α) :
    (∀ i j, i ≠ j → positive i → positive j → min (depth i) (depth j) ≤ b) ↔
      ∃ r : Option ι, (∀ i, r = some i → positive i) ∧
        ∀ i, positive i → r ≠ some i → depth i ≤ b := by
  classical
  constructor
  · intro pairs
    by_cases h : ∃ i, positive i ∧ b < depth i
    · obtain ⟨r, hr, large⟩ := h
      refine ⟨some r, by rintro i ⟨⟩; exact hr, ?_⟩
      intro i hi other
      exact (min_le_iff.mp (pairs r i (fun eq => other (congrArg some eq)) hr hi)).resolve_left
        (not_le_of_gt large)
    · exact ⟨none, by simp, fun i hi _ => le_of_not_gt (fun gt => h ⟨i, hi, gt⟩)⟩
  · rintro ⟨r, _, bound⟩ i j ne hi hj
    by_cases ex : r = some i
    · exact (min_le_right _ _).trans (bound j hj (fun h => ne (Option.some.inj (ex.symm.trans h))))
    · exact (min_le_left _ _).trans (bound i hi ex)

/-- Budget form of the fourth coordinate, without selecting a deepest clause. -/
theorem secondPositiveDepth_le_iff (n : ℕ) (negative : Fin n → Bool)
    (prices : Fin n → Price) (b : ℕ) :
    secondPositiveDepth n negative prices ≤ b ↔
      ∃ r : Option (Fin n), (∀ i, r = some i → negative i = false) ∧
        ∀ i, negative i = false → r ≠ some i → prices i 0 ≤ b := by
  rw [← pairwise_depth_bound_iff_exception (fun i => negative i = false) (fun i => prices i 0)]
  simp only [secondPositiveDepth, Finset.sup_le_iff, Finset.mem_univ, true_implies, Prod.forall]
  constructor
  · intro h i j ne hi hj
    simpa [ne, hi, hj] using h i j
  · intro h i j
    split_ifs with ok
    · exact h i j ok.1 ok.2.1 ok.2.2
    · exact Nat.zero_le _

/-- The pairwise formula agrees with removing any one maximal positive clause. -/
theorem secondPositiveDepth_eq (n : ℕ) (negative : Fin n → Bool) (prices : Fin n → Price)
    (r : Fin n) (hr : negative r = false)
    (hmax : ∀ i, negative i = false → prices i 0 ≤ prices r 0) :
    secondPositiveDepth n negative prices =
      (Finset.univ.erase r).sup (fun i => if negative i then 0 else prices i 0) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨i, j⟩ _
    dsimp only [secondPositiveDepth]
    split_ifs with h
    · obtain ⟨hne, hi, hj⟩ := h
      by_cases hir : i = r
      · subst i
        have hjr : j ≠ r := Ne.symm hne
        have hmem : j ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hjr, Finset.mem_univ _⟩
        have hs := Finset.le_sup (f := fun i => if negative i then 0 else prices i 0) hmem
        simp only [hj, Bool.false_eq_true, ↓reduceIte] at hs
        exact le_trans (min_le_right _ _) hs
      · have hmem : i ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hir, Finset.mem_univ _⟩
        have hs := Finset.le_sup (f := fun i => if negative i then 0 else prices i 0) hmem
        simp only [hi, Bool.false_eq_true, ↓reduceIte] at hs
        exact le_trans (min_le_left _ _) hs
    · exact Nat.zero_le _
  · apply Finset.sup_le
    intro i hi
    have hir : i ≠ r := (Finset.mem_erase.mp hi).1
    cases hni : negative i with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmem : (i, r) ∈ (Finset.univ : Finset (Fin n × Fin n)) := Finset.mem_univ _
      have hs := Finset.le_sup
        (f := fun ij : Fin n × Fin n =>
          if ij.1 ≠ ij.2 ∧ negative ij.1 = false ∧ negative ij.2 = false then
            min (prices ij.1 0) (prices ij.2 0)
          else 0) hmem
      have hs' : min (prices i 0) (prices r 0) ≤ secondPositiveDepth n negative prices := by
        simpa [secondPositiveDepth, hir, hni, hr] using hs
      exact le_trans (le_min le_rfl (hmax i hni)) hs'

/-- The price contribution of a finite conjunction in Definition 5. -/
@[expose] def conjunctionPrice (n : ℕ) (negative : Fin n → Bool) (prices : Fin n → Price) : Price :=
  fun k =>
    let child := (Finset.univ : Finset (Fin n)).sup fun i =>
      if negative i then negativePrice (prices i) k else prices i k
    let positiveDepth := (Finset.univ : Finset (Fin n)).sup fun i =>
      if negative i then 0 else prices i 0
    let secondDepth := secondPositiveDepth n negative prices
    let negativeDepth := (Finset.univ : Finset (Fin n)).sup fun i =>
      if negative i then prices i 0 else 0
    max child (if k = 1 then
      1 + (Finset.univ : Finset (Fin n)).sup (fun i => prices i 1)
    else if k = 2 then positiveDepth
    else if k = 3 then secondDepth
    else if k = 4 then negativeDepth
    else 0)

/-- Every clause's price contributes to its enclosing conjunction. -/
theorem conjunctionPrice_child_le (n : ℕ) (negative : Fin n → Bool)
    (prices : Fin n → Price) (i : Fin n) (k : Fin 6) :
    prices i k ≤ conjunctionPrice n negative prices k := by
  have h := Finset.le_sup (f := fun j : Fin n =>
    if negative j then negativePrice (prices j) k else prices j k) (Finset.mem_univ i)
  have h' : prices i k ≤
      (if negative i then negativePrice (prices i) k else prices i k) := by
    cases negative i <;> simp [negativePrice]
    split_ifs <;> simp
  exact le_trans h' (le_trans h (le_max_left _ _))

/-- All but at most one positive clause fit the conjunction's other-positive budget. -/
theorem conjunctionPrice_exception (n : ℕ) (negative : Fin n → Bool)
    (prices : Fin n → Price) :
    ∃ r : Option (Fin n), (∀ i, r = some i → negative i = false) ∧
      ∀ i, negative i = false → r ≠ some i → prices i 0 ≤ conjunctionPrice n negative prices 3 :=
  (secondPositiveDepth_le_iff ..).1 (le_max_right _ _)

/-- Every clause's conjunction depth is strictly below that of its conjunction. -/
theorem conjunctionPrice_child_depth (n : ℕ) (negative : Fin n → Bool)
    (prices : Fin n → Price) (i : Fin n) :
    prices i 1 + 1 ≤ conjunctionPrice n negative prices 1 := by
  have h := Finset.le_sup (f := fun j : Fin n => prices j 1) (Finset.mem_univ i)
  have h' : prices i 1 + 1 ≤ 1 + Finset.univ.sup (fun j : Fin n => prices j 1) := by omega
  exact le_trans h' (le_max_right _ _)

/-- A positive clause's observation depth contributes to the third coordinate. -/
theorem conjunctionPrice_positive_depth (n : ℕ) (negative : Fin n → Bool)
    (prices : Fin n → Price) (i : Fin n) (hi : negative i = false) :
    prices i 0 ≤ conjunctionPrice n negative prices 2 := by
  have h := Finset.le_sup (f := fun j : Fin n =>
    if negative j then 0 else prices j 0) (Finset.mem_univ i)
  exact le_trans (by simpa [hi] using h) (le_max_right _ _)

/-- A negative clause's observation depth contributes to the fifth coordinate. -/
theorem conjunctionPrice_negative_depth (n : ℕ) (negative : Fin n → Bool)
    (prices : Fin n → Price) (i : Fin n) (hi : negative i = true) :
    prices i 0 ≤ conjunctionPrice n negative prices 4 := by
  have h := Finset.le_sup (f := fun j : Fin n =>
    if negative j then prices j 0 else 0) (Finset.mem_univ i)
  exact le_trans (by simpa [hi] using h) (le_max_right _ _)

/-- Negating a clause costs one unit of negation depth. -/
theorem conjunctionPrice_negative_negations (n : ℕ) (negative : Fin n → Bool)
    (prices : Fin n → Price) (i : Fin n) (hi : negative i = true) :
    prices i 5 + 1 ≤ conjunctionPrice n negative prices 5 := by
  have h := Finset.le_sup (f := fun j : Fin n =>
    if negative j then negativePrice (prices j) 5 else prices j 5) (Finset.mem_univ i)
  exact le_trans (by simpa [hi, negativePrice] using h) (le_max_left _ _)

/-- A positive clause no deeper than another contributes to the fourth coordinate. -/
theorem conjunctionPrice_second_depth (n : ℕ) (negative : Fin n → Bool)
    (prices : Fin n → Price) (i r : Fin n) (hne : i ≠ r)
    (hi : negative i = false) (hr : negative r = false) (hdepth : prices i 0 ≤ prices r 0) :
    prices i 0 ≤ conjunctionPrice n negative prices 3 := by
  have h := Finset.le_sup (f := fun ij : Fin n × Fin n =>
    if ij.1 ≠ ij.2 ∧ negative ij.1 = false ∧ negative ij.2 = false then
      min (prices ij.1 0) (prices ij.2 0) else 0) (Finset.mem_univ (i, r))
  have h' : prices i 0 ≤ secondPositiveDepth n negative prices := by
    simpa [secondPositiveDepth, hne, hi, hr, min_eq_left hdepth] using h
  exact le_trans h' (le_max_right _ _)

/-- The second-largest positive observation depth cannot exceed the largest. -/
theorem secondPositiveDepth_le_positiveDepth (n : ℕ) (negative : Fin n → Bool)
    (prices : Fin n → Price) :
    secondPositiveDepth n negative prices ≤
      Finset.univ.sup (fun i : Fin n => if negative i then 0 else prices i 0) := by
  apply Finset.sup_le
  rintro ⟨i, j⟩ _
  dsimp only [secondPositiveDepth]
  split_ifs with h
  · have hs := Finset.le_sup (f := fun i : Fin n =>
      if negative i then 0 else prices i 0) (Finset.mem_univ i)
    exact le_trans (min_le_left _ _) (by simpa [h.2.1] using hs)
  · exact Nat.zero_le _

/-- Definition 5: expressiveness price of a formula. -/
@[expose] def Formula.price : Formula Action → Price
  | .observe _ φ => fun k => if k = 0 then φ.price k + 1 else φ.price k
  | .conj n negative clauses => conjunctionPrice n negative fun i => (clauses i).price

/-- A positive conjunction has the maximum negation depth of its clauses. -/
theorem Formula.positive_conjunction_negation_price (n : ℕ)
    (clauses : Fin n → Formula Action) :
    (Formula.conj n (fun _ => false) clauses).price 5 =
      Finset.univ.sup (fun i => (clauses i).price 5) := by
  simp [Formula.price, conjunctionPrice]

/-- Negating a formula adds exactly one unit of negation depth. -/
theorem Formula.notClause_negation_price (φ : Formula Action) :
    (Formula.notClause φ).price 5 = φ.price 5 + 1 := by
  simp [Formula.notClause, Formula.price, conjunctionPrice, negativePrice]

/-- The empty conjunction has exactly one unit of conjunction depth. -/
theorem Formula.truth_price :
    (Formula.truth : Formula Action).price = ![0, 1, 0, 0, 0, 0] := by
  funext k
  fin_cases k <;> rfl

/-- A conjunction adds one to the maximum conjunction depth of its clauses. -/
theorem Formula.conj_price_depth (n : ℕ) (negative : Fin n → Bool)
    (clauses : Fin n → Formula Action) :
    (Formula.conj n negative clauses).price 1 =
      1 + Finset.univ.sup (fun i => (clauses i).price 1) := by
  simp [Formula.price, conjunctionPrice, negativePrice]

/-- Every formula contains at least one conjunction. -/
theorem Formula.price_depth_pos (φ : Formula Action) : 1 ≤ φ.price 1 := by
  induction φ with
  | observe a φ ih => simpa [Formula.price] using ih
  | conj n negative clauses ih =>
      rw [Formula.conj_price_depth]
      exact Nat.le_add_right _ _

/-- The second-positive-depth coordinate never exceeds the positive-depth coordinate. -/
theorem Formula.price_second_le_positive (φ : Formula Action) : φ.price 3 ≤ φ.price 2 := by
  induction φ with
  | observe a φ ih => simpa [Formula.price] using ih
  | conj n negative clauses ih =>
      have hchild :
          Finset.univ.sup (fun i : Fin n => (clauses i).price 3) ≤
            Finset.univ.sup (fun i : Fin n => (clauses i).price 2) := by
        apply Finset.sup_le
        intro i _
        exact le_trans (ih i) (Finset.le_sup (f := fun j : Fin n => (clauses j).price 2)
          (Finset.mem_univ i))
      have hsecond := secondPositiveDepth_le_positiveDepth n negative (fun i => (clauses i).price)
      simpa [Formula.price, conjunctionPrice, negativePrice] using max_le_max hchild hsecond

/-- Positive formulas use neither negative-observation nor negation energy. -/
theorem Formula.positive_price (φ : Formula Action) (h : φ.positive) :
    φ.price 4 = 0 ∧ φ.price 5 = 0 := by
  induction φ with
  | observe a φ ih =>
      simpa [Formula.price, Formula.positive] using ih h
  | conj n negative clauses ih =>
      have hneg : negative = fun _ => false := funext (fun i => (h i).1)
      subst negative
      have h4 : ∀ i, (clauses i).price 4 = 0 := fun i => (ih i (h i).2).1
      have h5 : ∀ i, (clauses i).price 5 = 0 := fun i => (ih i (h i).2).2
      constructor <;> simp [Formula.price, conjunctionPrice, h4, h5]

/-- Every formula with zero negation price belongs to the positive fragment. -/
theorem Formula.positive_of_price_zero (φ : Formula Action) (h : φ.price 5 = 0) :
    φ.positive := by
  induction φ with
  | observe a φ ih =>
      exact ih (by simpa [Formula.price] using h)
  | conj n negative clauses ih =>
      change conjunctionPrice n negative (fun j => (clauses j).price) 5 = 0 at h
      intro i
      have child : (clauses i).price 5 = 0 := by
        have hc := conjunctionPrice_child_le n negative (fun j => (clauses j).price) i 5
        exact Nat.eq_zero_of_le_zero (by simpa [h] using hc)
      have polarity : negative i = false := by
        cases hi : negative i with
        | false => rfl
        | true =>
            have hc := conjunctionPrice_negative_negations n negative
              (fun j => (clauses j).price) i hi
            simp [h] at hc
      exact ⟨polarity, ih i child⟩

/-- Example 2: the price of an observation followed by a negative observation. -/
theorem example_price (a b : Action) :
    (Formula.observe a (Formula.notClause (Formula.observe b Formula.truth))).price =
      ![2, 2, 0, 0, 1, 1] := by
  funext k
  fin_cases k <;> rfl

/-- Example 2: the price of the corresponding negated observation. -/
theorem example_negated_price (a b : Action) :
    (Formula.notClause
      (Formula.observe a (Formula.notClause (Formula.observe b Formula.truth)))).price =
      ![2, 3, 0, 0, 2, 2] := by
  funext k
  fin_cases k <;> rfl

theorem not_observation_truth_price (a : Action) :
    (Formula.notClause (Formula.observe a Formula.truth)).price = ![1, 2, 0, 0, 1, 1] := by
  funext k
  fin_cases k <;> rfl

theorem two_observations_price (a b : Action) :
    (Formula.conj 2 (fun _ => false)
      ![Formula.observe a Formula.truth, Formula.observe b Formula.truth]).price =
      ![1, 2, 1, 1, 0, 0] := by
  funext k
  fin_cases k <;> rfl

example (a : Action) :
    (Formula.conj 3 (fun _ => false)
      ![Formula.observe a Formula.truth,
        Formula.observe a (Formula.observe a Formula.truth),
        Formula.observe a (Formula.observe a (Formula.observe a Formula.truth))]).price =
      ![3, 2, 3, 2, 0, 0] := by
  funext k
  fin_cases k <;> rfl

example (a : Action) :
    (Formula.conj 2 (fun _ => false)
      ![Formula.observe a Formula.truth, Formula.observe a Formula.truth]).price =
      ![1, 2, 1, 1, 0, 0] := by
  funext k
  fin_cases k <;> rfl

example :
    let T : Unit → SetRel Bool Bool := fun _ => {pq | pq.1 = false ∧ pq.2 = true}
    (Formula.observe () Formula.truth).distinguishes T false true := by
  simp [Formula.distinguishes, Formula.satisfies, Formula.truth_satisfies]

end

end Papers.arxiv_2303_08904
