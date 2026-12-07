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

public import Papers.arxiv_2303_08904.Soundness
import Mathlib.Tactic.FinCases

namespace Papers.arxiv_2303_08904

public section

universe u v

variable {Action : Type u} {Process : Type v}

private theorem attacker_top {T : Action → SetRel Process Process} {p : Process}
    {Q : Set Process} {u : Update} {next : Position Process}
    (move : Move T (.attacker p Q) u next) (win : Winning T next ⊤) :
    Winning T (.attacker p Q) ⊤ := by
  apply Winning.attacker move (Update.legal_top u)
  simpa only [Update.result_top] using win

private theorem clause_top {T : Action → SetRel Process Process} {p q : Process}
    {u : Update} {next : Position Process}
    (move : Move T (.clause p q) u next) (win : Winning T next ⊤) :
    Winning T (.clause p q) ⊤ := by
  apply Winning.clause move (Update.legal_top u)
  simpa only [Update.result_top] using win

private theorem defender_top {T : Action → SetRel Process Process} {p : Process}
    {Q R : Set Process} (win : ∀ u next, Move T (.defender p Q R) u next → Winning T next ⊤) :
    Winning T (.defender p Q R) ⊤ := by
  apply Winning.defender
  · intro u _ _
    exact Update.legal_top u
  · intro u next move
    simpa only [Update.result_top] using win u next move

/-- The price of an empty conjunction is sufficient to win against no opponents. -/
theorem truth_winning_price (T : Action → SetRel Process Process) (p : Process) :
    Winning T (.attacker p ∅) (priceBudget (Formula.truth : Formula Action)) := by
  apply attacker_empty_winning
  simp [priceBudget, Formula.truth_price]

/-- An observation pays exactly one unit of the observation coordinate. -/
theorem observation_price_update (a : Action) (φ : Formula Action) :
    let u : Update := ![.decrement, .keep, .keep, .keep, .keep, .keep]
    u.legal (priceBudget (.observe a φ)) ∧
      u.result (priceBudget (.observe a φ)) = priceBudget φ := by
  constructor
  · intro k hk
    fin_cases k <;> simp_all [priceBudget, Formula.price]
  · funext k
    fin_cases k <;> simp [Update.result, priceBudget, Formula.price]

/-- The observation step preserves exact-price completeness. -/
theorem observation_winning_price (T : Action → SetRel Process Process) (a : Action)
    (φ : Formula Action) {p p' : Process} {Q : Set Process} (step : (p, p') ∈ T a)
    (win : Winning T (.attacker p' (setStep T Q a)) (priceBudget φ)) :
    Winning T (.attacker p Q) (priceBudget (.observe a φ)) := by
  obtain ⟨legal, result⟩ := observation_price_update a φ
  apply Winning.attacker (Move.observation a step) legal
  rwa [result]

/-- The conjunction challenge leaves enough energy for every child formula. -/
theorem conjunction_child_after_challenge (n : ℕ) (negative : Fin n → Bool)
    (clauses : Fin n → Formula Action) (i : Fin n) :
    priceBudget (clauses i) ≤
      Update.result ![.keep, .decrement, .keep, .keep, .keep, .keep]
        (priceBudget (.conj n negative clauses)) := by
  have base (k : Fin 6) : priceBudget (clauses i) k ≤ priceBudget (.conj n negative clauses) k := by
    change ((clauses i).price k : ℕ∞) ≤
      (conjunctionPrice n negative (fun j => (clauses j).price) k : ℕ∞)
    exact_mod_cast conjunctionPrice_child_le n negative (fun j => (clauses j).price) i k
  have depth : priceBudget (clauses i) 1 ≤ priceBudget (.conj n negative clauses) 1 - 1 := by
    change ((clauses i).price 1 : ℕ∞) ≤
      (conjunctionPrice n negative (fun j => (clauses j).price) 1 : ℕ∞) - 1
    have h := Nat.le_sub_of_add_le
      (conjunctionPrice_child_depth n negative (fun j => (clauses j).price) i)
    have h' : ((clauses i).price 1 : ℕ∞) ≤
        ((conjunctionPrice n negative (fun j => (clauses j).price) 1 - 1 : ℕ) : ℕ∞) := by
      exact_mod_cast h
    simpa [ENat.natCast_sub] using h'
  intro k
  fin_cases k <;> first | exact depth | exact base _

/-- Reviving a positive clause preserves its entire price. -/
theorem conjunction_positive_after_revival (n : ℕ) (negative : Fin n → Bool)
    (clauses : Fin n → Formula Action) (i : Fin n) (hi : negative i = false) :
    priceBudget (clauses i) ≤
      Update.result ![.minWith 2, .keep, .keep, .keep, .keep, .keep]
        (Update.result ![.keep, .decrement, .keep, .keep, .keep, .keep]
          (priceBudget (.conj n negative clauses))) := by
  have base := conjunction_child_after_challenge n negative clauses i
  have positive : priceBudget (clauses i) 0 ≤ priceBudget (.conj n negative clauses) 2 := by
    change ((clauses i).price 0 : ℕ∞) ≤
      (conjunctionPrice n negative (fun j => (clauses j).price) 2 : ℕ∞)
    exact_mod_cast conjunctionPrice_positive_depth n negative (fun j => (clauses j).price) i hi
  intro k
  fin_cases k
  · exact le_min (base 0) positive
  all_goals exact base _

/-- A non-maximal positive clause can be answered and selected at its price. -/
theorem conjunction_positive_after_answer (n : ℕ) (negative : Fin n → Bool)
    (clauses : Fin n → Formula Action) (i r : Fin n) (hne : i ≠ r)
    (hi : negative i = false) (hr : negative r = false)
    (hdepth : (clauses i).price 0 ≤ (clauses r).price 0) :
    priceBudget (clauses i) ≤
      Update.result ![.minWith 3, .keep, .keep, .keep, .keep, .keep]
        (Update.result ![.keep, .keep, .keep, .minWith 2, .keep, .keep]
          (Update.result ![.keep, .decrement, .keep, .keep, .keep, .keep]
            (priceBudget (.conj n negative clauses)))) := by
  have base := conjunction_child_after_challenge n negative clauses i
  have positive : priceBudget (clauses i) 0 ≤ priceBudget (.conj n negative clauses) 2 := by
    change ((clauses i).price 0 : ℕ∞) ≤
      (conjunctionPrice n negative (fun j => (clauses j).price) 2 : ℕ∞)
    exact_mod_cast conjunctionPrice_positive_depth n negative (fun j => (clauses j).price) i hi
  have second : priceBudget (clauses i) 0 ≤ priceBudget (.conj n negative clauses) 3 := by
    change ((clauses i).price 0 : ℕ∞) ≤
      (conjunctionPrice n negative (fun j => (clauses j).price) 3 : ℕ∞)
    exact_mod_cast conjunctionPrice_second_depth n negative (fun j => (clauses j).price)
      i r hne hi hr hdepth
  have childOrder : priceBudget (clauses i) 3 ≤ priceBudget (clauses i) 2 := by
    change ((clauses i).price 3 : ℕ∞) ≤ ((clauses i).price 2 : ℕ∞)
    exact_mod_cast (clauses i).price_second_le_positive
  intro k
  fin_cases k
  · exact le_min (base 0) (le_min second positive)
  · exact base 1
  · exact base 2
  · exact le_min (base 3) (le_trans childOrder (base 2))
  · exact base 4
  · exact base 5

/-- A negative clause can be answered and selected at its price. -/
theorem conjunction_negative_after_answer (n : ℕ) (negative : Fin n → Bool)
    (clauses : Fin n → Formula Action) (i : Fin n) (hi : negative i = true) :
    priceBudget (clauses i) ≤
      Update.result ![.minWith 4, .keep, .keep, .keep, .keep, .decrement]
        (Update.result ![.keep, .keep, .keep, .minWith 2, .keep, .keep]
          (Update.result ![.keep, .decrement, .keep, .keep, .keep, .keep]
            (priceBudget (.conj n negative clauses)))) := by
  have base := conjunction_child_after_challenge n negative clauses i
  have negativeDepth : priceBudget (clauses i) 0 ≤ priceBudget (.conj n negative clauses) 4 := by
    change ((clauses i).price 0 : ℕ∞) ≤
      (conjunctionPrice n negative (fun j => (clauses j).price) 4 : ℕ∞)
    exact_mod_cast conjunctionPrice_negative_depth n negative (fun j => (clauses j).price) i hi
  have childOrder : priceBudget (clauses i) 3 ≤ priceBudget (clauses i) 2 := by
    change ((clauses i).price 3 : ℕ∞) ≤ ((clauses i).price 2 : ℕ∞)
    exact_mod_cast (clauses i).price_second_le_positive
  have negations : priceBudget (clauses i) 5 ≤ priceBudget (.conj n negative clauses) 5 - 1 := by
    change ((clauses i).price 5 : ℕ∞) ≤
      (conjunctionPrice n negative (fun j => (clauses j).price) 5 : ℕ∞) - 1
    have h := Nat.le_sub_of_add_le
      (conjunctionPrice_negative_negations n negative (fun j => (clauses j).price) i hi)
    have h' : ((clauses i).price 5 : ℕ∞) ≤
        ((conjunctionPrice n negative (fun j => (clauses j).price) 5 - 1 : ℕ) : ℕ∞) := by
      exact_mod_cast h
    simpa [ENat.natCast_sub] using h'
  intro k
  fin_cases k
  · exact le_min (base 0) negativeDepth
  · exact base 1
  · exact base 2
  · exact le_min (base 3) (le_trans childOrder (base 2))
  · exact base 4
  · exact negations

private theorem maximal_positive_clause (n : ℕ) (negative : Fin n → Bool)
    (clauses : Fin n → Formula Action) :
    ∃ r : Option (Fin n),
      (∀ i, negative i = false → ∃ j, r = some j) ∧
      ∀ j, r = some j → negative j = false ∧
        ∀ i, negative i = false → (clauses i).price 0 ≤ (clauses j).price 0 := by
  classical
  let positives := Finset.univ.filter (fun i : Fin n => negative i = false)
  by_cases h : positives.Nonempty
  · obtain ⟨j, hj, hmax⟩ :=
      Finset.exists_max_image positives (fun i => (clauses i).price 0) h
    refine ⟨some j, ?_, ?_⟩
    · intro i hi
      exact ⟨j, rfl⟩
    · intro k hk
      cases hk
      refine ⟨(Finset.mem_filter.mp hj).2, ?_⟩
      intro i hi
      exact hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  · refine ⟨none, ?_, ?_⟩
    · intro i hi
      exact (h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).elim
    · intro j hj
      cases hj

/-- A distinguishing conjunction wins at its price when its clauses do. -/
theorem conjunction_winning_price (T : Action → SetRel Process Process)
    (n : ℕ) (negative : Fin n → Bool) (clauses : Fin n → Formula Action)
    (childWins : ∀ i p Q, (clauses i).satisfies T p →
      (∀ q ∈ Q, ¬ (clauses i).satisfies T q) →
        Winning T (.attacker p Q) (priceBudget (clauses i)))
    (p : Process) (Q : Set Process)
    (hp : (Formula.conj n negative clauses).satisfies T p)
    (hQ : ∀ q ∈ Q, ¬ (Formula.conj n negative clauses).satisfies T q) :
    Winning T (.attacker p Q) (priceBudget (.conj n negative clauses)) := by
  classical
  obtain ⟨r, hasPositive, maximal⟩ := maximal_positive_clause n negative clauses
  let R : Set Process := {q | q ∈ Q ∧ ∃ i, r = some i ∧ ¬ (clauses i).satisfies T q}
  have subset : R ⊆ Q := fun _ h => h.1
  have depthNonzero : priceBudget (.conj n negative clauses) 1 ≠ 0 := by
    change (((Formula.conj n negative clauses).price 1 : ℕ) : ℕ∞) ≠ 0
    exact_mod_cast Nat.ne_of_gt (Formula.price_depth_pos (.conj n negative clauses))
  apply Winning.attacker (Move.challenge p Q R subset)
  · intro k hk
    fin_cases k <;> simp_all
  · apply Winning.defender
    · intro u next move
      cases move <;> intro k hk <;> fin_cases k <;> simp_all
    · intro u next move
      cases move with
      | revival _ _ _ nonempty =>
          obtain ⟨q, hq, i, hr, _⟩ := nonempty
          have hi := (maximal i hr).1
          have sat : (clauses i).satisfies T p := by simpa [hi] using hp i
          have notSat : ∀ q ∈ R, ¬ (clauses i).satisfies T q := by
            intro q ⟨_, j, hj, hn⟩
            have eq : j = i := Option.some.inj (hj.symm.trans hr)
            simpa [eq] using hn
          exact (childWins i p R sat notSat).mono
            (conjunction_positive_after_revival n negative clauses i hi)
      | @answer _ _ _ q hq =>
          obtain ⟨i, failed⟩ := not_forall.mp (hQ q hq.1)
          cases hi : negative i with
          | false =>
              have sat : (clauses i).satisfies T p := by simpa [hi] using hp i
              have notSat : ¬ (clauses i).satisfies T q := by simpa [hi] using failed
              obtain ⟨j, hr⟩ := hasPositive i hi
              obtain ⟨hj, hmax⟩ := maximal j hr
              have hne : i ≠ j := by
                intro eq
                subst i
                exact hq.2 ⟨hq.1, j, hr, notSat⟩
              apply Winning.clause (Move.positive p q)
              · intro k hk
                fin_cases k <;> simp_all
              · exact (childWins i p {q} sat (by simpa using notSat)).mono
                  (conjunction_positive_after_answer n negative clauses i j hne hi hj (hmax i hi))
          | true =>
              have notSat : ¬ (clauses i).satisfies T p := by simpa [hi] using hp i
              have sat : (clauses i).satisfies T q := by simpa [hi] using failed
              have ne : p ≠ q := by
                intro eq
                subst q
                exact notSat sat
              have negNonzero : priceBudget (.conj n negative clauses) 5 ≠ 0 := by
                change ((conjunctionPrice n negative (fun j => (clauses j).price) 5 : ℕ) : ℕ∞) ≠ 0
                have h := conjunctionPrice_negative_negations n negative
                  (fun j => (clauses j).price) i hi
                exact_mod_cast (show conjunctionPrice n negative
                  (fun j => (clauses j).price) 5 ≠ 0 by omega)
              apply Winning.clause (Move.negative ne)
              · intro k hk
                fin_cases k <;> simp_all [Update.result]
              · exact (childWins i q {p} sat (by simpa using notSat)).mono
                  (conjunction_negative_after_answer n negative clauses i hi)

/-- Every finite-width distinction wins with exactly its expressiveness price. -/
theorem Formula.winning_price (T : Action → SetRel Process Process) (φ : Formula Action)
    (p : Process) (Q : Set Process)
    (hp : φ.satisfies T p) (hQ : ∀ q ∈ Q, ¬ φ.satisfies T q) :
    Winning T (.attacker p Q) (priceBudget φ) := by
  induction φ generalizing p Q with
  | observe a φ ih =>
      obtain ⟨p', step, sat⟩ := hp
      apply observation_winning_price T a φ step
      apply ih p' (setStep T Q a) sat
      intro q' ⟨q, hq, step'⟩ hq'
      exact hQ q hq ⟨q', step', hq'⟩
  | conj n negative clauses ih =>
      exact conjunction_winning_price T n negative clauses ih p Q hp hQ

/-- The completeness direction of Theorem 3.1 holds for every budget. -/
theorem preorder_of_no_minimal_winning_below
    (T : Action → SetRel Process Process) (p q : Process) (e : Budget)
    (h : ∀ m, minimalWinning (Winning T (.attacker p {q})) m → ¬ m ≤ e) :
    languagePreorder T (boundedLanguage e) p q := by
  rw [languagePreorder_iff]
  intro φ hφ hp
  by_contra hn
  have win := φ.winning_price T p {q} hp (by simpa using hn)
  obtain ⟨m, hm, hme⟩ := minimalWinning_below (Winning T (.attacker p {q}))
    (priceBudget φ) win
  exact h m hm (le_trans hme hφ)

/-- The general correctness theorem now requires only price-bounded game soundness. -/
theorem spectroscopy_correctness_of_soundness
    (T : Action → SetRel Process Process) (p q : Process)
    (sound : ∀ e, Winning T (.attacker p {q}) e → ∃ φ : Formula Action,
      φ.distinguishes T p q ∧ priceBudget φ ≤ e)
    (e : Budget) :
    languagePreorder T (boundedLanguage e) p q ↔
      ∀ m, minimalWinning (Winning T (.attacker p {q})) m → ¬ m ≤ e := by
  apply spectroscopy_correctness_of_game_lemmas T p q sound
  intro φ ⟨hp, hq⟩
  exact φ.winning_price T p {q} hp (by simpa using hq)

example :
    let T : Unit → SetRel Bool Bool := fun _ => {pq | pq.1 = false ∧ pq.2 = true}
    Winning T (.attacker true {false}) ![1, 2, 0, 0, 1, 1] := by
  let T : Unit → SetRel Bool Bool := fun _ => {pq | pq.1 = false ∧ pq.2 = true}
  let φ : Formula Unit := Formula.notClause (.observe () Formula.truth)
  have hp : φ.satisfies T true := by
    simp [φ, Formula.notClause_satisfies, Formula.satisfies, T]
  have hq : ¬ φ.satisfies T false := by
    simp [φ, Formula.notClause_satisfies, Formula.satisfies, Formula.truth_satisfies, T]
  have win := φ.winning_price T true {false} hp (by simpa using hq)
  apply win.mono
  intro k
  fin_cases k <;> simp [priceBudget, φ, not_observation_truth_price]

example :
    let T : Bool → SetRel (Fin 3) (Fin 3) := fun a =>
      {pq | pq.2 = 0 ∧ (pq.1 = 0 ∨ (pq.1 = 1 ∧ a = false) ∨ (pq.1 = 2 ∧ a = true))}
    Winning T (.attacker 0 {1, 2}) ![1, 2, 1, 1, 0, 0] := by
  let T : Bool → SetRel (Fin 3) (Fin 3) := fun a =>
    {pq | pq.2 = 0 ∧ (pq.1 = 0 ∨ (pq.1 = 1 ∧ a = false) ∨ (pq.1 = 2 ∧ a = true))}
  let φ : Formula Bool := .conj 2 (fun _ => false)
    ![.observe false Formula.truth, .observe true Formula.truth]
  have hp : φ.satisfies T 0 := by
    intro i
    fin_cases i <;> simp [Formula.satisfies, Formula.truth_satisfies, T]
  have hQ : ∀ q ∈ ({1, 2} : Set (Fin 3)), ¬ φ.satisfies T q := by
    intro q hq hsat
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · have h := hsat 1
      simp [Formula.satisfies, T] at h
    · have h := hsat 0
      simp [Formula.satisfies, T] at h
  apply (φ.winning_price T 0 {1, 2} hp hQ).mono
  intro k
  fin_cases k <;> simp [priceBudget, φ, two_observations_price]

/-- The formula observing exactly a finite trace. -/
def traceFormula : List Action → Formula Action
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

/-- A distinguishing trace gives an attacker win at its exact formula price. -/
theorem trace_winning_price (T : Action → SetRel Process Process) (actions : List Action)
    (p : Process) (Q : Set Process)
    (hp : (traceFormula actions).satisfies T p)
    (hQ : ∀ q ∈ Q, ¬ (traceFormula actions).satisfies T q) :
    Winning T (.attacker p Q) (priceBudget (traceFormula actions)) :=
  Formula.winning_price T (traceFormula actions) p Q hp hQ

private def Position.needsConjunction : Position Process → Prop
  | .attacker _ _ => True
  | .clause _ _ => True
  | .defender _ Q R => Q.Nonempty ∨ R.Nonempty

/-- Every nonterminal winning position needs positive conjunction energy. -/
private theorem Winning.conjunctionEnergy {T : Action → SetRel Process Process}
    {pos : Position Process} {e : Budget} (win : Winning T pos e) :
    pos.needsConjunction → e 1 ≠ 0 := by
  induction win with
  | attacker move legal win ih =>
      intro _
      cases move with
      | observation a step => simpa [Update.result] using ih trivial
      | challenge p Q R subset => exact legal 1 rfl
  | clause move legal win ih =>
      intro _
      cases move with
      | positive p q => simpa [Update.result] using ih trivial
      | negative ne => simpa [Update.result] using ih trivial
  | defender legal win ih =>
      rintro (⟨q, hq⟩ | ⟨q, hq⟩)
      · have h := ih _ _ (Move.answer _ _ _ hq) trivial
        simpa [Update.result] using h
      · have h := ih _ _ (Move.revival _ _ _ ⟨q, hq⟩) trivial
        simpa [Update.result] using h

private def Position.traceWitness (T : Action → SetRel Process Process) :
    Position Process → Budget → Prop
  | .attacker p Q, e => e 1 ≤ 1 →
      ∃ actions : List Action, (traceFormula actions).satisfies T p ∧
        (∀ q ∈ Q, ¬ (traceFormula actions).satisfies T q) ∧
        priceBudget (traceFormula actions) ≤ e
  | _, _ => True

/-- At conjunction depth at most one, a winning strategy yields a price-bounded trace. -/
theorem Winning.distinguishing_trace_bounded {T : Action → SetRel Process Process}
    {p : Process} {Q : Set Process} {e : Budget} (win : Winning T (.attacker p Q) e)
    (depth : e 1 ≤ 1) :
    ∃ actions : List Action, (traceFormula actions).satisfies T p ∧
      (∀ q ∈ Q, ¬ (traceFormula actions).satisfies T q) ∧
      priceBudget (traceFormula actions) ≤ e := by
  have invariant : ∀ {pos : Position Process} {e : Budget}, Winning T pos e →
      pos.traceWitness T e := by
    intro pos e win
    induction win with
    | @attacker p0 Q0 e0 u next move legal win ih =>
        intro depth
        cases move with
        | observation a step =>
            have depth' : _ := ih (by simpa [Update.result] using depth)
            obtain ⟨actions, sat, notSat, bound⟩ := depth'
            refine ⟨a :: actions, ⟨_, step, sat⟩, ?_, ?_⟩
            · intro q hq
              rintro ⟨q', step', sat'⟩
              exact notSat q' ⟨q, hq, step'⟩ sat'
            · intro k
              fin_cases k
              · have h : (actions.length : ℕ∞) ≤ e0 0 - 1 := by
                  simpa [priceBudget, traceFormula_price, Update.result] using bound 0
                have positive : (1 : ℕ∞) ≤ e0 0 :=
                  Order.one_le_iff_ne_zero.mpr (legal 0 rfl)
                calc
                  priceBudget (traceFormula (a :: actions)) 0 = (actions.length : ℕ∞) + 1 := by
                    simp [priceBudget, traceFormula_price]
                  _ ≤ (e0 0 - 1) + 1 := by simpa [add_comm] using add_le_add_right h 1
                  _ = e0 0 := tsub_add_cancel_of_le positive
              all_goals
                solve
                | simp [priceBudget, traceFormula_price]
                | simpa [priceBudget, traceFormula_price, Update.result] using bound 1
        | challenge p Q R subset =>
            have empty : ¬ ((Q0 \ R).Nonempty ∨ R.Nonempty) := by
              intro nonempty
              apply win.conjunctionEnergy nonempty
              simpa [Update.result] using (tsub_eq_zero_iff_le.mpr depth)
            have Qempty : Q0 = ∅ := by
              apply Set.eq_empty_iff_forall_notMem.mpr
              intro q hq
              by_cases hr : q ∈ R
              · exact empty (Or.inr ⟨q, hr⟩)
              · exact empty (Or.inl ⟨q, hq, hr⟩)
            refine ⟨[], Formula.truth_satisfies T p0, ?_, ?_⟩
            · simp [Qempty]
            · intro k
              fin_cases k <;>
                simp [priceBudget, traceFormula_price, Order.one_le_iff_ne_zero, legal 1 rfl]
    | clause move legal win ih => trivial
    | defender legal win ih => trivial
  exact invariant win depth

/-- At conjunction depth at most one, a winning strategy yields a distinguishing trace. -/
theorem Winning.distinguishing_trace {T : Action → SetRel Process Process}
    {p : Process} {Q : Set Process} {e : Budget} (win : Winning T (.attacker p Q) e)
    (depth : e 1 ≤ 1) :
    ∃ actions : List Action, (traceFormula actions).satisfies T p ∧
      ∀ q ∈ Q, ¬ (traceFormula actions).satisfies T q := by
  obtain ⟨actions, hp, hQ, _⟩ := win.distinguishing_trace_bounded depth
  exact ⟨actions, hp, hQ⟩

/-- The trace coordinate from the paper's spectrum (Figure 3). -/
def traceBudget : Budget := ![⊤, 1, 0, 0, 0, 0]

theorem traceFormula_price_le (actions : List Action) :
    priceBudget (traceFormula actions) ≤ traceBudget := by
  intro k
  fin_cases k <;> simp [priceBudget, traceFormula_price, traceBudget]

/-- The trace-budget game wins precisely when a finite trace distinguishes the processes. -/
theorem winning_trace_iff (T : Action → SetRel Process Process) (p q : Process) :
    Winning T (.attacker p {q}) traceBudget ↔
      ∃ actions : List Action, (traceFormula actions).distinguishes T p q := by
  constructor
  · intro win
    obtain ⟨actions, hp, hn⟩ := win.distinguishing_trace (by simp [traceBudget])
    exact ⟨actions, hp, hn q (Set.mem_singleton q)⟩
  · rintro ⟨actions, hp, hq⟩
    have win := trace_winning_price T actions p {q} hp (by simpa using hq)
    exact win.mono (traceFormula_price_le actions)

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

/-- Soundness and completeness hold for every budget of conjunction depth at most one. -/
theorem winning_iff_bounded_distinction_of_depth_le_one
    (T : Action → SetRel Process Process) (p q : Process) (e : Budget) (depth : e 1 ≤ 1) :
    Winning T (.attacker p {q}) e ↔
      ∃ φ : Formula Action, φ.distinguishes T p q ∧ priceBudget φ ≤ e := by
  constructor
  · intro win
    obtain ⟨actions, hp, hn, bound⟩ := win.distinguishing_trace_bounded depth
    exact ⟨traceFormula actions, ⟨hp, hn q (Set.mem_singleton q)⟩, bound⟩
  · rintro ⟨φ, ⟨hp, hq⟩, bound⟩
    have hdepth : φ.price 1 ≤ 1 := by
      have h := le_trans (bound 1) depth
      simpa [priceBudget] using h
    obtain ⟨actions, rfl⟩ := φ.eq_trace_of_price_depth_le_one hdepth
    exact (trace_winning_price T actions p {q} hp (by simpa using hq)).mono bound

/-- Theorem 3.1 holds for every budget of conjunction depth at most one. -/
theorem spectroscopy_correctness_depth_le_one
    (T : Action → SetRel Process Process) (p q : Process) (e : Budget) (depth : e 1 ≤ 1) :
    languagePreorder T (boundedLanguage e) p q ↔
      ∀ m, minimalWinning (Winning T (.attacker p {q})) m → ¬ m ≤ e := by
  rw [languagePreorder_iff]
  constructor
  · intro preorder m hm hme
    obtain ⟨φ, ⟨hp, hq⟩, hφ⟩ :=
      (winning_iff_bounded_distinction_of_depth_le_one T p q e depth).1 (hm.1.mono hme)
    exact hq (preorder φ hφ hp)
  · intro noMinimal φ hφ hp
    by_contra hq
    have win := (winning_iff_bounded_distinction_of_depth_le_one T p q e depth).2
      ⟨φ, ⟨hp, hq⟩, hφ⟩
    obtain ⟨m, hm, hme⟩ := minimalWinning_below (Winning T (.attacker p {q})) e win
    exact noMinimal m hm hme

/-- Trace preorder is equivalent to the absence of an attacker win at the trace coordinate. -/
theorem trace_preorder_iff_no_win (T : Action → SetRel Process Process) (p q : Process) :
    languagePreorder T (boundedLanguage traceBudget) p q ↔
      ¬ Winning T (.attacker p {q}) traceBudget := by
  rw [languagePreorder_iff]
  constructor
  · intro preorder win
    obtain ⟨actions, hp, hq⟩ := (winning_trace_iff T p q).1 win
    exact hq (preorder _ ((trace_language_iff _).2 ⟨actions, rfl⟩) hp)
  · intro noWin φ hφ hp
    by_contra hq
    obtain ⟨actions, rfl⟩ := (trace_language_iff φ).1 hφ
    exact noWin ((winning_trace_iff T p q).2 ⟨actions, hp, hq⟩)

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

/-- Theorem 3.1 at the trace coordinate, without finiteness assumptions. -/
theorem spectroscopy_correctness_trace (T : Action → SetRel Process Process) (p q : Process) :
    languagePreorder T (boundedLanguage traceBudget) p q ↔
      ∀ m, minimalWinning (Winning T (.attacker p {q})) m → ¬ m ≤ traceBudget := by
  exact spectroscopy_correctness_depth_le_one T p q traceBudget (by simp [traceBudget])

/-- The enabledness coordinate from the paper's spectrum. -/
def enablednessBudget : Budget := ![1, 1, 0, 0, 0, 0]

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

/-- Theorem 3.1 at the enabledness coordinate, without finiteness assumptions. -/
theorem spectroscopy_correctness_enabledness (T : Action → SetRel Process Process)
    (p q : Process) :
    languagePreorder T (boundedLanguage enablednessBudget) p q ↔
      ∀ m, minimalWinning (Winning T (.attacker p {q})) m → ¬ m ≤ enablednessBudget :=
  spectroscopy_correctness_depth_le_one T p q enablednessBudget (by simp [enablednessBudget])

example :
    let T : Unit → SetRel Bool Bool := fun _ => {pq | pq.1 = false ∧ pq.2 = true}
    Winning T (.attacker false {true}) ![1, 1, 0, 0, 0, 0] ∧
      ¬ Winning T (.attacker false {true}) ![0, 1, 0, 0, 0, 0] := by
  let T : Unit → SetRel Bool Bool := fun _ => {pq | pq.1 = false ∧ pq.2 = true}
  constructor
  · apply (winning_iff_bounded_distinction_of_depth_le_one T false true _ (by simp)).2
    refine ⟨traceFormula [()], ?_, ?_⟩
    · simp [Formula.distinguishes, traceFormula_satisfies_iff, hasTrace, T]
    · intro k
      fin_cases k <;> simp [priceBudget, traceFormula_price]
  · intro win
    obtain ⟨actions, hp, hn, bound⟩ := win.distinguishing_trace_bounded (by simp)
    cases actions with
    | nil => exact hn true (Set.mem_singleton true) (Formula.truth_satisfies T true)
    | cons a actions =>
        have h := bound 0
        simp [priceBudget, traceFormula_price] at h

/-- Every finite-width distinction yields a spectroscopy-game win with unlimited energy. -/
theorem Formula.winning_top (T : Action → SetRel Process Process) (φ : Formula Action)
    (p : Process) (Q : Set Process)
    (hp : φ.satisfies T p) (hQ : ∀ q ∈ Q, ¬ φ.satisfies T q) :
    Winning T (.attacker p Q) ⊤ :=
  (φ.winning_price T p Q hp hQ).mono le_top

private def Position.avoidsBisimilar (T : Action → SetRel Process Process) :
    Position Process → Prop
  | .attacker p Q => ∀ q ∈ Q, ¬ SetRel.LabeledBisimilar T p T q
  | .clause p q => ¬ SetRel.LabeledBisimilar T p T q
  | .defender p Q R => ∀ q ∈ Q ∪ R, ¬ SetRel.LabeledBisimilar T p T q

/-- Every attacker-winning position separates the relevant processes from bisimilarity. -/
theorem Winning.not_bisimilar {T : Action → SetRel Process Process} {p q : Process}
    {Q : Set Process} {e : Budget} (win : Winning T (.attacker p Q) e) (hq : q ∈ Q) :
    ¬ SetRel.LabeledBisimilar T p T q := by
  have invariant : ∀ {pos : Position Process} {e : Budget}, Winning T pos e →
      pos.avoidsBisimilar T := by
    intro pos e win
    induction win with
    | attacker move legal win ih =>
        cases move with
        | observation a step =>
            intro q hq bisim
            obtain ⟨B, hB, related⟩ := SetRel.labeledBisimilar_iff.mp bisim
            obtain ⟨q', step', related'⟩ := hB.1.step related step
            exact ih q' ⟨q, hq, step'⟩ (SetRel.labeledBisimilar_iff.mpr ⟨B, hB, related'⟩)
        | challenge p Q R subset =>
            intro q hq bisim
            apply ih q
            · by_cases h : q ∈ R
              · exact Or.inr h
              · exact Or.inl ⟨hq, h⟩
            · exact bisim
    | clause move legal win ih =>
        cases move with
        | positive p q =>
            intro bisim
            exact ih _ (Set.mem_singleton _) bisim
        | negative ne =>
            intro bisim
            exact ih _ (Set.mem_singleton _) bisim.symm
    | defender legal win ih =>
        intro q hq bisim
        rcases hq with hq | hq
        · exact ih _ _ (Move.answer _ _ _ hq) bisim
        · exact ih _ _ (Move.revival _ _ _ ⟨q, hq⟩) q hq bisim
  exact invariant win q hq

/-- Unlimited-energy wins against individual opponents combine into one win. -/
theorem winning_top_union (T : Action → SetRel Process Process) (p : Process)
    (Q : Set Process) (win : ∀ q ∈ Q, Winning T (.attacker p {q}) ⊤) :
    Winning T (.attacker p Q) ⊤ := by
  have defWin : Winning T (.defender p Q ∅) ⊤ := by
    apply defender_top
    intro u next move
    cases move with
    | revival _ _ _ h => exact (Set.not_nonempty_empty h).elim
    | @answer _ _ _ q hq =>
        exact clause_top (Move.positive p q) (win q hq)
  apply attacker_top (Move.challenge p Q ∅ (Set.empty_subset Q))
  simpa using defWin

/-- On image-finite systems, unlimited-energy wins are exactly logical distinctions. -/
theorem winning_top_iff_distinguishes_imageFinite (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    Winning T (.attacker p {q}) ⊤ ↔ ∃ φ : Formula Action, φ.distinguishes T p q := by
  constructor
  · intro win
    exact win.distinguishes_imageFinite imageFinite
  · rintro ⟨φ, hp, hq⟩
    apply Formula.winning_top T φ p {q} hp
    simpa using hq

/-- On finite-state systems, unlimited-energy wins are exactly logical distinctions. -/
theorem winning_top_iff_distinguishes (T : Action → SetRel Process Process) [Finite Process]
    (p q : Process) :
    Winning T (.attacker p {q}) ⊤ ↔ ∃ φ : Formula Action, φ.distinguishes T p q :=
  winning_top_iff_distinguishes_imageFinite T (fun _ _ => Set.toFinite _) p q

/-- Unlimited-energy winning is symmetric via a negative decision. -/
theorem winning_top_symm (T : Action → SetRel Process Process)
    {p q : Process} (win : Winning T (.attacker p {q}) ⊤) :
    Winning T (.attacker q {p}) ⊤ := by
  have ne : q ≠ p := by
    intro eq
    subst q
    exact win.not_bisimilar (Set.mem_singleton _) (SetRel.LabeledBisimilar.refl T p)
  have clauseWin : Winning T (.clause q p) ⊤ := clause_top (Move.negative ne) win
  have defWin : Winning T (.defender q {p} ∅) ⊤ := by
    apply defender_top
    intro u next move
    cases move with
    | revival _ _ _ h => exact (Set.not_nonempty_empty h).elim
    | @answer _ _ _ r hr =>
        have eq : r = p := Set.mem_singleton_iff.mp hr
        subst r
        exact clauseWin
  apply attacker_top (Move.challenge q {p} ∅ (Set.empty_subset _))
  simpa using defWin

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

/-- The absence of an unlimited-energy win is a simulation. -/
theorem no_win_matches_step (T : Action → SetRel Process Process)
    {p q p' : Process} {a : Action} (noWin : ¬ Winning T (.attacker p {q}) ⊤)
    (step : (p, p') ∈ T a) :
    ∃ q', (q, q') ∈ T a ∧ ¬ Winning T (.attacker p' {q'}) ⊤ := by
  classical
  by_contra noMatch
  have localWin : ∀ q', (q, q') ∈ T a → Winning T (.attacker p' {q'}) ⊤ := by
    intro q' step'
    by_contra h
    exact noMatch ⟨q', step', h⟩
  have wins : ∀ q' ∈ setStep T {q} a, Winning T (.attacker p' {q'}) ⊤ := by
    intro q' ⟨r, hr, step'⟩
    have eq : r = q := Set.mem_singleton_iff.mp hr
    subst r
    exact localWin q' step'
  have continuation := winning_top_union T p' (setStep T {q} a) wins
  exact noWin (attacker_top (Move.observation a step) continuation)

/-- The simulation coordinate from the paper's spectrum. -/
@[expose] def simulationBudget : Budget := ![⊤, ⊤, ⊤, ⊤, 0, 0]

private theorem attacker_simulation {T : Action → SetRel Process Process} {p : Process}
    {Q : Set Process} {u : Update} {next : Position Process}
    (move : Move T (.attacker p Q) u next) (win : Winning T next simulationBudget) :
    Winning T (.attacker p Q) simulationBudget := by
  have legal : u.legal simulationBudget := by
    cases move <;> intro k hk <;> fin_cases k <;> simp_all [simulationBudget]
  have result : u.result simulationBudget = simulationBudget := by
    cases move <;> funext k <;> fin_cases k <;> simp [Update.result, simulationBudget]
  apply Winning.attacker move legal
  rwa [result]

private theorem positive_simulation {T : Action → SetRel Process Process} {p q : Process}
    (win : Winning T (.attacker p {q}) simulationBudget) :
    Winning T (.clause p q) simulationBudget := by
  apply Winning.clause (Move.positive p q)
  · intro k hk
    fin_cases k <;> simp_all
  · have result : Update.result ![.minWith 3, .keep, .keep, .keep, .keep, .keep]
        simulationBudget = simulationBudget := by
      funext k
      fin_cases k <;> simp [Update.result, simulationBudget]
    rwa [result]

private theorem defender_simulation {T : Action → SetRel Process Process} {p : Process}
    {Q R : Set Process}
    (win : ∀ u next, Move T (.defender p Q R) u next → Winning T next simulationBudget) :
    Winning T (.defender p Q R) simulationBudget := by
  apply Winning.defender
  · intro u next move
    cases move <;> intro k hk <;> fin_cases k <;> simp_all
  · intro u next move
    have result : u.result simulationBudget = simulationBudget := by
      cases move <;> funext k <;> fin_cases k <;> simp [Update.result, simulationBudget]
    rw [result]
    exact win u next move

private def Position.avoidsSimulation (S : SetRel Process Process) : Position Process → Prop
  | .attacker p Q => ∀ q ∈ Q, (p, q) ∉ S
  | .clause p q => (p, q) ∉ S
  | .defender p Q R => ∀ q ∈ Q ∪ R, (p, q) ∉ S

/-- Without negation energy, a winning attacker cannot separate simulated processes. -/
theorem Winning.not_simulated {T : Action → SetRel Process Process}
    (S : SetRel Process Process) (sim : SetRel.IsSimulation T T S)
    {p q : Process} {Q : Set Process} {e : Budget}
    (win : Winning T (.attacker p Q) e) (zero : e 5 = 0) (hq : q ∈ Q) :
    (p, q) ∉ S := by
  have invariant : ∀ {pos : Position Process} {e : Budget}, Winning T pos e →
      e 5 = 0 → pos.avoidsSimulation S := by
    intro pos e win
    induction win with
    | attacker move legal win ih =>
        intro zero
        cases move with
        | observation a step =>
            intro q hq related
            obtain ⟨q', step', related'⟩ := sim.step related step
            exact ih (by simpa [Update.result] using zero) q' ⟨q, hq, step'⟩ related'
        | challenge p Q R subset =>
            intro q hq related
            apply ih (by simpa [Update.result] using zero) q
            · by_cases h : q ∈ R
              · exact Or.inr h
              · exact Or.inl ⟨hq, h⟩
            · exact related
    | clause move legal win ih =>
        intro zero
        cases move with
        | positive p q =>
            intro related
            exact ih (by simpa [Update.result] using zero) _ (Set.mem_singleton _) related
        | negative ne => exact (legal 5 rfl zero).elim
    | defender legal win ih =>
        intro zero q hq related
        rcases hq with hq | hq
        · exact ih _ _ (Move.answer _ _ _ hq) (by simpa [Update.result] using zero) related
        · exact ih _ _ (Move.revival _ _ _ ⟨q, hq⟩) (by simpa [Update.result] using zero)
            q hq related
  exact invariant win zero q hq

/-- At the simulation coordinate, wins against single opponents combine. -/
theorem winning_simulation_union (T : Action → SetRel Process Process) (p : Process)
    (Q : Set Process) (win : ∀ q ∈ Q, Winning T (.attacker p {q}) simulationBudget) :
    Winning T (.attacker p Q) simulationBudget := by
  have defWin : Winning T (.defender p Q ∅) simulationBudget := by
    apply defender_simulation
    intro u next move
    cases move with
    | revival _ _ _ h => exact (Set.not_nonempty_empty h).elim
    | @answer _ _ _ q hq => exact positive_simulation (win q hq)
  apply attacker_simulation (Move.challenge p Q ∅ (Set.empty_subset Q))
  simpa using defWin

/-- Simulation is characterized by the spectroscopy game at its spectrum coordinate. -/
theorem simulated_iff_no_winning_simulation (T : Action → SetRel Process Process)
    (p q : Process) :
    (∃ S : SetRel Process Process, SetRel.IsSimulation T T S ∧ (p, q) ∈ S) ↔
      ¬ Winning T (.attacker p {q}) simulationBudget := by
  constructor
  · rintro ⟨S, sim, related⟩ win
    exact win.not_simulated S sim (by simp [simulationBudget]) (Set.mem_singleton q) related
  · intro noWin
    classical
    let S : SetRel Process Process := {pq | ¬ Winning T (.attacker pq.1 {pq.2}) simulationBudget}
    refine ⟨S, ?_, noWin⟩
    intro x y hxy a x' step
    by_contra noMatch
    have wins : ∀ y' ∈ setStep T {y} a, Winning T (.attacker x' {y'}) simulationBudget := by
      intro y' ⟨z, hz, step'⟩
      have eq : z = y := Set.mem_singleton_iff.mp hz
      subst z
      by_contra h
      exact noMatch ⟨y', step', h⟩
    have continuation := winning_simulation_union T x' (setStep T {y} a) wins
    exact hxy (attacker_simulation (Move.observation a step) continuation)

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

/-- On image-finite systems, simulation-coordinate wins are positive distinctions. -/
theorem winning_simulation_iff_distinguishes_imageFinite (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    Winning T (.attacker p {q}) simulationBudget ↔
      ∃ φ : Formula Action, φ.positive ∧ φ.distinguishes T p q := by
  constructor
  · intro win
    obtain ⟨φ, positive, hp, hn⟩ :=
      win.hasPositiveDistinction_imageFinite imageFinite (by simp [simulationBudget])
        (Set.finite_singleton q)
    exact ⟨φ, positive, hp, hn q (Set.mem_singleton q)⟩
  · rintro ⟨φ, positive, hp, hn⟩
    exact (φ.winning_price T p {q} hp (by simpa using hn)).mono
      ((simulation_language_iff_positive φ).2 positive)

/-- On finite-state systems, simulation-coordinate wins are positive distinctions. -/
theorem winning_simulation_iff_distinguishes (T : Action → SetRel Process Process)
    [Finite Process] (p q : Process) :
    Winning T (.attacker p {q}) simulationBudget ↔
      ∃ φ : Formula Action, φ.positive ∧ φ.distinguishes T p q :=
  winning_simulation_iff_distinguishes_imageFinite T (fun _ _ => Set.toFinite _) p q

/-- On image-finite systems, the positive-language preorder is simulation. -/
theorem simulation_preorder_iff_simulated_imageFinite (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage simulationBudget) p q ↔
      ∃ S : SetRel Process Process, SetRel.IsSimulation T T S ∧ (p, q) ∈ S := by
  rw [simulated_iff_no_winning_simulation, languagePreorder_iff]
  constructor
  · intro preorder win
    obtain ⟨φ, positive, hp, hn⟩ :=
      (winning_simulation_iff_distinguishes_imageFinite T imageFinite p q).1 win
    exact hn (preorder φ ((simulation_language_iff_positive φ).2 positive) hp)
  · intro noWin φ hφ hp
    by_contra hn
    exact noWin ((winning_simulation_iff_distinguishes_imageFinite T imageFinite p q).2
      ⟨φ, (simulation_language_iff_positive φ).1 hφ, hp, hn⟩)

/-- On finite-state systems, the positive-language preorder is simulation. -/
theorem simulation_preorder_iff_simulated (T : Action → SetRel Process Process)
    [Finite Process] (p q : Process) :
    languagePreorder T (boundedLanguage simulationBudget) p q ↔
      ∃ S : SetRel Process Process, SetRel.IsSimulation T T S ∧ (p, q) ∈ S :=
  simulation_preorder_iff_simulated_imageFinite T (fun _ _ => Set.toFinite _) p q

/-- Theorem 3.1 at the simulation coordinate, for image-finite systems. -/
theorem spectroscopy_correctness_simulation_imageFinite (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage simulationBudget) p q ↔
      ∀ m, minimalWinning (Winning T (.attacker p {q})) m → ¬ m ≤ simulationBudget := by
  rw [simulation_preorder_iff_simulated_imageFinite T imageFinite,
    simulated_iff_no_winning_simulation]
  constructor
  · intro noWin m hm hme
    exact noWin (hm.1.mono hme)
  · intro h win
    obtain ⟨m, hm, hme⟩ :=
      minimalWinning_below (Winning T (.attacker p {q})) simulationBudget win
    exact h m hm hme

/-- Theorem 3.1 at the simulation coordinate, for finite-state systems. -/
theorem spectroscopy_correctness_simulation (T : Action → SetRel Process Process)
    [Finite Process] (p q : Process) :
    languagePreorder T (boundedLanguage simulationBudget) p q ↔
      ∀ m, minimalWinning (Winning T (.attacker p {q})) m → ¬ m ≤ simulationBudget :=
  spectroscopy_correctness_simulation_imageFinite T (fun _ _ => Set.toFinite _) p q

/-- Price-bounded soundness when negation is forbidden and positive prices are unrestricted. -/
theorem winning_distinction_no_negation_imageFinite (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) (e : Budget)
    (unrestricted : simulationBudget ≤ e) (noNegation : e 5 = 0)
    (win : Winning T (.attacker p {q}) e) :
    ∃ φ : Formula Action, φ.distinguishes T p q ∧ priceBudget φ ≤ e := by
  obtain ⟨φ, positive, hp, hn⟩ :=
    win.hasPositiveDistinction_imageFinite imageFinite noNegation (Set.finite_singleton q)
  exact ⟨φ, ⟨hp, hn q (Set.mem_singleton q)⟩,
    le_trans ((simulation_language_iff_positive φ).2 positive) unrestricted⟩

/-- Correctness also holds if the unused negative-observation coordinate is relaxed. -/
theorem spectroscopy_correctness_no_negation_imageFinite (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) (e : Budget)
    (unrestricted : simulationBudget ≤ e) (noNegation : e 5 = 0) :
    languagePreorder T (boundedLanguage e) p q ↔
      ∀ m, minimalWinning (Winning T (.attacker p {q})) m → ¬ m ≤ e := by
  rw [languagePreorder_iff]
  constructor
  · intro preorder m hm hme
    obtain ⟨φ, ⟨hp, hn⟩, bound⟩ :=
      winning_distinction_no_negation_imageFinite T imageFinite p q e unrestricted noNegation
        (hm.1.mono hme)
    exact hn (preorder φ bound hp)
  · intro noMinimal φ bound hp
    by_contra hn
    have win := (φ.winning_price T p {q} hp (by simpa using hn)).mono bound
    obtain ⟨m, hm, hme⟩ := minimalWinning_below (Winning T (.attacker p {q})) e win
    exact noMinimal m hm hme

example :
    let T : Unit → SetRel Bool Bool := fun _ => {pq | pq.1 = false ∧ pq.2 = true}
    ¬ Winning T (.attacker true {false}) simulationBudget ∧
      Winning T (.attacker false {true}) simulationBudget := by
  let T : Unit → SetRel Bool Bool := fun _ => {pq | pq.1 = false ∧ pq.2 = true}
  constructor
  · apply (simulated_iff_no_winning_simulation T true false).1
    let S : SetRel Bool Bool := {pq | pq.1 = true}
    refine ⟨S, ?_, rfl⟩
    intro p q hp a p' step
    change p = true at hp
    change p = false ∧ p' = true at step
    simp [hp] at step
  · apply (winning_simulation_iff_distinguishes T false true).2
    refine ⟨traceFormula [()], ?_, ?_⟩
    · simp [traceFormula, Formula.positive, Formula.truth]
    · simp [Formula.distinguishes, traceFormula_satisfies_iff, hasTrace, T]

/-- An infinite-state, image-finite system with a nontrivial simulation distinction. -/
example :
    let T : Unit → SetRel ℕ ℕ := fun _ => {pq | pq.1 ≠ 0 ∧ pq.2 = pq.1 + 1}
    (∀ a p, {q | (p, q) ∈ T a}.Finite) ∧
      languagePreorder T (boundedLanguage simulationBudget) 0 1 ∧
      ¬ languagePreorder T (boundedLanguage simulationBudget) 1 0 ∧
      Winning T (.attacker 1 {0}) simulationBudget ∧
      (languagePreorder T (boundedLanguage ![⊤, ⊤, ⊤, ⊤, ⊤, 0]) 1 0 ↔
        ∀ m, minimalWinning (Winning T (.attacker 1 {0})) m →
          ¬ m ≤ ![⊤, ⊤, ⊤, ⊤, ⊤, 0]) := by
  let T : Unit → SetRel ℕ ℕ := fun _ => {pq | pq.1 ≠ 0 ∧ pq.2 = pq.1 + 1}
  have imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite := by
    intro a p
    apply (Set.finite_singleton (p + 1)).subset
    intro q hq
    exact Set.mem_singleton_iff.mpr hq.2
  have related : ∃ S : SetRel ℕ ℕ, SetRel.IsSimulation T T S ∧ (0, 1) ∈ S := by
    let S : SetRel ℕ ℕ := {pq | pq.1 = 0}
    refine ⟨S, ?_, rfl⟩
    intro p q hp a p' step
    exact (step.1 hp).elim
  have win : Winning T (.attacker 1 {0}) simulationBudget := by
    apply (winning_simulation_iff_distinguishes_imageFinite T imageFinite 1 0).2
    refine ⟨traceFormula [()], ?_, ?_⟩
    · simp [traceFormula, Formula.positive, Formula.truth]
    · simp [Formula.distinguishes, traceFormula_satisfies_iff, hasTrace, T]
  refine ⟨imageFinite, (simulation_preorder_iff_simulated_imageFinite T imageFinite 0 1).2
    related, ?_, win, ?_⟩
  · intro preorder
    have notWin := (simulated_iff_no_winning_simulation T 1 0).1
      ((simulation_preorder_iff_simulated_imageFinite T imageFinite 1 0).1 preorder)
    exact notWin win
  · apply spectroscopy_correctness_no_negation_imageFinite T imageFinite 1 0
    · intro k
      fin_cases k <;> simp [simulationBudget]
    · rfl

/-- Lemma 1: the unlimited-energy spectroscopy game characterizes bisimilarity. -/
theorem bisimilar_iff_no_winning_top (T : Action → SetRel Process Process)
    (p q : Process) :
    SetRel.LabeledBisimilar T p T q ↔ ¬ Winning T (.attacker p {q}) ⊤ := by
  constructor
  · intro bisim win
    exact win.not_bisimilar (Set.mem_singleton q) bisim
  · intro noWin
    let B : SetRel Process Process := {pq | ¬ Winning T (.attacker pq.1 {pq.2}) ⊤}
    apply SetRel.labeledBisimilar_iff.mpr
    refine ⟨B, ?_, noWin⟩
    rw [SetRel.isLabeledBisimulation_iff]
    constructor
    · rw [SetRel.isSimulation_iff]
      intro x y hxy a x' step
      exact no_win_matches_step T hxy step
    · rw [SetRel.isSimulation_iff]
      intro x y hxy a x' step
      obtain ⟨y', step', hy'⟩ := no_win_matches_step T (fun h => hxy (winning_top_symm T h)) step
      exact ⟨y', step', fun h => hy' (winning_top_symm T h)⟩

/--
A defender safety strategy keeps the play in an invariant from which defender positions
always have a move, regardless of the attacker's moves.
-/
def DefenderSafety (T : Action → SetRel Process Process) (start : Position Process) : Prop :=
  ∃ safe : Position Process → Prop, safe start ∧
    (∀ p Q, safe (.attacker p Q) → ∀ u next, Move T (.attacker p Q) u next → safe next) ∧
    (∀ p q, safe (.clause p q) → ∀ u next, Move T (.clause p q) u next → safe next) ∧
    (∀ p Q R, safe (.defender p Q R) →
      ∃ u next, Move T (.defender p Q R) u next ∧ safe next)

/-- At infinite energy, defender safety is equivalent to the absence of an attacker win. -/
theorem defenderSafety_iff_no_winning_top (T : Action → SetRel Process Process)
    (start : Position Process) :
    DefenderSafety T start ↔ ¬ Winning T start ⊤ := by
  constructor
  · rintro ⟨safe, hstart, attacker, clause, defender⟩ win
    have invariant : ∀ {pos : Position Process} {e : Budget}, Winning T pos e → ¬ safe pos := by
      intro pos e win
      induction win with
      | attacker move legal win ih =>
          intro h
          exact ih (attacker _ _ h _ _ move)
      | clause move legal win ih =>
          intro h
          exact ih (clause _ _ h _ _ move)
      | defender legal win ih =>
          intro h
          obtain ⟨u, next, move, safeNext⟩ := defender _ _ _ h
          exact ih u next move safeNext
    exact invariant win hstart
  · intro noWin
    classical
    let safe : Position Process → Prop := fun pos => ¬ Winning T pos ⊤
    refine ⟨safe, noWin, ?_, ?_, ?_⟩
    · intro p Q h u next move win
      exact h (attacker_top move win)
    · intro p q h u next move win
      exact h (clause_top move win)
    · intro p Q R h
      by_contra noMove
      apply h
      apply defender_top
      intro u next move
      by_contra noNext
      exact noMove ⟨u, next, move, noNext⟩

/-- Lemma 1: bisimilarity is equivalent to defender safety at infinite energy. -/
theorem bisimilar_iff_defenderSafety (T : Action → SetRel Process Process) (p q : Process) :
    SetRel.LabeledBisimilar T p T q ↔ DefenderSafety T (.attacker p {q}) := by
  rw [defenderSafety_iff_no_winning_top, bisimilar_iff_no_winning_top]

/-- Theorem 3.1 for the all-infinite coordinate, on image-finite systems. -/
theorem spectroscopy_correctness_top_imageFinite (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage ⊤) p q ↔
      ∀ m, minimalWinning (Winning T (.attacker p {q})) m → ¬ m ≤ ⊤ := by
  constructor
  · intro preorder m hm _
    obtain ⟨φ, hp, hq⟩ := hm.1.distinguishes_imageFinite imageFinite
    rw [languagePreorder_iff] at preorder
    have hmem : φ ∈ boundedLanguage ⊤ := by simp [boundedLanguage]
    exact hq (preorder φ hmem hp)
  · intro h
    rw [languagePreorder_iff]
    intro φ _ hp
    by_contra hq
    have win := (winning_top_iff_distinguishes_imageFinite T imageFinite p q).2 ⟨φ, hp, hq⟩
    obtain ⟨m, hm, _⟩ := minimalWinning_below (Winning T (.attacker p {q})) ⊤ win
    exact h m hm le_top

/-- Theorem 3.1 for the all-infinite coordinate, on finite-state systems. -/
theorem spectroscopy_correctness_top (T : Action → SetRel Process Process) [Finite Process]
    (p q : Process) :
    languagePreorder T (boundedLanguage ⊤) p q ↔
      ∀ m, minimalWinning (Winning T (.attacker p {q})) m → ¬ m ≤ ⊤ :=
  spectroscopy_correctness_top_imageFinite T (fun _ _ => Set.toFinite _) p q

end

end Papers.arxiv_2303_08904
