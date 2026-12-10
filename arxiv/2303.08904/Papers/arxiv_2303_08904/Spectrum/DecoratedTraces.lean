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

public import Papers.arxiv_2303_08904.Spectrum.ReadySimulation
import Mathlib.Tactic.FinCases

namespace Papers.arxiv_2303_08904

public section

universe u v

variable {Action : Type u} {Process : Type v}

/-- Every state along the trace, including the last, contributes an observation. -/
inductive DecoratedTrace (Action : Type u)
  | stop (test : Set Action)
  | step (test : Set Action) (action : Action) (tail : DecoratedTrace Action)

/-- Readiness records an exact enabled set; failure records a set of refused actions. -/
def acceptsTest (T : Action → SetRel Process Process) (ready : Bool)
    (x : Process) (A : Set Action) : Prop :=
  if ready then SetRel.initActions T x = A else Disjoint (SetRel.initActions T x) A

/-- A single execution witnesses all observations, in order. -/
def DecoratedTrace.realized (T : Action → SetRel Process Process) (ready : Bool) :
    DecoratedTrace Action → Process → Prop
  | .stop A, x => acceptsTest T ready x A
  | .step A a t, x => acceptsTest T ready x A ∧ ∃ y, (x, y) ∈ T a ∧ t.realized T ready y

/-- Figure 3's FT and RT budgets differ only in the other-positive coordinate. -/
def decoratedBudget (ready : Bool) : Budget := ![⊤, ⊤, ⊤, if ready then 1 else 0, 1, 1]

private def record (T : Action → SetRel Process Process) (ready : Bool) (x : Process) :
    Set Action := if ready then SetRel.initActions T x else (SetRel.initActions T x)ᶜ

private theorem record_self (T : Action → SetRel Process Process) (ready : Bool) (x : Process) :
    acceptsTest T ready x (record T ready x) := by
  cases ready
  · exact disjoint_compl_right
  · rfl

private theorem shallow_positive (T : Action → SetRel Process Process) (φ : Formula Action)
    (pos : φ.positive) (depth : φ.price 0 ≤ 1) {x y : Process}
    (sub : SetRel.initActions T x ⊆ SetRel.initActions T y) (sat : φ.satisfies T x) :
    φ.satisfies T y := by
  induction φ with
  | observe a φ ih =>
    obtain ⟨x', step, hx⟩ := sat
    obtain ⟨y', step'⟩ := SetRel.mem_initActions_iff.mp (sub (SetRel.mem_initActions_iff.mpr
      ⟨_, step⟩))
    have zero : φ.price 0 ≤ 0 := by simpa [Formula.price] using depth
    exact ⟨y', step', (φ.sat_of_no_observations T zero x' y').1 hx⟩
  | conj n s f ih =>
    intro i
    have h := ih i (pos i).2 ((conjunctionPrice_child_le n s _ i 0).trans depth)
    simpa [(pos i).1] using h (by simpa [(pos i).1] using sat i)

private theorem formula_trace (T : Action → SetRel Process Process) (ready : Bool)
    (φ : Formula Action) (bound : φ ∈ boundedLanguage (decoratedBudget ready))
    {x : Process} (sat : φ.satisfies T x) :
    ∃ t : DecoratedTrace Action, t.realized T ready x ∧
      ∀ y, t.realized T ready y → φ.satisfies T y := by
  induction φ generalizing x with
  | observe a φ ih =>
    obtain ⟨x', step, hx⟩ := sat
    have child : φ ∈ boundedLanguage (decoratedBudget ready) := by
      intro k
      by_cases h : k = 0
      · subst k
        exact le_top
      · simpa [priceBudget, Formula.price, h] using bound k
    obtain ⟨t, yes, implies⟩ := ih child hx
    exact ⟨.step (record T ready x) a t, ⟨record_self .., x', step, yes⟩,
      fun y ⟨_, z, step', hz⟩ => ⟨z, step', implies z hz⟩⟩
  | conj n s f ih =>
    let c := fun i => (f i).price
    have b (k : Fin 6) : (conjunctionPrice n s c k : ℕ∞) ≤ decoratedBudget ready k := bound k
    obtain ⟨r, positive, other⟩ := conjunctionPrice_exception n s c
    have rest (y : Process) (test : acceptsTest T ready y (record T ready x)) (i : Fin n)
        (notEx : r ≠ some i) : if s i then ¬ (f i).satisfies T y else (f i).satisfies T y := by
      cases hi : s i with
      | true =>
        have h4 : conjunctionPrice n s c 4 ≤ 1 := by simpa [decoratedBudget] using b 4
        have h5 : conjunctionPrice n s c 5 ≤ 1 := by simpa [decoratedBudget] using b 5
        have hn := conjunctionPrice_negative_negations n s c i hi
        have pos := (f i).positive_of_price_zero (by change c i 5 = 0; omega)
        have sub : SetRel.initActions T y ⊆ SetRel.initActions T x := by
          cases ready with
          | true => exact (show SetRel.initActions T y = _ from test).le
          | false =>
            intro a ha
            by_contra absent
            exact Set.disjoint_left.mp test ha absent
        exact mt (shallow_positive T _ pos ((conjunctionPrice_negative_depth n s c i hi).trans h4)
          sub) (by simpa [hi] using sat i)
      | false =>
        have hx : (f i).satisfies T x := by simpa [hi] using sat i
        have d := other i hi notEx
        cases ready with
        | false =>
          have h3 : conjunctionPrice n s c 3 ≤ 0 := by simpa [decoratedBudget] using b 3
          exact ((f i).sat_of_no_observations T (d.trans h3) x y).1 hx
        | true =>
          have h3 : conjunctionPrice n s c 3 ≤ 1 := by simpa [decoratedBudget] using b 3
          exact ((f i).sat_of_same_ready_set T (d.trans h3) (Eq.symm test)).1 hx
    cases hr : r with
    | none =>
      exact ⟨.stop (record T ready x), record_self ..,
        fun y test i => rest y test i (by simp [hr])⟩
    | some j =>
      have hj := positive j hr
      have child : f j ∈ boundedLanguage (decoratedBudget ready) := fun k =>
        (ENat.natCast_le_natCast.mpr (conjunctionPrice_child_le n s c j k)).trans (b k)
      obtain ⟨t, yes, implies⟩ := ih j child (by simpa [hj] using sat j)
      have finish (y : Process) (test : acceptsTest T ready y (record T ready x))
          (hy : t.realized T ready y) : (Formula.conj n s f).satisfies T y := by
        intro i
        by_cases eq : i = j
        · subst i
          simpa [hj] using implies y hy
        · exact rest y test i (by simpa [hr] using Ne.symm eq)
      have weak (A : Set Action) (hx : acceptsTest T ready x A)
          {y : Process} (h : acceptsTest T ready y (record T ready x)) :
          acceptsTest T ready y A := by
        cases ready with
        | true => exact Eq.trans h hx
        | false =>
          apply Set.disjoint_left.mpr
          intro a ha mem
          exact Set.disjoint_left.mp h ha (fun ena => Set.disjoint_left.mp hx ena mem)
      cases t with
      | stop A =>
        exact ⟨.stop (record T ready x), record_self .., fun y h => finish y h (weak A yes h)⟩
      | step A a t =>
        exact ⟨.step (record T ready x) a t, ⟨record_self .., yes.2⟩,
          fun y h => finish y h.1 ⟨weak A yes.1 h.1, h.2⟩⟩

private theorem guard (T : Action → SetRel Process Process) (ready : Bool) (x : Process)
    (A : Set Action) (ok : acceptsTest T ready x A) (Q : Set Process) (finite : Q.Finite)
    (φ : Formula Action) (bound : φ ∈ boundedLanguage (decoratedBudget ready)) :
    ∃ ψ ∈ boundedLanguage (decoratedBudget ready),
      (φ.satisfies T x → ψ.satisfies T x) ∧ ∀ y ∈ Q, ψ.satisfies T y →
        acceptsTest T ready y A ∧ φ.satisfies T y := by
  classical
  let bad := {y ∈ Q | ¬ acceptsTest T ready y A}
  have fin : bad.Finite := finite.subset (fun _ h => h.1)
  let : Fintype bad := fin.fintype
  let eqv := Fintype.equivFin bad
  have test (y : bad) : ∃ (s : Bool) (a : Action),
      (s = false → ready = true) ∧
      (if s then a ∉ SetRel.initActions T x else a ∈ SetRel.initActions T x) ∧
      ¬ (if s then a ∉ SetRel.initActions T y.val else a ∈ SetRel.initActions T y.val) := by
    have no := y.property.2
    cases ready with
    | false =>
      obtain ⟨a, hy, ha⟩ := Set.not_disjoint_iff.mp no
      exact ⟨true, a, by simp, fun hx => Set.disjoint_left.mp ok hx ha, fun hn => hn hy⟩
    | true =>
      have ne : SetRel.initActions T x ≠ SetRel.initActions T y.val :=
        fun eq => no (eq.symm.trans ok)
      by_cases sub : SetRel.initActions T x ⊆ SetRel.initActions T y.val
      · obtain ⟨a, hy, hx⟩ := Set.not_subset.mp (fun h => ne (Set.Subset.antisymm sub h))
        exact ⟨true, a, by simp, hx, fun hn => hn hy⟩
      · obtain ⟨a, hx, hy⟩ := Set.not_subset.mp sub
        exact ⟨false, a, by simp, hx, hy⟩
  choose sign act onlyReady hx hy using test
  let s : Fin (Fintype.card bad + 1) → Bool := Fin.cons false (sign ∘ eqv.symm)
  let f : Fin (Fintype.card bad + 1) → Formula Action :=
    Fin.cons φ (fun i => .observe (act (eqv.symm i)) .truth)
  have actionSat (a : Action) (y : Process) :
      (Formula.observe a Formula.truth).satisfies T y ↔ a ∈ SetRel.initActions T y := by
    simp [Formula.satisfies, Formula.truth_satisfies, SetRel.mem_initActions_iff]
  refine ⟨.conj _ s f, ?_, ?_, ?_⟩
  · apply signed_conjunction_bound _ s f (e := decoratedBudget ready) le_rfl
    · simp [decoratedBudget]
    · intro i k
      cases i using Fin.cases with
      | zero => exact bound k
      | succ i =>
        cases h : sign (eqv.symm i) <;> fin_cases k <;>
          simp [s, f, Function.comp_def, signedCost, negativePrice, Formula.price,
            Formula.truth_price, decoratedBudget, h]
    · intro i
      cases i using Fin.cases with
      | zero => exact le_top
      | succ i =>
        cases h : sign (eqv.symm i) <;>
          simp [s, f, Function.comp_def, Formula.price, Formula.truth_price, decoratedBudget, h]
    · have ordinary (i : Fin (Fintype.card bad + 1)) (hi : i ≠ 0) (pos : s i = false) :
          ((f i).price 0 : ℕ∞) ≤ decoratedBudget ready 3 := by
        cases i using Fin.cases with
        | zero => contradiction
        | succ i =>
          have r := onlyReady (eqv.symm i) pos
          simp [f, Formula.price, Formula.truth_price, decoratedBudget, r]
      intro i j ne hi hj
      by_cases z : i = 0
      · exact (min_le_right _ _).trans (ordinary j (fun h => ne (z.trans h.symm)) hj)
      · exact (min_le_left _ _).trans (ordinary i z hi)
  · intro hφ i
    cases i using Fin.cases with
    | zero => exact hφ
    | succ i => simpa [s, f, Function.comp_def, actionSat] using hx (eqv.symm i)
  · intro y hq sat
    refine ⟨?_, sat 0⟩
    by_contra no
    let b : bad := ⟨y, hq, no⟩
    apply hy b
    simpa [s, f, Function.comp_def, actionSat] using sat (eqv b).succ

private theorem trace_formula (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (ready : Bool) (t : DecoratedTrace Action)
    (x : Process) (yes : t.realized T ready x) (Q : Set Process) (finite : Q.Finite) :
    ∃ φ ∈ boundedLanguage (decoratedBudget ready), φ.satisfies T x ∧
      ∀ y ∈ Q, φ.satisfies T y → t.realized T ready y := by
  induction t generalizing x Q with
  | stop A =>
    have bound : Formula.truth (Action := Action) ∈ boundedLanguage (decoratedBudget ready) := by
      intro k
      fin_cases k <;> simp [priceBudget, Formula.truth_price, decoratedBudget]
    obtain ⟨φ, cost, sat, implies⟩ := guard T ready x A yes Q finite _ bound
    exact ⟨φ, cost, sat (Formula.truth_satisfies T x), fun y h hy => (implies y h hy).1⟩
  | step A a t ih =>
    obtain ⟨ok, x', step, tail⟩ := yes
    obtain ⟨φ, cost, sat, implies⟩ := ih x' tail (setStep T Q a)
      (setStep_finite T Q a finite (imageFinite a))
    have bound : Formula.observe a φ ∈ boundedLanguage (decoratedBudget ready) := by
      intro k
      by_cases z : k = 0
      · subst k
        exact le_top
      · simpa [priceBudget, Formula.price, z] using cost k
    obtain ⟨ψ, cost', sat', implies'⟩ := guard T ready x A ok Q finite _ bound
    refine ⟨ψ, cost', sat' ⟨x', step, sat⟩, ?_⟩
    intro y hq hy
    obtain ⟨test, y', step', hφ⟩ := implies' y hq hy
    exact ⟨test, y', step', implies y' ⟨y, hq, step'⟩ hφ⟩

/-- Proposition 1 (FT and RT): inclusion of decorated runs is the bounded-language preorder. -/
theorem decoratedTrace_preorder_iff (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (ready : Bool) (p q : Process) :
    languagePreorder T (boundedLanguage (decoratedBudget ready)) p q ↔
      ∀ t : DecoratedTrace Action, t.realized T ready p → t.realized T ready q := by
  rw [languagePreorder_iff]
  constructor
  · intro pre t yes
    obtain ⟨φ, bound, sat, implies⟩ := trace_formula T imageFinite ready t p yes {q}
      (Set.finite_singleton _)
    exact implies q (Set.mem_singleton _) (pre φ bound sat)
  · intro incl φ bound sat
    obtain ⟨t, yes, implies⟩ := formula_trace T ready φ bound sat
    exact implies q (incl t yes)

/-- Proposition 1 (FT): finite failure traces record refusals before and after steps. -/
theorem failureTrace_preorder_iff (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage ![⊤, ⊤, ⊤, 0, 1, 1]) p q ↔
      ∀ t : DecoratedTrace Action, t.realized T false p → t.realized T false q :=
  decoratedTrace_preorder_iff T imageFinite false p q

/-- Proposition 1 (RT): finite readiness traces record exact ready sets along one run. -/
theorem readinessTrace_preorder_iff (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage ![⊤, ⊤, ⊤, 1, 1, 1]) p q ↔
      ∀ t : DecoratedTrace Action, t.realized T true p → t.realized T true q :=
  decoratedTrace_preorder_iff T imageFinite true p q

/-- An intermediate refusal and the next step cannot be witnessed on different branches. -/
example :
    let T : Bool → SetRel (Fin 5) (Fin 5) := fun a => {xy |
      (a = false ∧ (xy = (0, 1) ∨ xy = (2, 3) ∨ xy = (2, 4) ∨ xy = (3, 4))) ∨
      (a = true ∧ (xy = (1, 4) ∨ xy = (3, 4)))}
    let t : Bool → DecoratedTrace Bool := fun ready =>
      .step (if ready then {false} else ∅) false
        (.step (if ready then {true} else {false}) true (.stop ∅))
    (∃ x y, (2, x) ∈ T false ∧ (x, y) ∈ T true) ∧
      (∀ ready, (t ready).realized T ready 0 ∧ ¬ (t ready).realized T ready 2) := by
  intro T t
  refine ⟨⟨3, 4, by simp [T], by simp [T]⟩, ?_⟩
  have sets (x : Fin 5) : SetRel.initActions T x =
      (if x = 0 ∨ x = 2 then {false} else if x = 1 then {true} else
        if x = 3 then Set.univ else ∅) := by
    ext a
    fin_cases x <;> cases a <;> simp [T, SetRel.mem_initActions_iff]
  intro ready
  cases ready <;> simp [t, DecoratedTrace.realized, acceptsTest, sets, T,
    Set.disjoint_singleton_right]

end

end Papers.arxiv_2303_08904
