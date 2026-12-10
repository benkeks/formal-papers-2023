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

public import Papers.arxiv_2303_08904.Spectrum.Traces
public import Cslib.Foundations.Semantics.LTS.Basic
import Mathlib.Tactic.FinCases

namespace Papers.arxiv_2303_08904

public section

universe u v

variable {Action : Type u} {Process : Type v}

/-- States reachable by a particular finite trace, using cslib's multistep transition. -/
def afterTrace (T : Action → SetRel Process Process) (p : Process) (w : List Action) :
    Set Process := {z | (Cslib.LTS.mk (fun x a y => (x, y) ∈ T a)).MTr p w z}

theorem after_nil (T : Action → SetRel Process Process) (p : Process) (x : Process) :
    x ∈ afterTrace T p [] ↔ p = x := Cslib.LTS.MTr.nil_iff _ _ _

theorem after_cons (T : Action → SetRel Process Process) (p : Process)
    (a : Action) (w : List Action) (z : Process) :
    z ∈ afterTrace T p (a :: w) ↔ ∃ x, (p, x) ∈ T a ∧ z ∈ afterTrace T x w := by
  constructor
  · intro h
    cases h with
    | stepL step path => exact ⟨_, step, path⟩
  · rintro ⟨x, step, path⟩
    exact .stepL step path

theorem afterTrace_finite (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p : Process) (w : List Action) :
    (afterTrace T p w).Finite := by
  induction w generalizing p with
  | nil => exact (Set.finite_singleton p).subset (fun x h => ((after_nil T p x).mp h).symm)
  | cons a w ih =>
    apply ((imageFinite a p).biUnion (t := fun x => afterTrace T x w) (fun x _ => ih x)).subset
    intro z hz
    obtain ⟨x, step, path⟩ := (after_cons ..).1 hz
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨step, path⟩⟩

/-- Figure 3's conjunction-depth-two budgets with independent positive and negative trace tests. -/
def futureBudget (pos neg : ℕ∞) : Budget := ![⊤, 2, pos, pos, neg, 1]

/-- Prefix a terminal observation by the modalities for a finite trace. -/
def prefixTests (w : List Action) (φ : Formula Action) : Formula Action :=
  w.foldr Formula.observe φ

theorem prefix_sat (T : Action → SetRel Process Process) (w : List Action)
    (φ : Formula Action) (p : Process) :
    (prefixTests w φ).satisfies T p ↔ ∃ x ∈ afterTrace T p w, φ.satisfies T x := by
  induction w generalizing p with
  | nil => simp [prefixTests, after_nil]
  | cons a w ih =>
    change (∃ x, (p, x) ∈ T a ∧ (prefixTests w φ).satisfies T x) ↔ _
    simp only [ih, after_cons]
    grind

theorem prefix_bound (w : List Action) {φ : Formula Action} {e : Budget} (unlimited : e 0 = ⊤)
    (member : φ ∈ boundedLanguage e) : prefixTests w φ ∈ boundedLanguage e := by
  induction w with
  | nil => exact member
  | cons a w ih =>
    intro k
    have h := ih k
    change priceBudget (.observe a (prefixTests w φ)) k ≤ _
    by_cases zero : k = 0
    · subst k
      rw [unlimited]
      exact le_top
    · simpa [priceBudget, Formula.price, zero] using h

/-- Positive tests require trace inclusion forwards; negative tests require it backwards. -/
def matchesFutures (T : Action → SetRel Process Process) (pos neg : ℕ∞) (x y : Process) : Prop :=
  (∀ w : List Action, (w.length : ℕ∞) ≤ pos → hasTrace T x w → hasTrace T y w) ∧
  (∀ w : List Action, (w.length : ℕ∞) ≤ neg → hasTrace T y w → hasTrace T x w)

private theorem terminal_test_bound (n : ℕ) (s : Fin n → Bool) (w : Fin n → List Action)
    {pos neg : ℕ∞} (lengths : ∀ i, ((w i).length : ℕ∞) ≤ if s i then neg else pos) :
    Formula.conj n s (fun i => traceFormula (w i)) ∈ boundedLanguage (futureBudget pos neg) := by
  let e : Budget := ![⊤, 1, pos, pos, neg, 1]
  apply signed_conjunction_bound (e := e)
  · intro k
    fin_cases k <;> simp [e, futureBudget]
  · exact le_rfl
  · intro i k
    cases s i <;> fin_cases k <;> simp [signedCost, negativePrice, traceFormula_price, e]
  · simpa [traceFormula_price, e] using lengths
  · intro i j _ hi _
    apply (min_le_left _ _).trans
    simpa [traceFormula_price, e, hi] using lengths i

private theorem terminal_test_preserved (T : Action → SetRel Process Process) (n : ℕ)
    (s : Fin n → Bool) (f : Fin n → Formula Action) {pos neg : ℕ∞}
    (bound : priceBudget (.conj n s f) ≤ futureBudget pos neg) {x y : Process}
    (matchXY : matchesFutures T pos neg x y) (sat : (Formula.conj n s f).satisfies T x) :
    (Formula.conj n s f).satisfies T y := by
  intro i
  have child := conjunctionPrice_child_depth n s (fun j => (f j).price) i
  have total : conjunctionPrice n s (fun j => (f j).price) 1 ≤ 2 := by
    exact_mod_cast (show (↑(conjunctionPrice n s (fun j => (f j).price) 1) : ℕ∞) ≤ 2 from bound 1)
  obtain ⟨w, hw⟩ := (f i).eq_trace_of_price_depth_le_one (by omega)
  cases hi : s i with
  | false =>
    have d := conjunctionPrice_positive_depth n s (fun j => (f j).price) i hi
    have len : (w.length : ℕ∞) ≤ pos :=
      (ENat.natCast_le_natCast.mpr
        (by simpa [hw, traceFormula_price, Formula.price] using d)).trans (bound 2)
    simpa [hi, hw, traceFormula_satisfies_iff] using matchXY.1 w len
      (by simpa [hi, hw, traceFormula_satisfies_iff] using sat i)
  | true =>
    have d := conjunctionPrice_negative_depth n s (fun j => (f j).price) i hi
    have len : (w.length : ℕ∞) ≤ neg :=
      (ENat.natCast_le_natCast.mpr
        (by simpa [hw, traceFormula_price, Formula.price] using d)).trans (bound 4)
    have hx : ¬ hasTrace T x w := by simpa [hi, hw, traceFormula_satisfies_iff] using sat i
    simpa [hi, hw, traceFormula_satisfies_iff] using mt (matchXY.2 w len) hx

/-- Peel off initial observations until the first conjunction, without increasing its price. -/
theorem Formula.prefix_conjunction (φ : Formula Action) {e : Budget}
    (bound : φ ∈ boundedLanguage e) :
    ∃ w n s f, φ = prefixTests w (.conj n s f) ∧ Formula.conj n s f ∈ boundedLanguage e := by
  induction φ with
  | observe a φ ih =>
    have child : φ ∈ boundedLanguage e := by
      intro k
      by_cases zero : k = 0
      · subst k
        exact (ENat.natCast_le_natCast.mpr (Nat.le_succ _)).trans (bound 0)
      · simpa [priceBudget, Formula.price, zero] using bound k
    obtain ⟨w, n, s, f, rfl, h⟩ := ih child
    exact ⟨a :: w, n, s, f, rfl, h⟩
  | conj n s f ih => exact ⟨[], n, s, f, rfl, bound⟩

/-- The four depth-two spectrum rows match a single derivative for all its endpoint tests. -/
theorem future_preorder_iff (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (pos neg : ℕ∞) (p q : Process) :
    languagePreorder T (boundedLanguage (futureBudget pos neg)) p q ↔
      ∀ w x, x ∈ afterTrace T p w → ∃ y ∈ afterTrace T q w, matchesFutures T pos neg x y := by
  classical
  rw [languagePreorder_iff]
  constructor
  · intro preorder w x path
    by_contra noMatch
    let Q := afterTrace T q w
    let : Fintype Q := (afterTrace_finite T imageFinite q w).fintype
    let eqv := Fintype.equivFin Q
    have test (y : Q) : ∃ (s : Bool) (v : List Action),
        ((v.length : ℕ∞) ≤ if s then neg else pos) ∧
        (if s then ¬ hasTrace T x v else hasTrace T x v) ∧
        ¬ (if s then ¬ hasTrace T y.val v else hasTrace T y.val v) := by
      have h : ¬ matchesFutures T pos neg x y := fun m => noMatch ⟨y, y.property, m⟩
      by_cases forward : ∀ v : List Action, (v.length : ℕ∞) ≤ pos → hasTrace T x v → hasTrace T y v
      · have rev : ¬ ∀ v : List Action, (v.length : ℕ∞) ≤ neg → hasTrace T y v → hasTrace T x v :=
          fun r => h ⟨forward, r⟩
        push Not at rev
        obtain ⟨v, len, hy, hx⟩ := rev
        exact ⟨true, v, len, hx, fun notY => notY hy⟩
      · push Not at forward
        obtain ⟨v, len, hx, hy⟩ := forward
        exact ⟨false, v, len, hx, hy⟩
    choose s v len hx hy using test
    let ψ := Formula.conj _ (s ∘ eqv.symm) (fun i => traceFormula (v (eqv.symm i)))
    have sat : ψ.satisfies T x := by
      intro i
      simpa [Function.comp_def, traceFormula_satisfies_iff] using hx (eqv.symm i)
    have member := terminal_test_bound _ (s ∘ eqv.symm) (v ∘ eqv.symm) (fun i => len (eqv.symm i))
    have hq := preorder _ (prefix_bound w rfl member) ((prefix_sat T w ψ p).2 ⟨x, path, sat⟩)
    obtain ⟨y, path', sat'⟩ := (prefix_sat T w ψ q).1 hq
    apply hy ⟨y, path'⟩
    simpa [ψ, Function.comp_def, traceFormula_satisfies_iff] using sat' (eqv ⟨y, path'⟩)
  · intro matching φ member hp
    obtain ⟨w, n, s, f, rfl, bound⟩ := φ.prefix_conjunction member
    obtain ⟨x, path, hx⟩ := (prefix_sat T w _ p).1 hp
    obtain ⟨y, path', m⟩ := matching w x path
    exact (prefix_sat T w _ q).2 ⟨y, path', terminal_test_preserved T n s f bound m hx⟩

/-- Trace/endpoint pairs recording the entire observation at one reachable state. -/
def endpointObservations {α : Type*} (T : Action → SetRel Process Process)
    (observe : Process → Set α) (p : Process) : Set (List Action × Set α) :=
  {pair | ∃ x ∈ afterTrace T p pair.1, observe x = pair.2}

/-- Trace/refusal pairs: one reachable state must refuse the whole test set. -/
def refusalPairs {α : Type*} (T : Action → SetRel Process Process)
    (observe : Process → Set α) (p : Process) : Set (List Action × Set α) :=
  {pair | ∃ x ∈ afterTrace T p pair.1, Disjoint (observe x) pair.2}

private theorem observations_subset {α : Type*} (T : Action → SetRel Process Process)
    (obs : Process → Set α) (p q : Process) :
    endpointObservations T obs p ⊆ endpointObservations T obs q ↔
      ∀ w x, x ∈ afterTrace T p w → ∃ y ∈ afterTrace T q w, obs x = obs y := by
  constructor
  · intro sub w x hx
    obtain ⟨y, hy, eq⟩ := sub (a := (w, obs x)) ⟨x, hx, rfl⟩
    exact ⟨y, hy, eq.symm⟩
  · rintro matching ⟨w, A⟩ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, eq⟩ := matching w x hx
    exact ⟨y, hy, eq.symm⟩

private theorem refusals_subset {α : Type*} (T : Action → SetRel Process Process)
    (obs : Process → Set α) (p q : Process) :
    refusalPairs T obs p ⊆ refusalPairs T obs q ↔
      ∀ w x, x ∈ afterTrace T p w → ∃ y ∈ afterTrace T q w, obs y ⊆ obs x := by
  constructor
  · intro sub w x hx
    obtain ⟨y, hy, disj⟩ := sub (a := (w, (obs x)ᶜ)) ⟨x, hx, disjoint_compl_right⟩
    refine ⟨y, hy, fun z hz => ?_⟩
    by_contra absent
    exact Set.disjoint_left.mp disj hz absent
  · rintro matching ⟨w, A⟩ ⟨x, hx, refused⟩
    obtain ⟨y, hy, sub⟩ := matching w x hx
    exact ⟨y, hy, refused.mono_left sub⟩

private theorem trace_test_zero (T : Action → SetRel Process Process) (x y : Process) :
    (∀ w : List Action, (w.length : ℕ∞) ≤ 0 → hasTrace T x w → hasTrace T y w) ↔ True := by
  refine iff_true_intro ?_
  intro w h
  have nil : w = [] := by simpa using h
  simp [nil, hasTrace]

private theorem trace_test_one (T : Action → SetRel Process Process) (x y : Process) :
    (∀ w : List Action, (w.length : ℕ∞) ≤ 1 → hasTrace T x w → hasTrace T y w) ↔
      SetRel.initActions T x ⊆ SetRel.initActions T y := by
  constructor
  · intro h a hx
    simpa [hasTrace, SetRel.mem_initActions_iff] using h [a] (by simp)
      (by simpa [hasTrace, SetRel.mem_initActions_iff] using hx)
  · intro sub w len hx
    cases w with
    | nil => trivial
    | cons a w =>
      cases w with
      | nil =>
        have h : a ∈ SetRel.initActions T x := by
          simpa [hasTrace, SetRel.mem_initActions_iff] using hx
        simpa [hasTrace, SetRel.mem_initActions_iff] using sub h
      | cons b w =>
        have small : (a :: b :: w).length ≤ 1 := by exact_mod_cast len
        simp at small

/-- Proposition 1 (F): failures record sets of actions refused after a trace. -/
theorem failures_preorder_iff (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage (futureBudget 0 1)) p q ↔
      refusalPairs T (SetRel.initActions T) p ⊆ refusalPairs T (SetRel.initActions T) q := by
  simp only [future_preorder_iff T imageFinite, refusals_subset, matchesFutures, trace_test_zero,
    true_and, trace_test_one]

/-- Proposition 1 (R): readiness records exact sets of actions enabled after a trace. -/
theorem readiness_preorder_iff (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage (futureBudget 1 1)) p q ↔
      endpointObservations T (SetRel.initActions T) p ⊆
        endpointObservations T (SetRel.initActions T) q := by
  simp only [future_preorder_iff T imageFinite, observations_subset, matchesFutures, trace_test_one,
    Set.Subset.antisymm_iff]

/-- Proposition 1 (IF): impossible futures record sets of traces jointly refused after a trace. -/
theorem impossibleFutures_preorder_iff (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage (futureBudget 0 ⊤)) p q ↔
      refusalPairs T (fun x => {w | hasTrace T x w}) p ⊆
        refusalPairs T (fun x => {w | hasTrace T x w}) q := by
  simp only [future_preorder_iff T imageFinite, refusals_subset, matchesFutures, trace_test_zero,
    true_and, le_top, true_implies]
  rfl

/-- Proposition 1 (PF): possible futures record the entire trace language of one derivative. -/
theorem possibleFutures_preorder_iff (T : Action → SetRel Process Process)
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite) (p q : Process) :
    languagePreorder T (boundedLanguage (futureBudget ⊤ ⊤)) p q ↔
      endpointObservations T (fun x => {w | hasTrace T x w}) p ⊆
        endpointObservations T (fun x => {w | hasTrace T x w}) q := by
  simp only [future_preorder_iff T imageFinite, observations_subset, matchesFutures, le_top,
    true_implies, Set.Subset.antisymm_iff]
  rfl

/-- Matching each enabled action separately does not match the ready set at one derivative. -/
example :
    let T : Bool → SetRel (Fin 4) (Fin 4) := fun a => {xy | xy = (0, 0) ∨
      (a = false ∧ (xy = (1, 2) ∨ xy = (1, 3) ∨ xy = (2, 2))) ∨ (a = true ∧ xy = (3, 3))}
    (∀ a, hasTrace T 1 [false, a]) ∧
      ([false], Set.univ) ∈ endpointObservations T (SetRel.initActions T) 0 ∧
      ([false], Set.univ) ∉ endpointObservations T (SetRel.initActions T) 1 := by
  intro T
  constructor
  · intro a
    cases a <;> simp [hasTrace, T]
  constructor
  · refine ⟨0, (after_cons ..).2 ⟨0, Or.inl rfl, (after_nil ..).2 rfl⟩, ?_⟩
    ext a
    simp [SetRel.mem_initActions_iff, T]
  · rintro ⟨y, path, ready⟩
    have derivatives : y = 2 ∨ y = 3 := by simpa [after_cons, after_nil, T] using path
    have enabled (a : Bool) : a ∈ SetRel.initActions T y := ready.symm ▸ Set.mem_univ a
    rcases derivatives with rfl | rfl
    · simpa [SetRel.mem_initActions_iff, T] using enabled true
    · simpa [SetRel.mem_initActions_iff, T] using enabled false

end

end Papers.arxiv_2303_08904
