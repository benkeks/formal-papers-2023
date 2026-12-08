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

public import Papers.arxiv_2303_08904.Game

namespace Papers.arxiv_2303_08904

public section

universe u v

variable {Action : Type u} {Process : Type v}

/-- Logical invariant associated with each kind of spectroscopy-game position. -/
def Position.hasDistinction (T : Action → SetRel Process Process) :
    Position Process → Prop
  | .attacker p Q => ∃ φ : Formula Action, φ.satisfies T p ∧ ∀ q ∈ Q, ¬ φ.satisfies T q
  | .clause p q => ∃ φ : Formula Action, φ.distinguishes T p q
  | .defender p Q R =>
      ∃ φ : Formula Action, φ.satisfies T p ∧ ∀ q ∈ Q ∪ R, ¬ φ.satisfies T q

/-- A finite set has finitely many successors when each of its members does. -/
theorem setStep_finite (T : Action → SetRel Process Process) (Q : Set Process) (a : Action)
    (finiteQ : Q.Finite) (finiteStep : ∀ p, {q | (p, q) ∈ T a}.Finite) :
    (setStep T Q a).Finite := by
  have finiteUnion := finiteQ.biUnion (t := fun p => {q | (p, q) ∈ T a})
    (fun p _ => finiteStep p)
  apply finiteUnion.subset
  intro q ⟨p, hp, step⟩
  exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, step⟩⟩

/-- Every opponent set occurring at a position is finite. -/
@[expose] def Position.finiteOpponents : Position Process → Prop
  | .attacker _ Q => Q.Finite
  | .clause _ _ => True
  | .defender _ Q R => Q.Finite ∧ R.Finite

/-- Image-finite systems admit finite-width distinctions for finite-opponent wins. -/
theorem Winning.hasDistinction_imageFinite {T : Action → SetRel Process Process}
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite)
    {pos : Position Process} {e : Budget} (win : Winning T pos e)
    (finite : pos.finiteOpponents) : pos.hasDistinction T := by
  have invariant : ∀ {pos : Position Process} {e : Budget}, Winning T pos e →
      pos.finiteOpponents → pos.hasDistinction T := by
    intro pos e win
    induction win with
    | attacker move legal win ih =>
        intro finite
        cases move with
        | observation a step =>
            obtain ⟨φ, hp, hn⟩ := ih (setStep_finite T _ a finite (imageFinite a))
            refine ⟨.observe a φ, ⟨_, step, hp⟩, ?_⟩
            intro q hq
            rintro ⟨q', hstep, hsat⟩
            exact hn q' ⟨q, hq, hstep⟩ hsat
        | challenge p Q R subset =>
            obtain ⟨φ, hp, hn⟩ := ih ⟨finite.subset Set.sdiff_subset, finite.subset subset⟩
            refine ⟨φ, hp, ?_⟩
            intro q hq
            apply hn q
            by_cases hqr : q ∈ R
            · exact Or.inr hqr
            · exact Or.inl ⟨hq, hqr⟩
    | clause move legal win ih =>
        intro _
        cases move with
        | positive p q =>
            obtain ⟨φ, hp, hn⟩ := ih (Set.finite_singleton _)
            exact ⟨φ, hp, by simpa using hn⟩
        | negative ne =>
            obtain ⟨φ, hq, hn⟩ := ih (Set.finite_singleton _)
            refine ⟨Formula.notClause φ, ?_, ?_⟩
            · exact (Formula.notClause_satisfies _ _ _).2 (hn _ (Set.mem_singleton _))
            · intro h
              exact (Formula.notClause_satisfies _ _ _).1 h hq
    | defender legal win ih =>
        intro finite
        apply Formula.finite_distinguish_set T _ _ (finite.1.union finite.2)
        intro q hq
        rcases hq with hq | hq
        · exact ih _ _ (Move.answer _ _ _ hq) trivial
        · obtain ⟨φ, hp, hn⟩ := ih _ _ (Move.revival _ _ _ ⟨q, hq⟩) finite.2
          exact ⟨φ, hp, hn q hq⟩
  exact invariant win finite

/-- Image-finite systems need no global finite-state assumption for semantic soundness. -/
theorem Winning.distinguishes_imageFinite {T : Action → SetRel Process Process}
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite)
    {p q : Process} {e : Budget} (win : Winning T (.attacker p {q}) e) :
    ∃ φ : Formula Action, φ.distinguishes T p q := by
  obtain ⟨φ, hp, hn⟩ := win.hasDistinction_imageFinite imageFinite (Set.finite_singleton q)
  exact ⟨φ, hp, hn q (Set.mem_singleton q)⟩

/-- Winning strategy trees yield distinguishing formulas in finite-state systems. -/
theorem Winning.hasDistinction {T : Action → SetRel Process Process} [Finite Process]
    {pos : Position Process} {e : Budget} (win : Winning T pos e) :
    pos.hasDistinction T := by
  apply win.hasDistinction_imageFinite (fun _ _ => Set.toFinite _)
  cases pos with
  | attacker p Q => exact Set.toFinite Q
  | clause p q => trivial
  | defender p Q R => exact ⟨Set.toFinite Q, Set.toFinite R⟩

/-- A winning initial position distinguishes its two processes. -/
theorem Winning.distinguishes {T : Action → SetRel Process Process} [Finite Process]
    {p q : Process} {e : Budget} (win : Winning T (.attacker p {q}) e) :
    ∃ φ : Formula Action, φ.distinguishes T p q :=
  win.distinguishes_imageFinite (fun _ _ => Set.toFinite _)

/-- The logical invariant with a bound on the negation-depth price. -/
@[expose] def Position.hasNegationBoundedDistinction
    (T : Action → SetRel Process Process) (bound : ℕ∞) : Position Process → Prop
  | .attacker p Q =>
      ∃ φ : Formula Action, (φ.price 5 : ℕ∞) ≤ bound ∧
        φ.satisfies T p ∧ ∀ q ∈ Q, ¬ φ.satisfies T q
  | .clause p q =>
      ∃ φ : Formula Action, (φ.price 5 : ℕ∞) ≤ bound ∧ φ.distinguishes T p q
  | .defender p Q R =>
      ∃ φ : Formula Action, (φ.price 5 : ℕ∞) ≤ bound ∧
        φ.satisfies T p ∧ ∀ q ∈ Q ∪ R, ¬ φ.satisfies T q

/-- Image-finite winning trees yield distinctions within their negation-depth budget. -/
theorem Winning.hasNegationBoundedDistinction_imageFinite
    {T : Action → SetRel Process Process}
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite)
    {pos : Position Process} {e : Budget} (win : Winning T pos e)
    (finite : pos.finiteOpponents) : pos.hasNegationBoundedDistinction T (e 5) := by
  have invariant : ∀ {pos : Position Process} {e : Budget}, Winning T pos e →
      pos.finiteOpponents → pos.hasNegationBoundedDistinction T (e 5) := by
    intro pos e win
    induction win with
    | attacker move legal win ih =>
        intro finite
        cases move with
        | observation a step =>
            obtain ⟨φ, bound, hp, hn⟩ := ih (setStep_finite T _ a finite (imageFinite a))
            refine ⟨.observe a φ, ?_, ⟨_, step, hp⟩, ?_⟩
            · simpa [Formula.price, Update.result] using bound
            · intro q hq
              rintro ⟨q', hstep, hsat⟩
              exact hn q' ⟨q, hq, hstep⟩ hsat
        | challenge p Q R subset =>
            obtain ⟨φ, bound, hp, hn⟩ := ih
              ⟨finite.subset Set.sdiff_subset, finite.subset subset⟩
            refine ⟨φ, ?_, hp, ?_⟩
            · simpa [Update.result] using bound
            · intro q hq
              apply hn q
              by_cases hqr : q ∈ R
              · exact Or.inr hqr
              · exact Or.inl ⟨hq, hqr⟩
    | @clause p q energy u next move legal win ih =>
        intro _
        cases move with
        | positive p q =>
            obtain ⟨φ, bound, hp, hn⟩ := ih (Set.finite_singleton _)
            exact ⟨φ, by simpa [Update.result] using bound, hp, by simpa using hn⟩
        | negative ne =>
            obtain ⟨φ, bound, hq, hn⟩ := ih (Set.finite_singleton _)
            refine ⟨Formula.notClause φ, ?_, ?_, ?_⟩
            · have bound' : (φ.price 5 : ℕ∞) ≤ energy 5 - 1 := by
                simpa [Update.result] using bound
              have nonzero : energy 5 ≠ 0 := legal 5 rfl
              have one_le : 1 ≤ energy 5 := Order.one_le_iff_ne_zero.mpr nonzero
              rw [Formula.notClause_negation_price, Nat.cast_add, Nat.cast_one]
              have hadd : (φ.price 5 : ℕ∞) + 1 ≤ (energy 5 - 1) + 1 := by
                simpa [add_comm] using add_le_add_right bound' 1
              rwa [tsub_add_cancel_of_le one_le] at hadd
            · exact (Formula.notClause_satisfies _ _ _).2 (hn _ (Set.mem_singleton _))
            · intro h
              exact (Formula.notClause_satisfies _ _ _).1 h hq
    | @defender p Q R energy legal win ih =>
        intro finite
        apply Formula.finite_distinguish_of T (fun φ => (φ.price 5 : ℕ∞) ≤ energy 5)
          (fun n clauses h => Formula.positive_conjunction_negation_bound n clauses (energy 5) h)
          _ _ (finite.1.union finite.2)
        intro q hq
        rcases hq with hq | hq
        · obtain ⟨φ, bound, hp, hn⟩ := ih _ _ (Move.answer _ _ _ hq) trivial
          exact ⟨φ, by simpa [Update.result] using bound, hp, hn⟩
        · obtain ⟨φ, bound, hp, hn⟩ :=
            ih _ _ (Move.revival _ _ _ ⟨q, hq⟩) finite.2
          exact ⟨φ, by simpa [Update.result] using bound, hp, hn q hq⟩
  exact invariant win finite

/-- The positive logical invariant for strategies without negation energy. -/
@[expose] def Position.hasPositiveDistinction (T : Action → SetRel Process Process) :
    Position Process → Prop
  | .attacker p Q =>
      ∃ φ : Formula Action, φ.positive ∧ φ.satisfies T p ∧ ∀ q ∈ Q, ¬ φ.satisfies T q
  | .clause p q => ∃ φ : Formula Action, φ.positive ∧ φ.distinguishes T p q
  | .defender p Q R =>
      ∃ φ : Formula Action, φ.positive ∧ φ.satisfies T p ∧ ∀ q ∈ Q ∪ R, ¬ φ.satisfies T q

/-- Image-finite, finite-opponent wins without negation yield positive distinctions. -/
theorem Winning.hasPositiveDistinction_imageFinite {T : Action → SetRel Process Process}
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite)
    {pos : Position Process} {e : Budget} (win : Winning T pos e)
    (zero : e 5 = 0) (finite : pos.finiteOpponents) :
    pos.hasPositiveDistinction T := by
  classical
  have invariant : ∀ {pos : Position Process} {e : Budget}, Winning T pos e →
      e 5 = 0 → pos.finiteOpponents → pos.hasPositiveDistinction T := by
    intro pos e win
    induction win with
    | attacker move legal win ih =>
        intro zero finite
        cases move with
        | observation a step =>
            obtain ⟨φ, positive, hp, hn⟩ :=
              ih (by simpa [Update.result] using zero)
                (setStep_finite T _ a finite (imageFinite a))
            refine ⟨.observe a φ, positive, ⟨_, step, hp⟩, ?_⟩
            intro q hq
            rintro ⟨q', hstep, hsat⟩
            exact hn q' ⟨q, hq, hstep⟩ hsat
        | challenge p Q R subset =>
            obtain ⟨φ, positive, hp, hn⟩ := ih (by simpa [Update.result] using zero)
              ⟨finite.subset Set.sdiff_subset, finite.subset subset⟩
            refine ⟨φ, positive, hp, ?_⟩
            intro q hq
            apply hn q
            by_cases hqr : q ∈ R
            · exact Or.inr hqr
            · exact Or.inl ⟨hq, hqr⟩
    | clause move legal win ih =>
        intro zero _
        cases move with
        | positive p q =>
            obtain ⟨φ, positive, hp, hn⟩ :=
              ih (by simpa [Update.result] using zero) (Set.finite_singleton _)
            exact ⟨φ, positive, hp, by simpa using hn⟩
        | negative ne => exact (legal 5 rfl zero).elim
    | defender legal win ih =>
        intro zero finite
        apply Formula.finite_positive_distinguish_set T _ _ (finite.1.union finite.2)
        intro q hq
        rcases hq with hq | hq
        · exact ih _ _ (Move.answer _ _ _ hq) (by simpa [Update.result] using zero) trivial
        · obtain ⟨φ, positive, hp, hn⟩ :=
            ih _ _ (Move.revival _ _ _ ⟨q, hq⟩) (by simpa [Update.result] using zero) finite.2
          exact ⟨φ, positive, hp, hn q hq⟩
  exact invariant win zero finite

/-- In a finite-state system, a win with no negation energy gives a positive distinction. -/
theorem Winning.hasPositiveDistinction {T : Action → SetRel Process Process} [Finite Process]
    {pos : Position Process} {e : Budget} (win : Winning T pos e) (zero : e 5 = 0) :
    pos.hasPositiveDistinction T := by
  apply win.hasPositiveDistinction_imageFinite (fun _ _ => Set.toFinite _) zero
  cases pos with
  | attacker p Q => exact Set.toFinite Q
  | clause p q => trivial
  | defender p Q R => exact ⟨Set.toFinite Q, Set.toFinite R⟩

private abbrev signedSat (T : Action → SetRel Process Process) (neg : Bool)
    (φ : Formula Action) (p : Process) : Prop :=
  if neg then ¬ φ.satisfies T p else φ.satisfies T p

private def extraction (T : Action → SetRel Process Process) (e : Budget) :
    Position Process → Prop
  | .attacker p Q => ∃ φ, priceBudget φ ≤ e ∧ φ.satisfies T p ∧ ∀ q ∈ Q, ¬ φ.satisfies T q
  | .clause p q => ∃ s φ, (∀ k, (signedCost s φ k : ℕ∞) ≤ e k) ∧
      (φ.price 0 : ℕ∞) ≤ (if s then e 4 else e 3) ∧ signedSat T s φ p ∧ ¬ signedSat T s φ q
  | .defender p Q R => ∀ b : Budget, e ≤ b → e 1 + 1 ≤ b 1 →
      ∃ φ, priceBudget φ ≤ b ∧ φ.satisfies T p ∧ ∀ q ∈ Q ∪ R, ¬ φ.satisfies T q

private theorem extract_defender {T : Action → SetRel Process Process} {e : Budget}
    {p : Process} {Q R : Set Process} (finite : Q.Finite)
    (answer : ∀ q ∈ Q, extraction T
      (Update.result ![.keep, .keep, .keep, .minWith 2, .keep, .keep] e) (.clause p q))
    (revive : R.Nonempty → extraction T
      (Update.result ![.minWith 2, .keep, .keep, .keep, .keep, .keep] e) (.attacker p R)) :
    extraction T e (.defender p Q R) := by
  classical
  intro b le paid
  let I := Q ⊕ {u : Unit // R.Nonempty}
  let group : I → Set Process := Sum.elim (fun q => {q.val}) (fun _ => R)
  let : Fintype Q := finite.fintype
  let eqv := Fintype.equivFin I
  have branch (i : I) : ∃ s φ, (∀ k, (signedCost s φ k : ℕ∞) ≤ e k) ∧
      (φ.price 0 : ℕ∞) ≤ (if s then e 4 else e 2) ∧
      (i.isLeft → s = false → (φ.price 0 : ℕ∞) ≤ e 3) ∧
      signedSat T s φ p ∧ ∀ q ∈ group i, ¬ signedSat T s φ q := by
    cases i with
    | inl q =>
      obtain ⟨s, φ, cost, depth, hp, hn⟩ := answer q q.property
      refine ⟨s, φ, fun k => (cost k).trans (Update.result_le _ _ k), ?_, ?_, hp, ?_⟩
      · cases s with
        | false => exact depth.trans (min_le_right _ _)
        | true => exact depth
      · rintro _ rfl
        exact depth.trans (min_le_left _ _)
      · rintro _ (rfl : _ = q.val)
        exact hn
    | inr r =>
      obtain ⟨φ, cost, hp, hn⟩ := revive r.property
      exact ⟨false, φ, fun k => (cost k).trans (Update.result_le _ _ k),
        (cost 0).trans (min_le_right _ _), by simp, hp, hn⟩
  choose s φ cost depth other hp hn using branch
  refine ⟨.conj _ (s ∘ eqv.symm) (φ ∘ eqv.symm),
    signed_conjunction_bound _ _ _ le paid (fun i => cost _) (fun i => depth _) ?_,
    fun i => hp _, ?_⟩
  · intro i j ne hi hj
    have diff : eqv.symm i ≠ eqv.symm j := fun h => ne (eqv.symm.injective h)
    by_cases left : (eqv.symm i).isLeft
    · exact (min_le_left _ _).trans (other _ left hi)
    · have rightLeft : (eqv.symm j).isLeft := by
        cases h : eqv.symm i with
        | inl => simp [h] at left
        | inr r =>
          cases h' : eqv.symm j with
          | inl => rfl
          | inr t => exact (diff (h.trans ((congrArg Sum.inr (Subsingleton.elim r t)).trans
              h'.symm))).elim
      exact (min_le_right _ _).trans (other _ rightLeft hj)
  · intro q hq sat
    obtain ⟨i, mem⟩ : ∃ i : I, q ∈ group i := by
      rcases hq with h | h
      · exact ⟨.inl ⟨q, h⟩, Set.mem_singleton _⟩
      · exact ⟨.inr ⟨(), ⟨q, h⟩⟩, h⟩
    apply hn i q mem
    simpa [Function.comp_def, signedSat] using sat (eqv i)

private theorem refund_unit {x : ℕ∞} (h : x ≠ 0) : x - 1 + 1 = x :=
  tsub_add_cancel_of_le (Order.one_le_iff_ne_zero.mpr h)

private theorem extract_winning {T : Action → SetRel Process Process}
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite)
    {pos : Position Process} {e : Budget} (win : Winning T pos e) :
    pos.finiteOpponents → extraction T e pos := by
  induction win with
  | @attacker p Q e u next move legal win ih =>
    intro finite
    cases move with
    | observation a step =>
      obtain ⟨φ, cost, hp, hn⟩ := ih (setStep_finite T _ a finite (imageFinite a))
      refine ⟨.observe a φ, ?_, ⟨_, step, hp⟩, ?_⟩
      · intro k
        by_cases hk : k = 0
        · subst k
          have h : (φ.price 0 : ℕ∞) ≤ e 0 - 1 := cost 0
          simpa [priceBudget, Formula.price, refund_unit (legal 0 rfl)] using
            add_le_add_left h 1
        · simpa [priceBudget, Formula.price, hk] using (cost k).trans (Update.result_le _ _ k)
      · exact fun q hq => (Formula.observe_distinguishes T step hp hn q hq).2
    | challenge p Q R subset =>
      obtain ⟨φ, cost, hp, hn⟩ := ih ⟨finite.subset Set.sdiff_subset, finite.subset subset⟩
        e (Update.result_le _ _) (le_of_eq (refund_unit (legal 1 rfl)))
      exact ⟨φ, cost, hp, fun q hq => hn q (by
        by_cases h : q ∈ R
        · exact Or.inr h
        · exact Or.inl ⟨hq, h⟩)⟩
  | @clause p q e u next move legal win ih =>
    intro _
    cases move with
    | positive p q =>
      obtain ⟨φ, cost, hp, hn⟩ := ih (Set.finite_singleton _)
      exact ⟨false, φ, fun k => (cost k).trans (Update.result_le _ _ k),
        (cost 0).trans (min_le_right _ _), hp, hn q (Set.mem_singleton _)⟩
    | negative ne =>
      obtain ⟨φ, cost, hq, hn⟩ := ih (Set.finite_singleton _)
      refine ⟨true, φ, ?_, (cost 0).trans (min_le_right _ _), hn p (Set.mem_singleton _),
        fun h => h hq⟩
      intro k
      by_cases hk : k = 5
      · subst k
        have h : (φ.price 5 : ℕ∞) ≤ e 5 - 1 := cost 5
        simpa [signedCost, negativePrice, refund_unit (legal 5 rfl)] using add_le_add_left h 1
      · simpa [signedCost, negativePrice, hk, priceBudget] using
          (cost k).trans (Update.result_le _ _ k)
  | @defender p Q R e legal win ih =>
    intro finite
    exact extract_defender finite.1 (fun _ h => ih _ _ (.answer _ _ _ h) trivial)
      (fun h => ih _ _ (.revival _ _ _ h) finite.2)

/-- Every finite-opponent win on an image-finite system yields a distinction within budget. -/
theorem Winning.boundedDistinction_imageFinite {T : Action → SetRel Process Process}
    (imageFinite : ∀ a p, {q | (p, q) ∈ T a}.Finite)
    {p : Process} {Q : Set Process} {e : Budget}
    (win : Winning T (.attacker p Q) e) (finite : Q.Finite) :
    ∃ φ, priceBudget φ ≤ e ∧ φ.satisfies T p ∧ ∀ q ∈ Q, ¬ φ.satisfies T q :=
  extract_winning imageFinite win finite

end

end Papers.arxiv_2303_08904
