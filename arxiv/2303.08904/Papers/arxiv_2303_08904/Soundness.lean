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

end

end Papers.arxiv_2303_08904
