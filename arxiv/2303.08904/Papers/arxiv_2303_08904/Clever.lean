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

public import Papers.arxiv_2303_08904.Completeness
import Mathlib.Tactic.FinCases

namespace Papers.arxiv_2303_08904

public section

universe u v

variable {Action : Type u} {Process : Type v} {T : Action → SetRel Process Process}

/-- Definition 12: the four revival sets selected by enabled-action lookahead. -/
def cleverSplit (T : Action → SetRel Process Process) (p : Process) (Q R : Set Process) : Prop :=
  R = ∅ ∨ R = {q ∈ Q | SetRel.initActions T q ⊆ SetRel.initActions T p} ∨
    R = {q ∈ Q | SetRel.initActions T p ⊆ SetRel.initActions T q} ∨
    R = {q ∈ Q | SetRel.initActions T p = SetRel.initActions T q}

private def permitted (T : Action → SetRel Process Process) :
    Position Process → Position Process → Prop
  | .attacker p Q, .defender _ _ R => cleverSplit T p Q R
  | _, _ => True

/-- The clever game restricts only the full game's conjunction challenges. -/
def CleverMove (T : Action → SetRel Process Process) (pos : Position Process)
    (u : Update) (next : Position Process) : Prop :=
  Move T pos u next ∧ permitted T pos next

/-- Winning in the clever game uses the same energy updates and strategy trees. -/
abbrev CleverWinning (T : Action → SetRel Process Process) := GameWinning (CleverMove T)

/-- A clever strategy is a full-game strategy: the defender's moves are unchanged. -/
theorem CleverWinning.toWinning {pos : Position Process} {e : Budget}
    (win : CleverWinning T pos e) : Winning T pos e := by
  induction win with
  | attacker move legal win ih => exact .attacker move.1 legal ih
  | clause move legal win ih => exact .clause move.1 legal ih
  | defender legal win ih =>
    exact .defender (fun u next m => legal u next ⟨m, trivial⟩)
      (fun u next m => ih u next ⟨m, trivial⟩)

private abbrev answerUpdate : Update := ![.keep, .keep, .keep, .minWith 2, .keep, .keep]

private abbrev challengeUpdate : Update := ![.keep, .decrement, .keep, .keep, .keep, .keep]
private abbrev reviveUpdate : Update := ![.minWith 2, .keep, .keep, .keep, .keep, .keep]

private theorem clever_challenge {p : Process} {Q R : Set Process} {e : Budget}
    (sub : R ⊆ Q) (allowed : cleverSplit T p Q R) (legal : challengeUpdate.legal e)
    (ordinary : ∀ q ∈ Q \ R, CleverWinning T (.clause p q)
      (answerUpdate.result (challengeUpdate.result e)))
    (revived : R.Nonempty → CleverWinning T (.attacker p R)
      (reviveUpdate.result (challengeUpdate.result e))) : CleverWinning T (.attacker p Q) e := by
  apply GameWinning.attacker ⟨Move.challenge p Q R sub, allowed⟩ legal
  apply GameWinning.defender
  · intro u next m k hk
    cases m.1 <;> fin_cases k <;> simp_all
  · intro u next m
    cases m.1 with
    | answer _ _ _ h => exact ordinary _ h
    | revival _ _ _ h => exact revived h

private def equalTransfer (T : Action → SetRel Process Process) (e : Budget) :
    Position Process → Prop
  | .attacker p Q => ∀ S ⊆ Q, CleverWinning T (.attacker p S) e
  | .clause p q => CleverWinning T (.clause p q) e
  | .defender p Q R => ∀ q ∈ Q ∪ R, CleverWinning T (.clause p q) (answerUpdate.result e)

private theorem equal_transfer {pos : Position Process} {e : Budget} (win : Winning T pos e) :
    e 2 = e 3 → equalTransfer T e pos := by
  induction win with
  | @attacker p Q e u next move legal win ih =>
    intro eq S sub
    cases move with
    | observation a step =>
      apply GameWinning.attacker ⟨Move.observation a step, trivial⟩ legal
      exact ih eq _ (fun _ ⟨q, hq, step'⟩ => ⟨q, sub hq, step'⟩)
    | challenge p Q R subset =>
      apply clever_challenge (R := ∅) (Set.empty_subset _) (Or.inl rfl) legal
      · intro q h
        apply ih eq
        by_cases hr : q ∈ R
        · exact Or.inr hr
        · exact Or.inl ⟨sub h.1, hr⟩
      · simp
  | @clause p q e u next move legal win ih =>
    intro eq
    cases move with
    | positive p q =>
      exact .clause ⟨Move.positive p q, trivial⟩ legal (ih eq _ Set.Subset.rfl)
    | negative ne =>
      exact .clause ⟨Move.negative ne, trivial⟩ legal (ih eq _ Set.Subset.rfl)
  | @defender p Q R e legal win ih =>
    intro eq q mem
    rcases mem with h | h
    · apply ih _ _ (Move.answer _ _ _ h)
      simp [Update.result, eq]
    · have child := ih _ _ (Move.revival _ _ _ ⟨q, h⟩) eq {q}
          (Set.singleton_subset_iff.mpr h)
      apply GameWinning.clause ⟨Move.positive p q, trivial⟩
      · intro k hk
        fin_cases k <;> simp_all
      · apply child.mono
        intro k
        fin_cases k <;> simp [Update.result, eq]

/-- When positive and other-positive depths agree, empty revivals suffice for every challenge. -/
theorem cleverWinning_iff_of_equal_depth {p : Process} {Q : Set Process} {e : Budget}
    (eq : e 2 = e 3) : CleverWinning T (.attacker p Q) e ↔ Winning T (.attacker p Q) e :=
  ⟨CleverWinning.toWinning, fun win => equal_transfer win eq Q Set.Subset.rfl⟩

private def noOpponent : Position Process → Prop
  | .attacker _ Q => ∀ q ∈ Q, False
  | .clause _ _ => False
  | .defender _ Q R => ∀ q ∈ Q ∪ R, False

private theorem noOpponent_of_zero {pos : Position Process} {e : Budget} (win : Winning T pos e) :
    e 0 = 0 → noOpponent pos := by
  induction win with
  | attacker move legal win ih =>
    intro zero q h
    cases move with
    | observation a step => exact legal 0 rfl zero
    | challenge p Q R sub =>
      apply ih zero q
      by_cases hr : q ∈ R
      · exact Or.inr hr
      · exact Or.inl ⟨h, hr⟩
  | clause move legal win ih =>
    intro zero
    cases move <;> exact ih (by simp [Update.result, zero]) _ (Set.mem_singleton _)
  | defender legal win ih =>
    intro zero q h
    rcases h with h | h
    · exact ih _ _ (Move.answer _ _ _ h) zero
    · exact ih _ _ (Move.revival _ _ _ ⟨q, h⟩) (by simp [Update.result, zero]) q h

private def missing (flip : Bool) (x y : Process) : Prop :=
  if flip then ¬ SetRel.initActions T y ⊆ SetRel.initActions T x
  else ¬ SetRel.initActions T x ⊆ SetRel.initActions T y

/-- A one-step witness works uniformly on pairs with the same direction of mismatch. -/
private def profile (T : Action → SetRel Process Process) (p q : Process)
    (target : Process → Process → Prop) : Prop :=
  ∃ flip, missing (T := T) flip p q ∧ ∀ x y, missing (T := T) flip x y → target x y

private theorem profile_map {p q : Process} {F G : Process → Process → Prop}
    (h : profile T p q F) (f : ∀ x y, F x y → G x y) : profile T p q G := by
  obtain ⟨s, mismatch, uniform⟩ := h
  exact ⟨s, mismatch, fun x y diff => f x y (uniform x y diff)⟩

private theorem profile_swap {p q : Process} {F G : Process → Process → Prop}
    (h : profile T q p F) (f : ∀ x y, F y x → G x y) : profile T p q G := by
  obtain ⟨s, mismatch, uniform⟩ := h
  cases s <;> first
    | exact ⟨true, mismatch, fun x y diff => f x y (uniform y x diff)⟩
    | exact ⟨false, mismatch, fun x y diff => f x y (uniform y x diff)⟩

private def smallProfile (T : Action → SetRel Process Process) (e : Budget) :
    Position Process → Prop
  | .attacker p Q => ∀ q ∈ Q, profile T p q (fun x y => CleverWinning T (.attacker x {y}) e)
  | .clause p q => profile T p q (fun x y => CleverWinning T (.clause x y) e)
  | .defender p Q R => ∀ q ∈ Q ∪ R, profile T p q (fun x y =>
      CleverWinning T (.clause x y) (answerUpdate.result e) ∨ CleverWinning T (.attacker x {y}) e)

private def oneStep (e : Budget) : Position Process → Prop
  | .clause _ _ => min (e 0) (e 3) ≤ 1 ∧ min (e 0) (e 4) ≤ 1
  | _ => e 0 ≤ 1

private theorem one_step_profile {pos : Position Process} {e : Budget} (win : Winning T pos e) :
    oneStep e pos → smallProfile T e pos := by
  classical
  induction win with
  | @attacker p Q e u next move legal win ih =>
    intro small q hq
    cases move with
    | observation a step =>
      have none := noOpponent_of_zero win (tsub_eq_zero_iff_le.mpr small)
      refine ⟨false, ?_, ?_⟩
      · intro sub
        obtain ⟨q', step'⟩ := SetRel.mem_initActions_iff.mp
          (sub (SetRel.mem_initActions_iff.mpr ⟨_, step⟩))
        exact none q' ⟨q, hq, step'⟩
      · intro x y diff
        obtain ⟨b, hx, hy⟩ := Set.not_subset.mp diff
        obtain ⟨x', step'⟩ := SetRel.mem_initActions_iff.mp hx
        apply GameWinning.attacker ⟨Move.observation b step', trivial⟩ legal
        have empty : setStep T {y} b = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro z ⟨_, rfl : _ = y, hs⟩
          exact hy (SetRel.mem_initActions_iff.mpr ⟨z, hs⟩)
        rw [empty]
        apply clever_challenge (R := ∅) Set.Subset.rfl (Or.inl rfl)
        · intro k hk
          fin_cases k <;> first | exact Winning.attacker_conjunctionEnergy win | contradiction
        · simp
        · simp
    | challenge p Q R sub =>
      have mem : q ∈ (Q \ R) ∪ R := by
        by_cases hr : q ∈ R
        · exact Or.inr hr
        · exact Or.inl ⟨hq, hr⟩
      apply profile_map (ih small q mem)
      intro x y h
      rcases h with h | h
      · apply clever_challenge (R := ∅) (Set.empty_subset _) (Or.inl rfl) legal
        · simpa using h
        · simp
      · exact h.mono (Update.result_le _ _)
  | @clause p q e u next move legal win ih =>
    intro small
    cases move with
    | positive p q =>
      apply profile_map (ih small.1 q (Set.mem_singleton _))
      exact fun x y h => .clause ⟨Move.positive x y, trivial⟩ legal h
    | negative ne =>
      obtain ⟨s, diff, uniform⟩ :=
        ih small.2 p (Set.mem_singleton _)
      apply profile_swap (F := fun y x => missing (T := T) s y x ∧ _)
      · exact ⟨s, diff, fun y x d => ⟨d, uniform y x d⟩⟩
      · rintro x y ⟨d, h⟩
        have ne' : x ≠ y := by
          rintro rfl
          cases s <;> simp [missing] at d
        exact .clause ⟨Move.negative ne', trivial⟩ legal h
  | @defender p Q R e legal win ih =>
    intro small q mem
    rcases mem with h | h
    · exact profile_map (ih _ _ (Move.answer _ _ _ h)
        ⟨(min_le_left _ _).trans small, (min_le_left _ _).trans small⟩) (fun _ _ => Or.inl)
    · exact profile_map (ih _ _ (Move.revival _ _ _ ⟨q, h⟩)
        ((min_le_left _ _).trans small) q h)
        (fun _ _ w => Or.inr (w.mono (Update.result_le _ _)))

private def shallowTransfer (T : Action → SetRel Process Process) (e : Budget) :
    Position Process → Prop
  | .attacker p Q => ∀ S ⊆ Q, CleverWinning T (.attacker p S) e
  | .clause p q => profile T p q (fun x y => CleverWinning T (.clause x y) e)
  | .defender p Q R =>
      (∀ q ∈ Q, profile T p q (fun x y => CleverWinning T (.clause x y) (answerUpdate.result e))) ∧
      (∀ S ⊆ R, S.Nonempty → CleverWinning T (.attacker p S) (reviveUpdate.result e))

private theorem choose_split {p : Process} {S : Set Process} {e : Budget}
    (ordinary : Bool → Prop) (someDirection : ordinary false ∨ ordinary true)
    (uniform : ∀ s, ordinary s → ∀ x y, missing (T := T) s x y → CleverWinning T (.clause x y) e) :
    ∃ R ⊆ S, cleverSplit T p S R ∧
      (∀ q ∈ S \ R, CleverWinning T (.clause p q) e) ∧
      ∀ q ∈ R, ∀ s, ordinary s → ¬ missing (T := T) s p q := by
  classical
  let R := {q ∈ S | ∀ s, ordinary s → ¬ missing (T := T) s p q}
  refine ⟨R, fun _ h => h.1, ?_, ?_, fun _ h => h.2⟩
  · by_cases pos : ordinary false <;> by_cases neg : ordinary true
    · right; right; right
      ext q
      simp [R, Bool.forall_bool, pos, neg, missing, Set.Subset.antisymm_iff]
    · right; right; left
      ext q
      simp [R, Bool.forall_bool, pos, neg, missing]
    · right; left
      ext q
      simp [R, Bool.forall_bool, pos, neg, missing]
    · exact (someDirection.elim pos neg).elim
  · intro q hq
    by_contra lose
    apply hq.2
    exact ⟨hq.1, fun s hs diff => lose (uniform s hs p q diff)⟩

private theorem shallow_transfer {pos : Position Process} {e : Budget} (win : Winning T pos e) :
    e 3 ≤ 1 → e 4 ≤ 1 → shallowTransfer T e pos := by
  classical
  induction win with
  | @attacker p Q e u next move legal win ih =>
    intro pos neg S sub
    cases move with
    | observation a step =>
      apply GameWinning.attacker ⟨Move.observation a step, trivial⟩ legal
      exact ih pos neg _ (fun _ ⟨q, hq, step'⟩ => ⟨q, sub hq, step'⟩)
    | challenge p Q R subset =>
      obtain ⟨answers, revive⟩ := ih pos neg
      let b := answerUpdate.result (challengeUpdate.result e)
      let ordinary := fun s => ∀ x y, missing (T := T) s x y → CleverWinning T (.clause x y) b
      by_cases existsDirection : ordinary false ∨ ordinary true
      · obtain ⟨R', sub', allowed, direct, noMismatch⟩ :=
          choose_split (T := T) (p := p) (S := S) (e := b) ordinary existsDirection
            (fun _ h => h)
        apply clever_challenge sub' allowed legal direct
        apply revive
        intro q hq
        by_contra notR
        obtain ⟨s, diff, unif⟩ := answers q ⟨sub (sub' hq), notR⟩
        exact noMismatch q hq s unif diff
      · by_cases nonempty : S.Nonempty
        · apply (revive S ?_ nonempty).mono
          · exact le_trans (Update.result_le _ _) (Update.result_le _ _)
          · intro q hq
            by_contra notR
            obtain ⟨s, _, unif⟩ := answers q ⟨sub hq, notR⟩
            cases s
            · exact existsDirection (Or.inl unif)
            · exact existsDirection (Or.inr unif)
        · rw [Set.not_nonempty_iff_eq_empty.mp nonempty]
          exact clever_challenge Set.Subset.rfl (Or.inl rfl) legal (by simp) (by simp)
  | @clause p q e u next move legal win ih =>
    intro pos neg
    exact one_step_profile (Winning.clause move legal win)
      ⟨(min_le_right _ _).trans pos, (min_le_right _ _).trans neg⟩
  | @defender p Q R e legal win ih =>
    intro pos neg
    refine ⟨fun q h => ih _ _ (Move.answer _ _ _ h) ((min_le_left _ _).trans pos) neg, ?_⟩
    intro S sub nonempty
    exact ih _ _ (Move.revival _ _ _ (nonempty.mono sub)) pos neg S sub

/-- Shallow ordinary positive and negative clauses need only enabled-action lookahead. -/
theorem cleverWinning_iff_of_shallow {p : Process} {Q : Set Process} {e : Budget}
    (pos : e 3 ≤ 1) (neg : e 4 ≤ 1) :
    CleverWinning T (.attacker p Q) e ↔ Winning T (.attacker p Q) e :=
  ⟨CleverWinning.toWinning, fun win => shallow_transfer win pos neg Q Set.Subset.rfl⟩

/-- Theorem 2: correctness of cleverness under the paper's three budget conditions. -/
theorem clever_spectroscopy_correctness {p : Process} {Q : Set Process} {e : Budget}
    (other : e 3 ∈ ({0, 1, ⊤} : Set ℕ∞)) (ordered : e 3 ≤ e 2)
    (deep : 1 < e 4 → e 2 = e 3) :
    CleverWinning T (.attacker p Q) e ↔ Winning T (.attacker p Q) e := by
  by_cases eq : e 2 = e 3
  · exact cleverWinning_iff_of_equal_depth eq
  · apply cleverWinning_iff_of_shallow _ (le_of_not_gt (fun h => eq (deep h)))
    rcases other with zero | one | top
    · simp [zero]
    · exact le_of_eq one
    · exact (eq (le_antisymm (top ▸ le_top) ordered)).elim

example :
    let T : Bool → SetRel (Fin 4) (Fin 4) := fun a => {pq |
      (a = false ∧ (pq.1 = 0 ∨ pq.1 = 1) ∧ pq.2 = 1) ∨
      ((pq.1 = 2 ∨ (pq.1 = 0 ∧ a = true)) ∧ pq.2 = 3)}
    ¬ cleverSplit T 0 {1, 2} {1} ∧ CleverWinning T (.attacker 0 {1, 2}) ![2, 2, 2, 1, 0, 0] := by
  intro T
  have same : SetRel.initActions T 0 = SetRel.initActions T 2 := by
    ext a
    cases a <;> simp [T, SetRel.mem_initActions_iff]
  constructor
  · rintro (empty | sub | sup | eq)
    · simp at empty
    all_goals
      have mem : (2 : Fin 4) ∈ ({1} : Set (Fin 4)) := by
        first | rw [sub] | rw [sup] | rw [eq]
        simp [same]
      simp at mem
  · apply (clever_spectroscopy_correctness (by decide) (by decide) (by decide)).2
    let φ : Formula Bool := .conj 2 (fun _ => false)
      ![.observe true Formula.truth, .observe false (.observe false Formula.truth)]
    have hp : φ.satisfies T 0 := by
      intro i
      fin_cases i <;> simp [Formula.satisfies, Formula.truth_satisfies, T]
    have hn : ∀ q ∈ ({1, 2} : Set (Fin 4)), ¬ φ.satisfies T q := by
      intro q h sat
      rcases h with h | h
      · subst q
        simpa [φ, Formula.satisfies, T] using sat 0
      · obtain rfl : q = 2 := h
        simpa [φ, Formula.satisfies, T] using sat 1
    apply (φ.winning_price T 0 {1, 2} hp hn).mono
    intro k
    fin_cases k <;> exact le_rfl

end

end Papers.arxiv_2303_08904
