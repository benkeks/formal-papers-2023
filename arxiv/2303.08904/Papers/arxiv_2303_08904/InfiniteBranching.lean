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

/-- Two roots, a limit state, its finite approximants, and a deadlock. -/
inductive InfiniteBranchingState
  | left
  | right
  | limit
  | approx (n : ℕ)
  | dead
  deriving DecidableEq

/--
Both roots can start at any finite approximant; only the left can also start at the limit.
The limit enables every numbered action, while approximant `n` enables those below `n`.
-/
def infiniteBranchingStep : Option ℕ → SetRel InfiniteBranchingState InfiniteBranchingState
  | none => {pq |
      (pq.1 = .left ∧ (pq.2 = .limit ∨ ∃ n, pq.2 = .approx n)) ∨
      (pq.1 = .right ∧ ∃ n, pq.2 = .approx n)}
  | some k => {pq |
      pq.2 = .dead ∧ (pq.1 = .limit ∨ ∃ n, pq.1 = .approx n ∧ k < n)}

/-- The counterexample violates image-finiteness at the right root's start action. -/
theorem infiniteBranching_right_successors_infinite :
    {q | (InfiniteBranchingState.right, q) ∈ infiniteBranchingStep none}.Infinite := by
  have h : (Set.range InfiniteBranchingState.approx).Infinite :=
    Set.infinite_range_of_injective (fun _ _ h => InfiniteBranchingState.approx.inj h)
  simpa [infiniteBranchingStep, Set.range, eq_comm] using h

/-- Semantics of the countable witness: one start successor must enable every numbered action. -/
theorem infiniteBranching_countable_witness :
    let test := fun p => ∃ s, (p, s) ∈ infiniteBranchingStep none ∧
      ∀ k : ℕ, ∃ t, (s, t) ∈ infiniteBranchingStep (some k)
    test .left ∧ ¬ test .right := by
  constructor
  · exact ⟨.limit, Or.inl ⟨rfl, Or.inl rfl⟩, fun _ => ⟨.dead, rfl, Or.inl rfl⟩⟩
  · rintro ⟨s, step, allActions⟩
    obtain ⟨n, rfl⟩ : ∃ n, s = .approx n := by simpa [infiniteBranchingStep] using step
    obtain ⟨t, ht⟩ := allActions n
    simp [infiniteBranchingStep] at ht

/-- Every finite-width formula treats the limit like all sufficiently large approximants. -/
theorem finite_formula_approximates (φ : Formula (Option ℕ)) :
    ∃ N, ∀ n ≥ N,
      φ.satisfies infiniteBranchingStep .limit ↔ φ.satisfies infiniteBranchingStep (.approx n) := by
  classical
  induction φ with
  | observe a φ ih =>
      cases a with
      | none =>
          refine ⟨0, ?_⟩
          intro n hn
          simp [Formula.satisfies, infiniteBranchingStep]
      | some k =>
          refine ⟨k + 1, ?_⟩
          intro n hn
          have h : k < n := by omega
          simp [Formula.satisfies, infiniteBranchingStep, h]
  | conj width negative clauses ih =>
      let N := Finset.univ.sup (fun i => Classical.choose (ih i))
      refine ⟨N, ?_⟩
      intro n hn
      have equal : ∀ i, (clauses i).satisfies infiniteBranchingStep .limit ↔
          (clauses i).satisfies infiniteBranchingStep (.approx n) := by
        intro i
        apply Classical.choose_spec (ih i) n
        exact le_trans (Finset.le_sup (f := fun i => Classical.choose (ih i))
          (Finset.mem_univ i)) hn
      constructor <;> intro sat i
      · have h := equal i
        cases hi : negative i <;> simpa [hi, h] using sat i
      · have h := equal i
        cases hi : negative i <;> simpa [hi, h] using sat i

/-- No finite-width formula separates the limit from all finite approximants at once. -/
theorem limit_not_distinguishable_from_approximants :
    ¬ ∃ φ : Formula (Option ℕ), φ.satisfies infiniteBranchingStep .limit ∧
      ∀ n, ¬ φ.satisfies infiniteBranchingStep (.approx n) := by
  rintro ⟨φ, hp, hn⟩
  obtain ⟨N, hN⟩ := finite_formula_approximates φ
  exact hn N ((hN N le_rfl).1 hp)

/-- The two roots satisfy exactly the same finite-width formulas. -/
theorem infiniteBranching_roots_equivalent (φ : Formula (Option ℕ)) :
    φ.satisfies infiniteBranchingStep .left ↔ φ.satisfies infiniteBranchingStep .right := by
  induction φ with
  | observe a φ ih =>
      cases a with
      | none =>
          obtain ⟨N, hN⟩ := finite_formula_approximates φ
          constructor
          · rintro ⟨s, step, sat⟩
            rcases step with ⟨_, rfl | ⟨n, rfl⟩⟩ | ⟨h, _⟩
            · exact ⟨.approx N, Or.inr ⟨rfl, N, rfl⟩, (hN N le_rfl).1 sat⟩
            · exact ⟨.approx n, Or.inr ⟨rfl, n, rfl⟩, sat⟩
            · cases h
          · rintro ⟨s, step, sat⟩
            rcases step with ⟨h, _⟩ | ⟨_, n, rfl⟩
            · cases h
            · exact ⟨.approx n, Or.inl ⟨rfl, Or.inr ⟨n, rfl⟩⟩, sat⟩
      | some k =>
          simp [Formula.satisfies, infiniteBranchingStep]
  | conj width negative clauses ih =>
      constructor <;> intro sat i
      · have h := ih i
        cases hi : negative i <;> simpa [hi, h] using sat i
      · have h := ih i
        cases hi : negative i <;> simpa [hi, h] using sat i

/-- Each finite approximant misses one action enabled at the limit. -/
theorem limit_wins_against_approx (n : ℕ) :
    Winning infiniteBranchingStep (.attacker .limit {.approx n}) ![1, 1, 1, 1, 0, 0] := by
  have hp : (traceFormula [some n]).satisfies infiniteBranchingStep .limit := by
    simp [traceFormula_satisfies_iff, hasTrace, infiniteBranchingStep]
  have hq : ¬ (traceFormula [some n]).satisfies infiniteBranchingStep (.approx n) := by
    simp [traceFormula_satisfies_iff, hasTrace, infiniteBranchingStep]
  apply (trace_winning_price infiniteBranchingStep [some n] .limit {.approx n} hp
    (by simpa using hq)).mono
  intro k
  fin_cases k <;> simp [priceBudget, traceFormula_price]

private theorem enat_two_sub_one : (2 : ℕ∞) - 1 = 1 := by
  change ((2 : ℕ) : ℕ∞) - ((1 : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞)
  rw [← ENat.natCast_sub]

/-- The left root wins with a finite budget despite finite-width logical equivalence. -/
theorem infiniteBranching_attacker_wins :
    Winning infiniteBranchingStep (.attacker .left {.right}) ![2, 2, 1, 1, 0, 0] := by
  let Q := setStep infiniteBranchingStep {.right} none
  have approx : ∀ q ∈ Q, ∃ n, q = InfiniteBranchingState.approx n := by
    intro q ⟨p, hp, step⟩
    have eq : p = .right := Set.mem_singleton_iff.mp hp
    subst p
    simpa [infiniteBranchingStep] using step
  have defWin : Winning infiniteBranchingStep (.defender .limit Q ∅) ![1, 1, 1, 1, 0, 0] := by
    apply Winning.defender
    · intro u next move
      cases move with
      | revival _ _ _ h => exact (Set.not_nonempty_empty h).elim
      | answer _ _ _ h =>
          intro k hk
          fin_cases k <;> simp_all
    · intro u next move
      cases move with
      | revival _ _ _ h => exact (Set.not_nonempty_empty h).elim
      | @answer _ _ _ q hq =>
          obtain ⟨n, rfl⟩ := approx q hq
          have answerResult : Update.result ![.keep, .keep, .keep, .minWith 2, .keep, .keep]
              ![1, 1, 1, 1, 0, 0] = ![1, 1, 1, 1, 0, 0] := by
            funext k
            fin_cases k <;> simp [Update.result]
          rw [answerResult]
          apply Winning.clause (Move.positive _ _)
          · intro k hk
            fin_cases k <;> simp_all
          · have positiveResult : Update.result ![.minWith 3, .keep, .keep, .keep, .keep, .keep]
                ![1, 1, 1, 1, 0, 0] = ![1, 1, 1, 1, 0, 0] := by
              funext k
              fin_cases k <;> simp [Update.result]
            rw [positiveResult]
            exact limit_wins_against_approx n
  have challengeWin : Winning infiniteBranchingStep (.attacker .limit Q) ![1, 2, 1, 1, 0, 0] := by
    apply Winning.attacker (Move.challenge _ _ ∅ (Set.empty_subset _))
    · intro k hk
      fin_cases k <;> simp_all
    · have result : Update.result ![.keep, .decrement, .keep, .keep, .keep, .keep]
          ![1, 2, 1, 1, 0, 0] = ![1, 1, 1, 1, 0, 0] := by
        funext k
        fin_cases k <;> simp [Update.result, enat_two_sub_one]
      rw [result]
      simpa using defWin
  have step : (InfiniteBranchingState.left, InfiniteBranchingState.limit) ∈
      infiniteBranchingStep none := Or.inl ⟨rfl, Or.inl rfl⟩
  apply Winning.attacker (Move.observation none step)
  · intro k hk
    fin_cases k <;> simp_all
  · have result : Update.result ![.decrement, .keep, .keep, .keep, .keep, .keep]
        ![2, 2, 1, 1, 0, 0] = ![1, 2, 1, 1, 0, 0] := by
      funext k
      fin_cases k <;> simp [Update.result, enat_two_sub_one]
    rw [result]
    exact challengeWin

/-- A finite winning budget need not admit any finite-width distinguishing formula. -/
theorem infiniteBranching_counterexample :
    Winning infiniteBranchingStep (.attacker .left {.right}) ![2, 2, 1, 1, 0, 0] ∧
      ¬ ∃ φ : Formula (Option ℕ), φ.distinguishes infiniteBranchingStep .left .right := by
  refine ⟨infiniteBranching_attacker_wins, ?_⟩
  rintro ⟨φ, hp, hq⟩
  exact hq ((infiniteBranching_roots_equivalent φ).1 hp)

/-- The language/game correspondence fails without a finiteness hypothesis, even at simulation. -/
theorem infiniteBranching_simulation_counterexample :
    languagePreorder infiniteBranchingStep (boundedLanguage simulationBudget) .left .right ∧
      ∃ m, minimalWinning (Winning infiniteBranchingStep (.attacker .left {.right})) m ∧
        m ≤ simulationBudget := by
  constructor
  · rw [languagePreorder_iff]
    intro φ _ hp
    exact (infiniteBranching_roots_equivalent φ).1 hp
  · have win : Winning infiniteBranchingStep (.attacker .left {.right}) simulationBudget := by
      apply infiniteBranching_attacker_wins.mono
      intro k
      fin_cases k <;> simp [simulationBudget]
    exact minimalWinning_below _ _ win

end

end Papers.arxiv_2303_08904
