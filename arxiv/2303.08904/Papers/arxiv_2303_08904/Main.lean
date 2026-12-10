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

public import PaperLib.Logic.TransitionSystem.Defs
import Mathlib.Data.Set.Finite.Lattice

namespace Papers.arxiv_2303_08904

public section

universe u v

variable {Action : Type u} {Process : Type v}

/-- Definition 1: the successors of a set of processes under an action. -/
@[expose] def setStep (T : Action → SetRel Process Process) (P : Set Process) (a : Action) :
    Set Process :=
  {q | ∃ p ∈ P, (p, q) ∈ T a}

/-- Lifting a transition to a singleton recovers its ordinary successors. -/
theorem setStep_singleton (T : Action → SetRel Process Process) (p : Process) (a : Action) :
    setStep T {p} a = (T a).succ p := by
  ext q
  simp [setStep, SetRel.succ]

/-- A finite set has finitely many successors when each of its members does. -/
theorem setStep_finite (T : Action → SetRel Process Process) (Q : Set Process) (a : Action)
    (finiteQ : Q.Finite) (finiteStep : ∀ p, {q | (p, q) ∈ T a}.Finite) :
    (setStep T Q a).Finite := by
  have finiteUnion := finiteQ.biUnion (t := fun p => {q | (p, q) ∈ T a})
    (fun p _ => finiteStep p)
  apply finiteUnion.subset
  intro q ⟨p, hp, step⟩
  exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, step⟩⟩

end

end Papers.arxiv_2303_08904
