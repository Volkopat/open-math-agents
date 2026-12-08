import Mathlib

/-!
# Completeness of the potential method for amortized analysis
Source: https://mathoverflow.net/questions/71128
A data structure is a deterministic transition system: states `S`, operations `O`, a transition
`step`, and a nonnegative actual cost `cost s o`. Amortized bound `b s o` (for instance `f n` with
`n` the size of the state `s`): from the initial state `s0`, every finite sequence of operations
has total actual cost at most the total bound. The claim answers the asker: the converse of the
potential method holds. There is a nonnegative potential `Phi` with `Phi s0 = 0` such that on every
reachable state, `cost + Phi(next) - Phi(state) <= b` for every operation.
-/

namespace OMA.S_mo_71128

/-- State after running a list of operations. -/
def run {S O : Type} (step : S → O → S) : S → List O → S
  | s, [] => s
  | s, o :: l => run step (step s o) l

/-- Total of a per-operation quantity `g` along a list of operations. -/
def tot {S O : Type} (step : S → O → S) (g : S → O → ℝ) : S → List O → ℝ
  | _, [] => 0
  | s, o :: l => g s o + tot step g (step s o) l

theorem main : ∀ {S O : Type} (step : S → O → S) (cost b : S → O → ℝ) (s0 : S),
    (∀ s o, 0 ≤ cost s o) →
    (∀ l : List O, tot step cost s0 l ≤ tot step b s0 l) →
    ∃ Phi : S → ℝ, (∀ s, 0 ≤ Phi s) ∧ Phi s0 = 0 ∧
      ∀ s, (∃ l : List O, run step s0 l = s) → ∀ o : O,
        cost s o + Phi (step s o) ≤ b s o + Phi s := by
  sorry

end OMA.S_mo_71128
