import Mathlib

/-!
# Identification of a curious function (Shapley-value function)
Source: https://mathoverflow.net/questions/140702

The asker defines, for `x = ∑ 2^(-p_k)` with positions `p_0 < p_1 < ...` of the ones in the binary
expansion, `f x = ∑ 1 / ((p_k + 1) * choose p_k k)` and asks whether `f` is a known function.

Claim: `f x = ∫_0^1 F_t(x) dt`, where `F_t` is the distribution function of the Bernoulli(t) coin-tossing
measure on binary expansions (the Besicovitch / Salem singular measure with digit-1 probability `t`).
Equivalently `f` is the distribution function of the uniform mixture over `t` of these measures
(the Polya-urn / Laplace-rule-of-succession measure).  Here `F_t(x)` is the probability that an
infinite sequence of independent `t`-biased coin flips (digit `i` has weight `2^(-(i+1))`) is
lexicographically below the digit sequence of `x`; lexicographic and numerical order agree except on
a null set.  The digit sequence of `x` has a one at digit index `i` iff `i + 1` is some `p_k`.
-/

namespace OMA.S_mo_140702

/-- The `t`-biased coin on `Bool` (`true` with probability `t`, `t` clamped to `[0,1]`). -/
noncomputable abbrev coin (t : ℝ) : MeasureTheory.Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (Set.projIcc (0:ℝ) 1 zero_le_one t)

open Classical in
/-- The digit sequence of `∑ 2^(-p k)`: digit `i` (weight `2^(-(i+1))`) is one iff `i+1` is some `p k`. -/
noncomputable def digits (p : ℕ → ℕ) : ℕ → Bool := fun i => decide (∃ k, p k = i + 1)

/-- Sequences lexicographically below `d`. -/
def lexBelow (d : ℕ → Bool) : Set (ℕ → Bool) :=
  {ω | ∃ n, (∀ i < n, ω i = d i) ∧ ω n = false ∧ d n = true}

theorem main : ∀ (p : ℕ → ℕ), StrictMono p → 0 < p 0 →
    ∑' k, 1 / (((p k : ℝ) + 1) * ((p k).choose k : ℝ)) =
      ∫ t in (0:ℝ)..1,
        ((MeasureTheory.Measure.infinitePi (fun _ : ℕ => coin t))
          (lexBelow (digits p))).toReal := by
  sorry

end OMA.S_mo_140702
