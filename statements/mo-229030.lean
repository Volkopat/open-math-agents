import Mathlib

/-!
# Faa di Bruno formula in the compositional form
Source: https://mathoverflow.net/questions/229030
The asker contrasts the easy-to-memorise form (*) of the Faa di Bruno formula, a sum over
compositions (ordered tuples of positive integers) n_1 + ... + n_r = n, with the usual
partition form (**).  The claim below is form (*) itself, for smooth real functions f, g
and every n >= 1:
  (g o f)^(n) / n! = sum_{r=1}^n  g^(r)(f) / r!  *  sum_{n_1+...+n_r = n, n_j >= 1}  prod_j f^(n_j) / n_j!.
-/

namespace OMA.S_mo_229030

theorem main : ∀ (f g : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
    ∀ (n : ℕ), 1 ≤ n → ∀ x : ℝ,
    iteratedDeriv n (g ∘ f) x / (n.factorial : ℝ) =
      ∑ r ∈ Finset.Icc 1 n, iteratedDeriv r g (f x) / (r.factorial : ℝ) *
        ∑ c ∈ (Finset.Nat.antidiagonalTuple r n).filter (fun c => ∀ j, 0 < c j),
          ∏ j, iteratedDeriv (c j) f x / ((c j).factorial : ℝ) := by
  sorry

end OMA.S_mo_229030
