import Mathlib

/-!
# Separating transcendence basis whose differentials span the Kahler differentials
Source: https://mathoverflow.net/questions/391827
In the proof of Proposition 3.1 of Lyubeznik's paper one needs, for a finitely generated field
extension `K` of a perfect field `k`, a separating transcendence basis `s` of `K / k` such that
the `K`-vector space of Kahler differentials `Omega_{K/k}` is spanned by the differentials `d x`,
`x` in `s`.  The claim below states exactly this: there is a finite transcendence basis `s` of
`K / k` with `K / k(s)` separable (algebraic), and `Omega_{K/k}` is spanned over `K` by
`{d x : x in s}`.  (Existence of the separating transcendence basis is Mathlib's theorem on
perfect fields; the new content is the spanning statement.)
-/

namespace OMA.S_mo_391827

theorem main : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [PerfectField k]
    [Algebra.EssFiniteType k K],
    ∃ s : Finset K, IsTranscendenceBasis k ((↑) : s → K) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (s : Set K)) K ∧
      Submodule.span K (Set.range fun x : s => KaehlerDifferential.D k K (x : K)) = ⊤ := by
  sorry

end OMA.S_mo_391827
