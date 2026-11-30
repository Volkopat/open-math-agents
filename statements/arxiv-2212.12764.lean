import Mathlib

/-!
# arXiv 2212.12764: the small quasi-kernel conjecture (SQKC)

Source: A. van Hulst, *A Result on the Small Quasi-Kernel Conjecture*, https://arxiv.org/abs/2212.12764

Listed claim (first sentence of the listing, taken from the abstract): it is an open problem whether every
source-free directed graph has a quasi-kernel of size at most `|V(D)|/2`, a problem known as the small
quasi-kernel conjecture (SQKC).

Definitions, all from Section 2 of the paper:

* Any directed graph `D = (V(D), A(D))` is finite and without self-loops. `A(D)` is a set of ordered pairs,
  so there are no parallel arcs, and a pair of opposite arcs `u -> v`, `v -> u` is allowed.
  Here: Mathlib's `Digraph V` on a finite type `V`, with the hypothesis `forall v, not (D.Adj v v)`.
* A vertex `u` is a *source* in `D` if it does not have any ingoing arc (so an isolated vertex is a source);
  `D` is *source-free* if it has no sources, i.e. every vertex has at least one ingoing arc.
  (The abstract, and hence the listing, says a source is a vertex having at least one ingoing arc; that
  sentence is a slip. With it, source-free would mean that there are no arcs at all and the claim would
  fail for a single vertex. Section 2 of the paper, quoted above, is what is formalised.)
* A *quasi-kernel* `Q` is an independent set in `D` such that for all `w` in `V(D)` at least one of:
  (1) `w` is in `Q`; (2) there is `v` in `Q` with `v -> w`; (3) there are `u` in `Q` and `v` in `V(D)` with
  `u -> v` and `v -> w`. Independent: there are no `u`, `v` in `Q` with `u -> v`.
* Size at most `|V(D)|/2` is written `2 * |Q| <= |V(D)|`.

The empty digraph satisfies the claim with `Q` empty. The paper proves the claim only under an unproved
structural assumption, which it restates as a conjecture at the end; the claim itself is open.
-/

namespace OMA.S_arxiv_2212_12764

/-- `u` is a source of `D`: it does not have any ingoing arc. -/
def IsSource {V : Type} (D : Digraph V) (u : V) : Prop :=
  ¬ ∃ v : V, D.Adj v u

/-- `D` is source-free: it does not have any sources, i.e. every vertex has at least one ingoing arc. -/
def SourceFree {V : Type} (D : Digraph V) : Prop :=
  ∀ u : V, ¬ IsSource D u

/-- `Q` is an independent set in `D`: there is no arc from a vertex of `Q` to a vertex of `Q`. -/
def IsIndependent {V : Type} (D : Digraph V) (Q : Finset V) : Prop :=
  ∀ u ∈ Q, ∀ v ∈ Q, ¬ D.Adj u v

/-- `Q` is a quasi-kernel of `D`: an independent set from which every vertex is reached in at most two
directed steps. -/
def IsQuasiKernel {V : Type} (D : Digraph V) (Q : Finset V) : Prop :=
  IsIndependent D Q ∧
    ∀ w : V, w ∈ Q ∨ (∃ v ∈ Q, D.Adj v w) ∨ (∃ u ∈ Q, ∃ v : V, D.Adj u v ∧ D.Adj v w)

/-- **Small quasi-kernel conjecture**: every finite source-free digraph without self-loops has a
quasi-kernel `Q` with `|Q| <= |V(D)|/2`. -/
theorem main : ∀ (V : Type) [Fintype V] (D : Digraph V), (∀ v : V, ¬ D.Adj v v) → SourceFree D →
    ∃ Q : Finset V, IsQuasiKernel D Q ∧ 2 * Q.card ≤ Fintype.card V := by sorry

end OMA.S_arxiv_2212_12764
