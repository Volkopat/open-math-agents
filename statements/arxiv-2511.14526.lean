import Mathlib

/-!
# arXiv:2511.14526, Theorem 2.2 (Bérczi, Nádor)

ALTERNATIVE STATEMENT, NOT `statement.lean`. This is the special case the paper proves (Conjecture 1.2 for
oriented graphic matroids of directed graphs), exactly as the paper restates it in graph terms. It is a theorem
of the paper, not an open problem. It is given here, compiled, in case the listed claim is read as the proved
part; it is not proved in Lean.

Source: https://arxiv.org/abs/2511.14526, Section 2.

Theorem 2.2: Let D = (V, E) be a directed graph and s, t in V. Suppose A and B are st-embracing spanning trees
of D. Then there exist st-embracing spanning trees A = T_0, T_1, ..., T_(q-1), T_q = B with q <= n - 1 such that
|T_(i-1) symmetric-difference T_i| = 2 and |T_i intersect B| >= |T_(i-1) intersect B| for all i in [q].

Definitions of the paper (Section 1.1): n = |V|. A spanning tree of D is a subset T of E whose underlying
undirected graph forms a spanning tree on V. T[u, v] is the unique path in T from u to v. A directed path from
u to v is a sequence of arcs e_i = v_(i-1) v_i with v_0 = u, v_k = v and all vertices distinct. A spanning tree
B is uv-embracing if B[u, v] is a directed path.

Formalized:
* D is a finite simple directed graph: V is a finite type and E is a finset of ordered pairs, (u, v) being the
  arc from u to v.
* The underlying undirected graph of T is taken as a simple graph (`SimpleGraph.fromRel`), which forgets loops
  and merges two opposite arcs; the size condition |T| + 1 = |V| excludes exactly those, since a tree on V has
  |V| - 1 edges.
* T is st-embracing iff T contains the arcs of some directed path from s to t (in a tree the path between two
  vertices is unique, so this is the path T[s, t]).
-/

namespace OMA.S_arxiv_2511_14526

open scoped symmDiff

variable {V : Type}

/-- `T`, a set of arcs, is a spanning tree: its underlying undirected graph is a tree on `V`. -/
def IsSpanningTree [Fintype V] (T : Finset (V × V)) : Prop :=
  (SimpleGraph.fromRel (fun u v => (u, v) ∈ T)).IsTree ∧ T.card + 1 = Fintype.card V

/-- `T` is `st`-embracing: there are distinct vertices `s = v_0, v_1, ..., v_k = t` such that every
`(v_(i-1), v_i)` is an arc of `T`. -/
def Embracing (T : Finset (V × V)) (s t : V) : Prop :=
  ∃ p : List V, p.head? = some s ∧ p.getLast? = some t ∧ p.Nodup ∧
    p.IsChain (fun u v => (u, v) ∈ T)

/-- Theorem 2.2 of arXiv:2511.14526. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (s t : V)
    (A B : Finset (V × V)),
    A ⊆ E → B ⊆ E → IsSpanningTree A → IsSpanningTree B → Embracing A s t → Embracing B s t →
    ∃ (q : ℕ) (T : ℕ → Finset (V × V)), q ≤ Fintype.card V - 1 ∧ T 0 = A ∧ T q = B ∧
      ∀ i : ℕ, i < q →
        T (i + 1) ⊆ E ∧ IsSpanningTree (T (i + 1)) ∧ Embracing (T (i + 1)) s t ∧
        (T i ∆ T (i + 1)).card = 2 ∧ (T i ∩ B).card ≤ (T (i + 1) ∩ B).card := by sorry

end OMA.S_arxiv_2511_14526
