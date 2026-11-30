import Mathlib

/-!
# arXiv 2511.16335: graphs with fixed propagation time one are fast joins (Conjectures 1.7 and 1.8)

Source: D. Ferrero, H. T. Hall, L. Hogben, M. Hunnell, B. Small, *Zero forcing propagation time intervals and
graphs with fixed propagation time*, https://arxiv.org/abs/2511.16335

Listed claim (from the abstract): for each of the two variants (standard and positive semidefinite, PSD) the
paper presents a general form of graphs all of which have fixed propagation time equal to one, and
conjectures that these are the only such graphs. In the paper these are

* Conjecture 1.7. Let `G` be a connected graph. If the upper PSD propagation time of `G` is 1, then `G` is
  a PSD fast join.
* Conjecture 1.8. Let `G` be a connected graph. If the upper standard propagation time of `G` is 1, then
  `G` is a standard fast join.

`main` is the conjunction, Conjecture 1.7 first. Definitions (Section 1 of the paper), for a finite graph `G`:

* Colour change rules, with `B` the set of currently blue vertices.
  CCR-Z: if a blue vertex `u` has a unique white neighbour `w`, then `u` can force `w`.
  CCR-Z+: if `C` is a component of `G - B` and `u` is a blue vertex such that `N_G(u) ∩ V(C) = {w}`, then
  `u` can force `w`.
* `B^(0) = B^[0] = B`, `B^(i+1) = {w : w can be forced by some v, given B^[i] blue}`,
  `B^[i+1] = B^[i] ∪ B^(i+1)`. Let `p` be the greatest integer such that `B^(p)` is not empty. Then `B` is a
  forcing set if and only if `B^[p] = V(G)`, and then `p` is the propagation time of `B`.
* A minimal forcing set is a forcing set no proper subset of which is a forcing set.
* The upper propagation time is the maximum propagation time of any minimal forcing set (Definition 1.2).
  The paper notes that upper propagation time 1 implies lower propagation time 1, so this hypothesis is
  fixed propagation time equal to one. The single vertex has upper propagation time 0.
* Definition 1.5. A graph `G` of order `n >= 2` is a PSD fast join if `G ≅ K_n` or
  `G ≅ (K_{n_1} ⊔ K_{m_1}) ∨ ... ∨ (K_{n_t} ⊔ K_{m_t})` for `t >= 2` and positive integers `n_i`, `m_i`.
  It is a standard fast join if `G ≅ K_n` or `G` is the join of `G_1, ..., G_t` where `t >= 2` and each
  `G_i ≅ n_i K_1` or `G_i ≅ K_{n_i} ⊔ K_{m_i}` with `n_i, m_i >= 2`.
  The bound `n_i >= 2` is read as applying to `n_i K_1` as well: this is the reading under which Theorem 1.6
  of the paper (fast joins have upper propagation time 1) holds, and it is the one used in the proof of
  Theorem 5.10 (every component of the complement is complete of order at least two, or complete bipartite
  with both sides of size at least two). With `n_i = 1` allowed the path on three vertices would qualify.
  A join of vertex-disjoint graphs has all edges of the graphs and all edges between different graphs.
  Here: a map `part` from the vertices to `Fin t`, any two vertices in different classes adjacent, and
  the graph induced on each class isomorphic to the prescribed graph.
-/

namespace OMA.S_arxiv_2511_16335

open SimpleGraph

/-- CCR-Z (standard rule). With `B` the set of blue vertices, the blue vertex `u` can force `w`:
`w` is the unique white neighbour of `u`. -/
def StdForce {V : Type} (G : SimpleGraph V) (B : Set V) (u w : V) : Prop :=
  u ∈ B ∧ G.neighborSet u ∩ Bᶜ = {w}

/-- CCR-Z+ (PSD rule). With `B` the set of blue vertices, the blue vertex `u` can force `w`:
there is a component `C` of `G - B` with `N_G(u) ∩ V(C) = {w}`. -/
def PsdForce {V : Type} (G : SimpleGraph V) (B : Set V) (u w : V) : Prop :=
  u ∈ B ∧ ∃ C : (G.induce Bᶜ).ConnectedComponent,
    G.neighborSet u ∩ (Subtype.val '' C.supp) = {w}

/-- `blueAfter F B i` is `B^[i]`, the set of vertices that are blue after round `i`, for the rule `F`
(`F S u w` means: with `S` blue, `u` can force `w`). -/
def blueAfter {V : Type} (F : Set V → V → V → Prop) (B : Set V) : ℕ → Set V
  | 0 => B
  | i + 1 => blueAfter F B i ∪ {w | ∃ u : V, F (blueAfter F B i) u w}

/-- `forcedIn F B i` is `B^(i)`, the set of vertices forced in round `i`; `B^(0) = B`. -/
def forcedIn {V : Type} (F : Set V → V → V → Prop) (B : Set V) : ℕ → Set V
  | 0 => B
  | i + 1 => {w | ∃ u : V, F (blueAfter F B i) u w}

/-- `B` is a forcing set with propagation time `p`: `p` is the greatest integer such that `B^(p)` is not
empty, and `B^[p]` is the whole vertex set. -/
def HasPropTime {V : Type} (F : Set V → V → V → Prop) (B : Set V) (p : ℕ) : Prop :=
  IsGreatest {i : ℕ | (forcedIn F B i).Nonempty} p ∧ blueAfter F B p = Set.univ

/-- `B` is a forcing set. -/
def IsForcingSet {V : Type} (F : Set V → V → V → Prop) (B : Set V) : Prop :=
  ∃ p : ℕ, HasPropTime F B p

/-- `B` is a minimal forcing set: a forcing set no proper subset of which is a forcing set. -/
def IsMinimalForcingSet {V : Type} (F : Set V → V → V → Prop) (B : Set V) : Prop :=
  IsForcingSet F B ∧ ∀ B' : Set V, B' ⊂ B → ¬ IsForcingSet F B'

/-- The upper propagation time is `m`: `m` is the maximum propagation time of any minimal forcing set. -/
def UpperPropTime {V : Type} (F : Set V → V → V → Prop) (m : ℕ) : Prop :=
  IsGreatest {p : ℕ | ∃ B : Set V, IsMinimalForcingSet F B ∧ HasPropTime F B p} m

/-- `G` is a PSD fast join (Definition 1.5). -/
def IsPsdFastJoin {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  2 ≤ Fintype.card V ∧
    (Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) ∨
      ∃ (t : ℕ) (part : V → Fin t), 2 ≤ t ∧
        (∀ u v : V, part u ≠ part v → G.Adj u v) ∧
        ∀ i : Fin t, ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
          Nonempty (G.induce {v : V | part v = i} ≃g
            ((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m)))))

/-- `G` is a standard fast join (Definition 1.5). -/
def IsStdFastJoin {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  2 ≤ Fintype.card V ∧
    (Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) ∨
      ∃ (t : ℕ) (part : V → Fin t), 2 ≤ t ∧
        (∀ u v : V, part u ≠ part v → G.Adj u v) ∧
        ∀ i : Fin t,
          (∃ n : ℕ, 2 ≤ n ∧
            Nonempty (G.induce {v : V | part v = i} ≃g (⊥ : SimpleGraph (Fin n)))) ∨
          (∃ n m : ℕ, 2 ≤ n ∧ 2 ≤ m ∧
            Nonempty (G.induce {v : V | part v = i} ≃g
              ((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin m))))))

/-- **Conjectures 1.7 and 1.8 of arXiv 2511.16335.** A connected graph whose upper PSD propagation time is 1
is a PSD fast join, and a connected graph whose upper standard propagation time is 1 is a standard fast
join. -/
theorem main :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      UpperPropTime (PsdForce G) 1 → IsPsdFastJoin G) ∧
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
      UpperPropTime (StdForce G) 1 → IsStdFastJoin G) := by sorry

end OMA.S_arxiv_2511_16335
