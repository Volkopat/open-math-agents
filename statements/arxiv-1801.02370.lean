import Mathlib

/-!
# arXiv:1801.02370, Conjecture 1.3 (Dayanikli, Rautenbach)

Source: https://arxiv.org/abs/1801.02370
(Approximately locating an invisible agent in a graph with relative distance queries).

Conjecture 1.3: The cat can localize the mouse up to distance O(log n) on a connected graph G of order n.
(Abstract: We conjecture that d = O(log n) for every graph G of order n.)

The game, exactly as in Section 1 of the paper. G is a finite, simple, undirected, connected graph. Time
steps are the positive integers. A game is a pair of sequences (m_i), (c_i) of vertices, where m_i (the
mouse) lies in the closed neighbourhood N_G[m_(i-1)] for every i at least 2, and c_i (the cat) is arbitrary.
With d_i = dist_G(c_i, m_i), the bit b_i (for i at least 2) is 1 if d_i is at most d_(i-1) and 0 otherwise.
M_i is the set of all vertices u for which there are vertices mt_1, ..., mt_i with mt_i = u, with mt_j in
N_G[mt_(j-1)] for 2 <= j <= i, and with (dist_G(c_j, mt_j) <= dist_G(c_(j-1), mt_(j-1)) iff b_j = 1) for
2 <= j <= i. The radius of a vertex set M is the minimum over all vertices u of G of max {dist_G(u, m) : m in M}.
The cat follows the strategy (c_1, c_2; f), where f maps finite 0/1 sequences to vertices, if c_1 and c_2 are
its first two probes and c_(i+1) = f(b_2, ..., b_i) for every i at least 2. The cat can localize the mouse up
to distance d if some strategy guarantees, in every game in which the cat follows it, that rad_G(M_i) <= d
for some positive integer i.

Formalized:
* Sequences are functions on the natural numbers used at the indices 1, 2, 3, ... only (the paper's indexing);
  the value at index 0 is never read.
* The radius condition rad_G(M_i) <= d is written as: some vertex u has dist_G(u, v) <= d for all v in M_i.
  (M_i always contains the true position m_i, so it is not empty.)
* The paper defines localization within time t (some i <= t) and, for the slowed-down mouse, localization
  with no time bound (some positive integer i); Conjecture 1.3 names no time bound, and the version with no
  time bound is used. On a finite graph the two agree: for a fixed strategy, M_i depends only on m_1, ..., m_i,
  so by Koenig's lemma a strategy that succeeds in every game succeeds within a bounded time.
* O(log n) is stated with an explicit constant C that does not depend on the graph, with the natural
  logarithm. For n = 1 the bound is 0 and for n >= 2 it is positive, so this is the same as the asymptotic
  reading (finitely many small orders are absorbed into C because rad_G(M) <= n - 1 always).
-/

namespace OMA.S_arxiv_1801_02370

variable {V : Type}

/-- The mouse moves with unit speed: `m (i + 1)` lies in the closed neighbourhood of `m i` for every
time `i ≥ 1`. -/
def MouseWalk (G : SimpleGraph V) (m : ℕ → V) : Prop :=
  ∀ i : ℕ, 1 ≤ i → (m (i + 1) = m i ∨ G.Adj (m i) (m (i + 1)))

/-- The bit `b_i` of the game `(m, c)`, for `i ≥ 2`: `true` if `d_i ≤ d_(i-1)` and `false` if
`d_i > d_(i-1)`, where `d_i = dist_G(c_i, m_i)`. -/
noncomputable def bit (G : SimpleGraph V) (m c : ℕ → V) (i : ℕ) : Bool :=
  decide (G.dist (c i) (m i) ≤ G.dist (c (i - 1)) (m (i - 1)))

/-- The cat follows the strategy `(c₁, c₂; f)` in the game `(m, c)`: its first two probes are `c₁` and
`c₂`, and `c_(i+1) = f (b_2, ..., b_i)` for every `i ≥ 2`. -/
def Follows (G : SimpleGraph V) (c₁ c₂ : V) (f : List Bool → V) (m c : ℕ → V) : Prop :=
  c 1 = c₁ ∧ c 2 = c₂ ∧
    ∀ i : ℕ, 2 ≤ i → c (i + 1) = f ((List.Ico 2 (i + 1)).map (bit G m c))

/-- The set `M_i` of vertices where the mouse can be at time `i`, given the probes `c_1, ..., c_i` and the
bits `b_2, ..., b_i` of the game `(m, c)`. -/
def Possible (G : SimpleGraph V) (m c : ℕ → V) (i : ℕ) : Set V :=
  {u | ∃ mt : ℕ → V, mt i = u ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ i → (mt j = mt (j - 1) ∨ G.Adj (mt (j - 1)) (mt j))) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ i →
      (G.dist (c j) (mt j) ≤ G.dist (c (j - 1)) (mt (j - 1)) ↔ bit G m c j = true))}

/-- The cat can localize the mouse up to distance `d` on `G`: there is a strategy such that in every game
in which the cat follows it, `rad_G(M_i) ≤ d` for some positive integer `i`. -/
def CanLocalize (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (c₁ c₂ : V) (f : List Bool → V), ∀ m c : ℕ → V,
    MouseWalk G m → Follows G c₁ c₂ f m c →
      ∃ i : ℕ, 1 ≤ i ∧ ∃ u : V, ∀ v ∈ Possible G m c i, G.dist u v ≤ d

/-- Conjecture 1.3 of arXiv:1801.02370: there is a constant `C` such that on every finite connected graph
`G` of order `n` the cat can localize the mouse up to some distance `d ≤ C * log n`. -/
theorem main : ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∃ d : ℕ, (d : ℝ) ≤ C * Real.log (Fintype.card V : ℝ) ∧ CanLocalize G d := by sorry

end OMA.S_arxiv_1801_02370
