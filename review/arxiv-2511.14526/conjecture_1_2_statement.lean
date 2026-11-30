import Mathlib

/-!
# arXiv:2511.14526, Conjecture 1.2 (Bérczi, Nádor)

Source: https://arxiv.org/abs/2511.14526 (A note on embracing exchange sequences in oriented matroids).

Conjecture 1.2: The e-embracing exchange distance of two e-embracing bases of a rank-r oriented matroid is
at most r.

Definitions of the paper (Section 1.1). An oriented matroid M = (E, C) on a finite ground set E is given by
its collection C of signed circuits, each a pair (C+, C-) of disjoint subsets of E, subject to
 (C1) the empty signed set is not in C;
 (C2) if C is in C then -C = (C-, C+) is in C;
 (C3) if C1, C2 are in C and the support of C1 is contained in the support of C2, then C1 = C2 or C1 = -C2;
 (C4) if C1, C2 are in C, C1 is not -C2 and e is in C1+ and in C2-, then some C3 in C has
      C3+ inside (C1+ union C2+) - e and C3- inside (C1- union C2-) - e.
The circuits of the underlying matroid are the supports; a basis of M is a basis of the underlying matroid.
For a basis B and e not in B, the anchored fundamental circuit C(B, e) is the signed circuit with support in
B + e in which e is negative. B is e-embracing if every element of C(B, e) other than e is positive. For
e-embracing bases A and B, an e-embracing exchange sequence is a sequence of bases A = T_0, ..., T_q = B with
every T_i (i in [q]) e-embracing and consecutive bases differing by one exchange; the e-embracing exchange
distance is the least such q, and infinite if there is no such sequence.

Formalized:
* The ground set is a finite type E; a signed set is a pair of finsets; the collection of signed circuits is
  a finset of signed sets.
* A basis is a maximal set containing no support of a signed circuit. The rank r is the size of a basis (all
  bases of a matroid have the same size), so the bound q <= r is written q <= |A|.
* The paper prints the exchange condition as |T_i symmetric-difference T_(i-1)| = 1. Two bases have the same
  size, so that is impossible for distinct bases; it is a misprint for 2 (one element leaves, one enters), which
  is what Theorem 2.2 of the paper, its restatement of the conjecture for directed graphs, prints, and what
  Example 2.1 uses. The statement below uses 2.
* Distance at most r means: there is an e-embracing exchange sequence of some length q <= r.
-/

namespace OMA.S_arxiv_2511_14526

open scoped symmDiff

/-- A signed subset of `E`: the pair `(C⁺, C⁻)` of its positive and its negative elements. -/
abbrev SignedSet (E : Type) := Finset E × Finset E

variable {E : Type} [DecidableEq E]

/-- The support of a signed set. -/
def supp (C : SignedSet E) : Finset E := C.1 ∪ C.2

/-- The opposite signed set `-C = (C⁻, C⁺)`. -/
def neg (C : SignedSet E) : SignedSet E := (C.2, C.1)

/-- `𝒞` is the collection of signed circuits of an oriented matroid on `E`: its members are pairs of
disjoint sets, and the axioms (C1) nontriviality, (C2) symmetry, (C3) incomparability and (C4) circuit
elimination hold. -/
def IsOrientedMatroid (𝒞 : Finset (SignedSet E)) : Prop :=
  (∀ C ∈ 𝒞, Disjoint C.1 C.2) ∧
  ((∅, ∅) ∉ 𝒞) ∧
  (∀ C ∈ 𝒞, neg C ∈ 𝒞) ∧
  (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, supp C₁ ⊆ supp C₂ → C₁ = C₂ ∨ C₁ = neg C₂) ∧
  (∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ neg C₂ → ∀ e ∈ C₁.1 ∩ C₂.2,
    ∃ C₃ ∈ 𝒞, C₃.1 ⊆ (C₁.1 ∪ C₂.1).erase e ∧ C₃.2 ⊆ (C₁.2 ∪ C₂.2).erase e)

/-- `I` is independent in the underlying matroid: it contains the support of no signed circuit. -/
def Indep (𝒞 : Finset (SignedSet E)) (I : Finset E) : Prop :=
  ∀ C ∈ 𝒞, ¬ supp C ⊆ I

/-- `B` is a basis: a maximal independent set of the underlying matroid. -/
def IsBasis (𝒞 : Finset (SignedSet E)) (B : Finset E) : Prop :=
  Indep 𝒞 B ∧ ∀ B' : Finset E, Indep 𝒞 B' → B ⊆ B' → B' = B

/-- `B` is `e`-embracing: `e ∉ B`, and in the anchored fundamental circuit of `e` with respect to `B` (the
signed circuit with support inside `B + e` in which `e` is negative) every element other than `e` is
positive. -/
def Embracing (𝒞 : Finset (SignedSet E)) (e : E) (B : Finset E) : Prop :=
  e ∉ B ∧ ∃ C ∈ 𝒞, supp C ⊆ insert e B ∧ e ∈ C.2 ∧ ∀ x ∈ supp C, x ≠ e → x ∈ C.1

/-- Conjecture 1.2 of arXiv:2511.14526: any two `e`-embracing bases `A`, `B` of an oriented matroid of rank
`r = |A|` are joined by an `e`-embracing exchange sequence `A = T 0, T 1, ..., T q = B` of length `q ≤ r`. -/
theorem main : ∀ (E : Type) [Fintype E] [DecidableEq E] (𝒞 : Finset (SignedSet E)),
    IsOrientedMatroid 𝒞 →
    ∀ (e : E) (A B : Finset E),
      IsBasis 𝒞 A → IsBasis 𝒞 B → Embracing 𝒞 e A → Embracing 𝒞 e B →
      ∃ (q : ℕ) (T : ℕ → Finset E), q ≤ A.card ∧ T 0 = A ∧ T q = B ∧
        ∀ i : ℕ, i < q →
          IsBasis 𝒞 (T (i + 1)) ∧ Embracing 𝒞 e (T (i + 1)) ∧ (T i ∆ T (i + 1)).card = 2 := by sorry

end OMA.S_arxiv_2511_14526
