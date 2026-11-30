import Mathlib

/-!
# arXiv 2510.07939, Conjecture 3.7

Source: J. Elmer, K. Kadr, Some formulae relating modular representations of elementary abelian
p-groups, https://arxiv.org/abs/2510.07939 (v1), Section 3.

Setting of the paper.  p is a prime, k a field of characteristic p, G an elementary abelian p-group
of order q = p^n, W a faithful indecomposable kG-module of dimension 2.  In a suitable basis G acts
on W by the matrices [[1, w], [0, 1]], w in E_W, where E_W is a subgroup of (k, +) and G = E_W.
V_m := S^(m-1)(W)^* (dual of the symmetric power), for m = 1, ..., q.
M := sum_{r=1}^{p^(n-1)} V_{rp}.  A module is projective relative to M if it is a direct summand of
X tensor M for some kG-module X (Lemma 2.1 (iii)).  X ≅_M Y (isomorphism in the stable module
category relative to M) means: there exist modules P, Q, projective relative to M, with
X ⊕ P ≅ Y ⊕ Q.

Conjecture 3.7 (verbatim).  Let i, j < q with i + j <= q.  Write i = rp + i', j = sp + j' with
i', j' < p.  Assume i' + j' <= p.  Then we have
  (a) V_i tensor V_j ≅_M  directsum_{l=1}^{min(i',j')} V_{i+j-(2l-1)};
  (b) V_{pr+p-i'} tensor V_{ps+p-j'} ≅_M V_i tensor V_j.

Remark on the source.  The abstract shown on the arXiv listing page prints V_i = S^(i-1)(W^*) and
M = directsum_{r=0}^{p-1} V_{rp}; the paper itself (abstract, introduction and Section 3 of the
TeX source) defines V_m := S^(m-1)(W)^* and M := sum_{r=1}^{p^(n-1)} V_{rp}.  The paper is followed.

Formalized:
* The group is G = E, an additive subgroup of k of order p^n, written multiplicatively
  (`Multiplicative E`); the paper identifies G with E_W in this way.
* `symPow E m` is S^(m-1)(W): the paper's basis a_0, ..., a_(m-1) with the action of equation (11),
  alpha . a_i = sum_{j=0}^{i} C(i,j) alpha^j a_(i-j), is realised as the polynomials of degree < m in
  one variable T with a_i = T^i and alpha acting by T -> T + alpha (`Polynomial.taylor`).
* `V E m` is its dual (contragredient) representation `Representation.dual`, i.e. V_m.  On the dual
  basis x_i this is the paper's equation (12): alpha . x_i = sum_j C(i+j,i) (-alpha)^j x_(i+j).
* `relM E p n` is M, the direct sum over r = 1, ..., p^(n-1) of V_{rp} (index `r.val + 1`).
* All modules are finite dimensional: the auxiliary modules X, P, Q and the complement of a direct
  summand range over representations on `Fin d → k`.
* In (a) the summation index is shifted: l = `l.val + 1`, so the summand is V_{i+j-(2*l.val+1)};
  the subtraction never truncates because 2*l.val + 1 <= i' + j' - 1 <= i + j - 1.
  In (b) r = i / p, i' = i % p, and p*r + p - i' does not truncate because i' < p.
-/

namespace OMA.S_arxiv_2510_07939

/-- `S^(m-1)(W)`: polynomials of degree `< m` over `k`, with `α ∈ E` acting by `T ↦ T + α`. -/
noncomputable def symPow {k : Type*} [Field k] (E : AddSubgroup k) (m : ℕ) :
    Representation k (Multiplicative E) (Polynomial.degreeLT k m) where
  toFun α :=
    (Polynomial.taylor ((Multiplicative.toAdd α : E) : k)).restrict
      (p := Polynomial.degreeLT k m) (q := Polynomial.degreeLT k m)
      (fun f hf => by
        rw [Polynomial.mem_degreeLT] at hf ⊢
        rwa [Polynomial.degree_taylor])
  map_one' := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    simp
  map_mul' α β := by
    refine LinearMap.ext fun f => Subtype.ext ?_
    simp [Polynomial.taylor_taylor]

/-- `V_m = S^(m-1)(W)^*`, the dual of the symmetric power. -/
noncomputable def V {k : Type*} [Field k] (E : AddSubgroup k) (m : ℕ) :
    Representation k (Multiplicative E) (Module.Dual k (Polynomial.degreeLT k m)) :=
  (symPow E m).dual

/-- `M = ⨁_{r=1}^{p^(n-1)} V_{rp}`. -/
noncomputable def relM {k : Type*} [Field k] (E : AddSubgroup k) (p n : ℕ) :
    Representation k (Multiplicative E)
      (DirectSum (Fin (p ^ (n - 1)))
        fun r => Module.Dual k (Polynomial.degreeLT k ((r.val + 1) * p))) :=
  Representation.directSum fun r : Fin (p ^ (n - 1)) => V E ((r.val + 1) * p)

/-- `π` is projective relative to `μ`: it is a direct summand of `ξ ⊗ μ` for some finite
dimensional representation `ξ`. -/
def RelProj {k : Type*} [CommSemiring k] {G : Type*} [Monoid G] {U A : Type*}
    [AddCommMonoid U] [Module k U] [AddCommMonoid A] [Module k A]
    (μ : Representation k G U) (π : Representation k G A) : Prop :=
  ∃ (d e : ℕ) (ξ : Representation k G (Fin d → k)) (π' : Representation k G (Fin e → k)),
    Nonempty ((π.prod π').Equiv (ξ.tprod μ))

/-- `ρ ≅_μ σ`: isomorphism in the stable module category relative to `μ`, i.e. there are `π`, `τ`
projective relative to `μ` with `ρ ⊕ π ≅ σ ⊕ τ`. -/
def StableIso {k : Type*} [CommSemiring k] {G : Type*} [Monoid G] {U A B : Type*}
    [AddCommMonoid U] [Module k U] [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
    (μ : Representation k G U) (ρ : Representation k G A) (σ : Representation k G B) : Prop :=
  ∃ (a b : ℕ) (π : Representation k G (Fin a → k)) (τ : Representation k G (Fin b → k)),
    RelProj μ π ∧ RelProj μ τ ∧ Nonempty ((ρ.prod π).Equiv (σ.prod τ))

/-- Conjecture 3.7 of arXiv 2510.07939, parts (a) and (b). -/
theorem main :
    ∀ (p n : ℕ) (k : Type*) [Field k] [CharP k p] (E : AddSubgroup k),
      p.Prime → Nat.card E = p ^ n →
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i < p ^ n → j < p ^ n → i + j ≤ p ^ n →
        i % p + j % p ≤ p →
        StableIso (relM E p n) ((V E i).tprod (V E j))
            (Representation.directSum
              fun l : Fin (min (i % p) (j % p)) => V E (i + j - (2 * l.val + 1))) ∧
          StableIso (relM E p n)
            ((V E (p * (i / p) + p - i % p)).tprod (V E (p * (j / p) + p - j % p)))
            ((V E i).tprod (V E j)) := by sorry

end OMA.S_arxiv_2510_07939
