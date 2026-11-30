import Mathlib

/-!
# arXiv 2610.14893: is the logarithmic factor necessary for plain expression trees?

Source: A. Vozmishchev, Description Complexity Bounds for Analytic Approximations of Lipschitz
Functions, https://arxiv.org/abs/2610.14893 (v1).

The source poses an open QUESTION, not a conjecture.
Abstract: Without the repetition construct the upper bounds carry an additional logarithmic factor,
whose necessity for plain expression trees is left open.
Section 7.4 (Open problems), item 1: Is CC_plain(L, Delta) = Theta(L / Delta) for L >= 1, or does a lower
bound of order (L / Delta) lg(L / Delta) hold?

Definitions of the paper (Section 2).
* A formula is a finite ordered rooted tree whose internal nodes are labelled +, -, *, / (two
  children) or exp (one child) and whose leaves are the variable x or a constant r in Q.  It is
  admissible if every division node has a nonzero denominator at every x in [0,1].
  ||F - f|| is the sup over [0,1] of |F(x) - f(x)| if f is admissible, and +infinity otherwise.
* Lip_L is the class of F : [0,1] -> [0,1] with |F(x) - F(y)| <= L |x - y|.
* Plain descriptions (productions D1 to D4, no block D5), written in prefix order: every node
  symbol costs 4 bits; a constant r = p/q' (p an integer, q' >= 1, not necessarily reduced) is
  written as one sign bit, gamma(|p|+1), gamma(q'), where the Elias code gamma(n) has
  2*floor(lg n)+1 bits.  dc_plain(f) is the least length of a plain description of f.
* CC_plain(L, Delta) = sup over F in Lip_L of min { dc_plain(f) : ||F - f|| <= Delta }.
* Proved in the paper, for all L, Delta > 0 (lg = log base 2):
    CC(L, Delta) <= 435 L/Delta + 12 lg(1/Delta + 2)            (with the repetition construct),
    CC_plain(L, Delta) = O((L/Delta) lg(L/Delta + 2) + lg(1/Delta + 2))     (plain trees).

Formalized: `main` asserts that the additional logarithmic factor is NOT necessary, i.e. that the
upper bound of the same shape as the one with the repetition construct holds for plain trees:
there is a constant C with CC_plain(L, Delta) <= C (L/Delta + lg(1/Delta + 2)) for all
L, Delta > 0.  A proof answers the question one way (the factor can be removed; together with the
paper's lower bound this gives CC_plain = Theta(L/Delta) for L >= 1, Delta <= 1/36); a disproof
answers it the other way (no bound without an extra unbounded factor holds for plain trees).
* `PlainLen f n` says that f has a plain description of exactly n bits (lengths only; the paper
  does not fix the 4-bit codes).  So dc_plain(f) <= B iff there is n <= B with `PlainLen f n`.
* A function F on [0,1] is represented by a function ℝ → ℝ; only its values on [0,1] are used.
* CC_plain(L, Delta) <= B is unfolded as: every F in Lip_L has an admissible f with
  ||F - f|| <= Delta and a plain description of at most B bits.
-/

namespace OMA.S_arxiv_2610_14893

/-- Formulas over the basis `+, -, ×, ÷, exp` with the variable `x` and rational constants. -/
inductive Formula : Type
  | var : Formula
  | const : ℚ → Formula
  | exp : Formula → Formula
  | add : Formula → Formula → Formula
  | sub : Formula → Formula → Formula
  | mul : Formula → Formula → Formula
  | div : Formula → Formula → Formula

/-- The function denoted by a formula (division by zero is given the value `0`; it does not occur
in admissible formulas on `[0,1]`). -/
noncomputable def Formula.eval : Formula → ℝ → ℝ
  | .var, x => x
  | .const r, _ => (r : ℝ)
  | .exp t, x => Real.exp (t.eval x)
  | .add s t, x => s.eval x + t.eval x
  | .sub s t, x => s.eval x - t.eval x
  | .mul s t, x => s.eval x * t.eval x
  | .div s t, x => s.eval x / t.eval x

/-- A formula is admissible if every division node has a nonzero denominator at every
`x ∈ [0,1]`. -/
def Formula.Admissible : Formula → Prop
  | .var => True
  | .const _ => True
  | .exp t => t.Admissible
  | .add s t => s.Admissible ∧ t.Admissible
  | .sub s t => s.Admissible ∧ t.Admissible
  | .mul s t => s.Admissible ∧ t.Admissible
  | .div s t => s.Admissible ∧ t.Admissible ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, t.eval x ≠ 0

/-- Length of Elias' gamma code of `n ≥ 1`: `2 ⌊lg n⌋ + 1` bits. -/
def gammaLen (n : ℕ) : ℕ := 2 * Nat.log 2 n + 1

/-- `PlainLen f n`: the formula `f` has a plain description (productions D1 to D4) of `n` bits.
Each node symbol costs 4 bits; a constant `a / b` (`a ∈ ℤ`, `b ≥ 1`, not necessarily reduced)
costs one sign bit plus `gamma(|a| + 1)` plus `gamma(b)`. -/
inductive PlainLen : Formula → ℕ → Prop
  | var : PlainLen Formula.var 4
  | const (a : ℤ) (b : ℕ) (hb : 1 ≤ b) :
      PlainLen (Formula.const ((a : ℚ) / (b : ℚ)))
        (4 + (1 + gammaLen (a.natAbs + 1) + gammaLen b))
  | exp {t : Formula} {n : ℕ} : PlainLen t n → PlainLen (Formula.exp t) (4 + n)
  | add {s t : Formula} {m n : ℕ} :
      PlainLen s m → PlainLen t n → PlainLen (Formula.add s t) (4 + m + n)
  | sub {s t : Formula} {m n : ℕ} :
      PlainLen s m → PlainLen t n → PlainLen (Formula.sub s t) (4 + m + n)
  | mul {s t : Formula} {m n : ℕ} :
      PlainLen s m → PlainLen t n → PlainLen (Formula.mul s t) (4 + m + n)
  | div {s t : Formula} {m n : ℕ} :
      PlainLen s m → PlainLen t n → PlainLen (Formula.div s t) (4 + m + n)

/-- `F ∈ Lip_L`: `F` maps `[0,1]` into `[0,1]` and is `L`-Lipschitz on `[0,1]`. -/
def LipClass (L : ℝ) (F : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, F x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |F x - F y| ≤ L * |x - y|

/-- `‖F - f‖ ≤ Δ`: `f` is admissible and `|F x - f x| ≤ Δ` for every `x ∈ [0,1]`. -/
def Approximates (F : ℝ → ℝ) (f : Formula) (Δ : ℝ) : Prop :=
  f.Admissible ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, |F x - f.eval x| ≤ Δ

/-- The affirmative answer to the open question of arXiv 2610.14893: for plain expression trees
the additional logarithmic factor is not necessary, i.e. there is a constant `C` with
`CC_plain(L, Δ) ≤ C (L/Δ + lg(1/Δ + 2))` for all `L, Δ > 0`. -/
theorem main :
    ∃ C : ℝ, ∀ L Δ : ℝ, 0 < L → 0 < Δ → ∀ F : ℝ → ℝ, LipClass L F →
      ∃ (f : Formula) (n : ℕ), Approximates F f Δ ∧ PlainLen f n ∧
        (n : ℝ) ≤ C * (L / Δ + Real.logb 2 (1 / Δ + 2)) := by sorry

end OMA.S_arxiv_2610_14893
