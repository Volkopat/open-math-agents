import Mathlib

/-!
# Sets of naturals definable in Goedel's System T are computable
Source: https://mathoverflow.net/questions/319968
The asker views a System T term of type Int -> Bool as a set of natural numbers and asks where
such sets sit in the arithmetical hierarchy. We formalize System T in its combinatory form
(Goedel's original presentation, equivalent to the lambda-calculus version in Girard's book):
simple types over Int and Bool, the combinators K and S, zero, successor, the boolean constants,
the conditional, and the recursor at every type, with application. Terms are interpreted in the
standard set-theoretic model, where the recursor is the primitive recursion operator.
Claim: every set of natural numbers defined by a closed term of type Int -> Bool is a computable
(recursive) set, so it lies at level Delta^0_1 of the arithmetical hierarchy.
-/

namespace OMA.S_mo_319968

/-- Simple types over the base types of naturals and booleans. -/
inductive Ty : Type
  | nat : Ty
  | bool : Ty
  | arr : Ty → Ty → Ty

/-- The standard set-theoretic model. -/
def Ty.denote : Ty → Type
  | .nat => ℕ
  | .bool => Bool
  | .arr a b => a.denote → b.denote

/-- Closed terms of System T in combinatory form. -/
inductive Tm : Ty → Type
  | K {a b : Ty} : Tm (.arr a (.arr b a))
  | S {a b c : Ty} :
      Tm (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c)))
  | zero : Tm .nat
  | succ : Tm (.arr .nat .nat)
  | tt : Tm .bool
  | ff : Tm .bool
  | cond {a : Ty} : Tm (.arr .bool (.arr a (.arr a a)))
  | prec {a : Ty} : Tm (.arr a (.arr (.arr .nat (.arr a a)) (.arr .nat a)))
  | app {a b : Ty} : Tm (.arr a b) → Tm a → Tm b

/-- Denotation of a closed term. -/
def Tm.denote : {σ : Ty} → Tm σ → σ.denote
  | _, .K => fun x _ => x
  | _, .S => fun f g x => f x (g x)
  | _, .zero => (0 : ℕ)
  | _, .succ => fun n : ℕ => n + 1
  | _, .tt => true
  | _, .ff => false
  | _, .cond => fun (b : Bool) x y => if b then x else y
  | _, .prec => fun z s (n : ℕ) => Nat.rec (motive := fun _ => _) z (fun k r => s k r) n
  | _, .app f a => f.denote a.denote

theorem main : ∀ t : Tm (.arr .nat .bool),
    ComputablePred (fun n : ℕ => (@Tm.denote (.arr .nat .bool) t) n = true) := by
  sorry

end OMA.S_mo_319968
