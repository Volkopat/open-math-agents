import OMAStatements.S_oeis_a365093
import Mathlib.Tactic

namespace OMA.D_oeis_a365093

open OMA.S_oeis_a365093

private lemma A365092_zero : A365092 0 = 0 := by simp [A365092]
private lemma A365092_one : A365092 1 = 0 := by simp [A365092]

private lemma A365092_eq_sum {m : ℕ} (hm : 2 ≤ m) :
    A365092 m = ∑ p ∈ m.primeFactors,
      ((if p = 2 then 2 else 1 + A365092 (p - 1)) + A365092 (m.factorization p)) := by
  cases m with
  | zero => omega
  | succ r =>
    cases r with
    | zero => omega
    | succ n =>
      conv_lhs => rw [A365092]
      exact Finset.sum_attach (n + 2).primeFactors
        (fun p => (if p = 2 then 2 else 1 + A365092 (p - 1)) + A365092 ((n + 2).factorization p))

private lemma A365092_prime {p : ℕ} (hp : p.Prime) :
    A365092 p = if p = 2 then 2 else 1 + A365092 (p - 1) := by
  rw [A365092_eq_sum hp.two_le, hp.primeFactors, Finset.sum_singleton, hp.factorization_self,
    A365092_one, add_zero]

private lemma A365092_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    A365092 (p ^ e) = A365092 p + A365092 e := by
  have h2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  rw [A365092_eq_sum h2, Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.sum_singleton,
    hp.factorization_pow, Finsupp.single_eq_same, A365092_prime hp]

private lemma A365092_mul_coprime {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hcop : Nat.Coprime x y) :
    A365092 (x * y) = A365092 x + A365092 y := by
  by_cases hx1 : x = 1
  · subst hx1; simp [A365092_one]
  by_cases hy1 : y = 1
  · subst hy1; simp [A365092_one]
  have hx2 : 2 ≤ x := by omega
  have hy2 : 2 ≤ y := by omega
  have hxy2 : 2 ≤ x * y := by nlinarith
  rw [A365092_eq_sum hxy2, A365092_eq_sum hx2, A365092_eq_sum hy2]
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  have hdisj : Disjoint x.primeFactors y.primeFactors := hcop.disjoint_primeFactors
  rw [Finset.sum_union hdisj]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hnot : p ∉ y.primeFactors := Finset.disjoint_left.mp hdisj hp
    have hfy : y.factorization p = 0 := by
      rw [Nat.mem_primeFactors] at hnot
      by_contra hne
      have hp' := (Nat.mem_primeFactors.mp hp).1
      have hdvd := Nat.dvd_of_factorization_pos hne
      exact hnot ⟨hp', hdvd, by omega⟩
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hfy, add_zero]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hnot : p ∉ x.primeFactors := Finset.disjoint_right.mp hdisj hp
    have hfx : x.factorization p = 0 := by
      rw [Nat.mem_primeFactors] at hnot
      by_contra hne
      have hp' := (Nat.mem_primeFactors.mp hp).1
      have hdvd := Nat.dvd_of_factorization_pos hne
      exact hnot ⟨hp', hdvd, by omega⟩
    rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hfx, zero_add]

/-- Concrete witness `A365092 47 = 14`, showing `a 14 ≤ 47`. -/
private lemma A365092_47 : A365092 47 = 14 := by
  have h2 : A365092 2 = 2 := by rw [A365092_prime (by norm_num)]; rfl
  have h4 : A365092 4 = 4 := by
    conv_lhs => rw [show (4 : ℕ) = 2 ^ 2 by rfl]
    rw [A365092_prime_pow (by norm_num) (by omega), h2]
  have h5 : A365092 5 = 5 := by rw [A365092_prime (by norm_num)]; simp [h4]
  have h10 : A365092 10 = 7 := by
    conv_lhs => rw [show (10 : ℕ) = 2 * 5 by rfl]
    rw [A365092_mul_coprime (by omega) (by omega) (by decide), h2, h5]
  have h11 : A365092 11 = 8 := by rw [A365092_prime (by norm_num)]; simp [h10]
  have h22 : A365092 22 = 10 := by
    conv_lhs => rw [show (22 : ℕ) = 2 * 11 by rfl]
    rw [A365092_mul_coprime (by omega) (by omega) (by decide), h2, h11]
  have h23 : A365092 23 = 11 := by rw [A365092_prime (by norm_num)]; simp [h22]
  have h46 : A365092 46 = 13 := by
    conv_lhs => rw [show (46 : ℕ) = 2 * 23 by rfl]
    rw [A365092_mul_coprime (by omega) (by omega) (by decide), h2, h23]
  rw [A365092_prime (by norm_num)]; simp [h46]

/-- Concrete witness `A365092 2447 = 28`, showing `{k | 1 ≤ k ∧ A365092 k = 28}` is nonempty. -/
private lemma A365092_2447 : A365092 2447 = 28 := by
  have h2 : A365092 2 = 2 := by rw [A365092_prime (by norm_num)]; rfl
  have h3 : A365092 3 = 3 := by rw [A365092_prime (by norm_num)]; simp [h2]
  have h4 : A365092 4 = 4 := by
    conv_lhs => rw [show (4 : ℕ) = 2 ^ 2 by rfl]
    rw [A365092_prime_pow (by norm_num) (by omega), h2]
  have h12 : A365092 12 = 7 := by
    conv_lhs => rw [show (12 : ℕ) = 4 * 3 by rfl]
    rw [A365092_mul_coprime (by omega) (by omega) (by decide), h4, h3]
  have h13 : A365092 13 = 8 := by rw [A365092_prime (by norm_num)]; simp [h12]
  have h26 : A365092 26 = 10 := by
    conv_lhs => rw [show (26 : ℕ) = 2 * 13 by rfl]
    rw [A365092_mul_coprime (by omega) (by omega) (by decide), h2, h13]
  have h1222 : A365092 1222 = 24 := by
    conv_lhs => rw [show (1222 : ℕ) = 26 * 47 by rfl]
    rw [A365092_mul_coprime (by omega) (by omega) (by decide), h26, A365092_47]
  have h1223 : A365092 1223 = 25 := by rw [A365092_prime (by norm_num)]; simp [h1222]
  have h2446 : A365092 2446 = 27 := by
    conv_lhs => rw [show (2446 : ℕ) = 2 * 1223 by rfl]
    rw [A365092_mul_coprime (by omega) (by omega) (by decide), h2, h1223]
  rw [A365092_prime (by norm_num)]; simp [h2446]

/-- Compact balanced binary lookup tree for O(log k) kernel evaluation of `A365092(0..2209)`. -/
private inductive NTree
  | Z
  | L (v : ℕ)
  | N (l r : NTree)

open NTree in
private def NTree.get : NTree → ℕ → ℕ
  | Z, _ => 0
  | L v, _ => v
  | N l r, k => if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)

open NTree in
private def fTbl : NTree :=
  N (N (N (N (N (N (N (N (N (N (N (N (L 0) (L 10)) (N (L 9) (L 0))) (N (N (L 7) (L 0)) (N (L 10) (L 0)))) (N (N (N (L 7) (L 0)) (N (L 12) (L 0))) (N (N (L 10) (L 0)) (N (L 13) (L 0))))) (N (N (N (N (L 8) (L 15)) (N (L 13) (L 0))) (N (N (L 13) (L 0)) (N (L 16) (L 0)))) (N (N (N (L 11) (L 0)) (N (L 16) (L 0))) (N (N (L 14) (L 0)) (N (L 16) (L 0)))))) (N (N (N (N (N (L 7) (L 18)) (N (L 14) (L 0))) (N (N (L 12) (L 0)) (N (L 14) (L 0)))) (N (N (N (L 12) (L 0)) (N (L 16) (L 0))) (N (N (L 15) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 10) (L 0)) (N (L 15) (L 0))) (N (N (L 15) (L 0)) (N (L 13) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 18) (L 0))) (N (N (L 15) (L 0)) (N (L 18) (L 0))))))) (N (N (N (N (N (N (L 7) (L 20)) (N (L 18) (L 0))) (N (N (L 14) (L 0)) (N (L 15) (L 0)))) (N (N (N (L 12) (L 0)) (N (L 18) (L 0))) (N (N (L 14) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 12) (L 21)) (N (L 17) (L 0))) (N (N (L 16) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 17) (L 0))) (N (N (L 18) (L 0)) (N (L 20) (L 0)))))) (N (N (N (N (N (L 10) (L 21)) (N (L 18) (L 0))) (N (N (L 15) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 19) (L 0))) (N (N (L 13) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 13) (L 0)) (N (L 18) (L 0))) (N (N (L 18) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 18) (L 0)))))))) (N (N (N (N (N (N (N (L 6) (L 21)) (N (L 19) (L 0))) (N (N (L 17) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 13) (L 0))) (N (N (L 14) (L 0)) (N (L 19) (L 0))))) (N (N (N (N (L 11) (L 19)) (N (L 17) (L 0))) (N (N (L 17) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 20) (L 0))) (N (N (L 17) (L 0)) (N (L 16) (L 0)))))) (N (N (N (N (N (L 11) (L 20)) (N (L 20) (L 0))) (N (N (L 16) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 18) (L 0))) (N (N (L 19) (L 0)) (N (L 19) (L 0))))) (N (N (N (N (L 14) (L 0)) (N (L 20) (L 0))) (N (N (L 16) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 20) (L 0))) (N (N (L 19) (L 0)) (N (L 14) (L 0))))))) (N (N (N (N (N (N (L 9) (L 22)) (N (L 20) (L 0))) (N (N (L 17) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 20) (L 0))) (N (N (L 16) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 14) (L 0)) (N (L 16) (L 0))) (N (N (L 18) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 12) (L 0)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 20) (L 0)))))) (N (N (N (N (N (L 12) (L 17)) (N (L 20) (L 0))) (N (N (L 17) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 20) (L 0))) (N (N (L 19) (L 0)) (N (L 19) (L 0))))) (N (N (N (N (L 14) (L 0)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 19) (L 0))) (N (N (L 17) (L 0)) (N (L 20) (L 0))))))))) (N (N (N (N (N (N (N (N (L 5) (L 13)) (N (L 20) (L 0))) (N (N (L 18) (L 0)) (N (L 16) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 22) (L 0))) (N (N (L 16) (L 0)) (N (L 17) (L 0))))) (N (N (N (N (L 12) (L 22)) (N (L 21) (L 0))) (N (N (L 12) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 22) (L 0))) (N (N (L 18) (L 0)) (N (L 20) (L 0)))))) (N (N (N (N (N (L 10) (L 23)) (N (L 18) (L 0))) (N (N (L 16) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 15) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 12) (L 0)) (N (L 17) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 20) (L 0))) (N (N (L 15) (L 0)) (N (L 22) (L 0))))))) (N (N (N (N (N (N (L 10) (L 21)) (N (L 19) (L 0))) (N (N (L 19) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 21) (L 0))) (N (N (L 17) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 14) (L 0)) (N (L 20) (L 0))) (N (N (L 17) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 20) (L 0))) (N (N (L 18) (L 0)) (N (L 18) (L 0)))))) (N (N (N (N (N (L 13) (L 24)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 22) (L 0))) (N (N (L 16) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 17) (L 0))) (N (N (L 13) (L 0)) (N (L 24) (L 0)))))))) (N (N (N (N (N (N (N (L 8) (L 21)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 15) (L 0))) (N (N (L 18) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 13) (L 20)) (N (L 16) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 22) (L 0))) (N (N (L 21) (L 0)) (N (L 13) (L 0)))))) (N (N (N (N (N (L 13) (L 22)) (N (L 22) (L 0))) (N (N (L 15) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 18) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 11) (L 0)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 20) (L 0))) (N (N (L 19) (L 0)) (N (L 16) (L 0))))))) (N (N (N (N (N (N (L 11) (L 24)) (N (L 16) (L 0))) (N (N (L 19) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 22) (L 0))) (N (N (L 18) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 18) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 21) (L 0)))))) (N (N (N (N (N (L 13) (L 19)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 18) (L 0))) (N (N (L 18) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 20) (L 0)))))))))) (N (N (N (N (N (N (N (N (N (L 4) (L 18)) (N (L 12) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 23) (L 0))) (N (N (L 15) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 15) (L 20)) (N (L 13) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 20) (L 0))) (N (N (L 16) (L 0)) (N (L 22) (L 0)))))) (N (N (N (N (N (L 11) (L 17)) (N (L 21) (L 0))) (N (N (L 20) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 11) (L 0)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 12) (L 0)) (N (L 22) (L 0))) (N (N (L 21) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 20) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0))))))) (N (N (N (N (N (N (L 9) (L 23)) (N (L 22) (L 0))) (N (N (L 17) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 24) (L 0))) (N (N (L 21) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 18) (L 0))) (N (N (L 14) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 14) (L 0))) (N (N (L 21) (L 0)) (N (L 17) (L 0)))))) (N (N (N (N (N (L 11) (L 24)) (N (L 21) (L 0))) (N (N (L 16) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 23) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 23) (L 0))) (N (N (L 21) (L 0)) (N (L 21) (L 0)))))))) (N (N (N (N (N (N (N (L 9) (L 26)) (N (L 20) (L 0))) (N (N (L 18) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 19) (L 0))) (N (N (L 17) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 14) (L 22)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 20) (L 0)))))) (N (N (N (N (N (L 13) (L 23)) (N (L 23) (L 0))) (N (N (L 19) (L 0)) (N (L 16) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 23) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 20) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 23) (L 0))) (N (N (L 17) (L 0)) (N (L 24) (L 0))))))) (N (N (N (N (N (N (L 12) (L 20)) (N (L 23) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 19) (L 0))) (N (N (L 20) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 14) (L 0)) (N (L 22) (L 0))) (N (N (L 21) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 20) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0)))))) (N (N (N (N (N (L 15) (L 20)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 23) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 23) (L 0))) (N (N (L 16) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 12) (L 0)) (N (L 21) (L 0))) (N (N (L 23) (L 0)) (N (L 23) (L 0))))))))) (N (N (N (N (N (N (N (N (L 7) (L 22)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 19) (L 0))) (N (N (L 20) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 15) (L 24)) (N (L 18) (L 0))) (N (N (L 14) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 23) (L 0))) (N (N (L 20) (L 0)) (N (L 24) (L 0)))))) (N (N (N (N (N (L 12) (L 23)) (N (L 19) (L 0))) (N (N (L 15) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 20) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 14) (L 0)) (N (L 19) (L 0))) (N (N (L 21) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 23) (L 0))) (N (N (L 12) (L 0)) (N (L 24) (L 0))))))) (N (N (N (N (N (N (L 12) (L 23)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 23) (L 0))) (N (N (L 21) (L 0)) (N (L 17) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 23) (L 0))) (N (N (L 17) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 17) (L 0))) (N (N (L 23) (L 0)) (N (L 20) (L 0)))))) (N (N (N (N (N (L 10) (L 20)) (N (L 24) (L 0))) (N (N (L 20) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 24) (L 0))) (N (N (L 18) (L 0)) (N (L 19) (L 0))))) (N (N (N (N (L 18) (L 0)) (N (L 20) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 19) (L 0))) (N (N (L 15) (L 0)) (N (L 17) (L 0)))))))) (N (N (N (N (N (N (N (L 10) (L 24)) (N (L 23) (L 0))) (N (N (L 15) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 18) (L 0))) (N (N (L 20) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 15) (L 23)) (N (L 23) (L 0))) (N (N (L 21) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 24) (L 0))) (N (N (L 21) (L 0)) (N (L 15) (L 0)))))) (N (N (N (N (N (L 15) (L 25)) (N (L 20) (L 0))) (N (N (L 17) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 13) (L 0))) (N (N (L 21) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 23) (L 0))) (N (N (L 20) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 15) (L 0))) (N (N (L 20) (L 0)) (N (L 18) (L 0))))))) (N (N (N (N (N (N (L 12) (L 22)) (N (L 18) (L 0))) (N (N (L 20) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 23) (L 0))) (N (N (L 20) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 18) (L 0)) (N (L 19) (L 0))) (N (N (L 17) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 23) (L 0))) (N (N (L 20) (L 0)) (N (L 22) (L 0)))))) (N (N (N (N (N (L 15) (L 22)) (N (L 21) (L 0))) (N (N (L 20) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 18) (L 0))) (N (N (L 20) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 23) (L 0))) (N (N (L 20) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 23) (L 0))) (N (N (L 19) (L 0)) (N (L 21) (L 0))))))))))) (N (N (N (N (N (N (N (N (N (N (L 2) (L 20)) (N (L 16) (L 0))) (N (N (L 10) (L 0)) (N (L 13) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 16) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 15) (L 17)) (N (L 15) (L 0))) (N (N (L 21) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 24) (L 0))) (N (N (L 16) (L 0)) (N (L 15) (L 0)))))) (N (N (N (N (N (L 13) (L 21)) (N (L 18) (L 0))) (N (N (L 11) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 19) (L 0))) (N (N (L 22) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 13) (L 0)) (N (L 22) (L 0))) (N (N (L 18) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 24) (L 0))) (N (N (L 20) (L 0)) (N (L 24) (L 0))))))) (N (N (N (N (N (N (L 9) (L 25)) (N (L 15) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 18) (L 0))) (N (N (L 16) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 9) (L 0)) (N (L 19) (L 0))) (N (N (L 18) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0)))))) (N (N (N (N (N (L 10) (L 23)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 23) (L 0))) (N (N (L 15) (L 0)) (N (L 19) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 11) (L 0))) (N (N (L 18) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 16) (L 0))) (N (N (L 22) (L 0)) (N (L 20) (L 0)))))))) (N (N (N (N (N (N (N (L 7) (L 23)) (N (L 21) (L 0))) (N (N (L 20) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 24) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 13) (L 21)) (N (L 20) (L 0))) (N (N (L 22) (L 0)) (N (L 15) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 24) (L 0))) (N (N (L 19) (L 0)) (N (L 20) (L 0)))))) (N (N (N (N (N (L 13) (L 24)) (N (L 22) (L 0))) (N (N (L 16) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 12) (L 0)) (N (L 21) (L 0))) (N (N (L 16) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 22) (L 0))) (N (N (L 12) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 22) (L 0))) (N (N (L 15) (L 0)) (N (L 24) (L 0))))))) (N (N (N (N (N (N (L 9) (L 24)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 18) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 10) (L 0))) (N (N (L 22) (L 0)) (N (L 20) (L 0)))))) (N (N (N (N (N (L 13) (L 27)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 20) (L 0))) (N (N (L 15) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 12) (L 0)) (N (L 22) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 20) (L 0))))))))) (N (N (N (N (N (N (N (N (L 7) (L 14)) (N (L 24) (L 0))) (N (N (L 18) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 22) (L 0))) (N (N (L 18) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 16) (L 24)) (N (L 22) (L 0))) (N (N (L 17) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 24) (L 0))) (N (N (L 18) (L 0)) (N (L 18) (L 0)))))) (N (N (N (N (N (L 12) (L 25)) (N (L 20) (L 0))) (N (N (L 18) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 17) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 14) (L 0)) (N (L 19) (L 0))) (N (N (L 18) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 24) (L 0))))))) (N (N (N (N (N (N (L 11) (L 23)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 23) (L 0))) (N (N (L 14) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 14) (L 0)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 20) (L 0))) (N (N (L 22) (L 0)) (N (L 18) (L 0)))))) (N (N (N (N (N (L 15) (L 25)) (N (L 20) (L 0))) (N (N (L 18) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 19) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 19) (L 0))) (N (N (L 22) (L 0)) (N (L 26) (L 0)))))))) (N (N (N (N (N (N (N (L 10) (L 22)) (N (L 18) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 17) (L 0))) (N (N (L 20) (L 0)) (N (L 19) (L 0))))) (N (N (N (N (L 16) (L 24)) (N (L 21) (L 0))) (N (N (L 17) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 21) (L 0))) (N (N (L 23) (L 0)) (N (L 25) (L 0)))))) (N (N (N (N (N (L 12) (L 24)) (N (L 24) (L 0))) (N (N (L 20) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 20) (L 0))) (N (N (L 21) (L 0)) (N (L 26) (L 0))))) (N (N (N (N (L 13) (L 0)) (N (L 19) (L 0))) (N (N (L 18) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 24) (L 0))) (N (N (L 20) (L 0)) (N (L 24) (L 0))))))) (N (N (N (N (N (N (L 13) (L 17)) (N (L 18) (L 0))) (N (N (L 18) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 19) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 17) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 23) (L 0))) (N (N (L 20) (L 0)) (N (L 25) (L 0)))))) (N (N (N (N (N (L 15) (L 24)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 20) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 10) (L 0)) (N (L 18) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 21) (L 0)) (N (L 19) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0)))))))))) (N (N (N (N (N (N (N (N (N (L 5) (L 24)) (N (L 20) (L 0))) (N (N (L 18) (L 0)) (N (L 13) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 24) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 16) (L 21)) (N (L 16) (L 0))) (N (N (L 17) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 20) (L 0))) (N (N (L 21) (L 0)) (N (L 23) (L 0)))))) (N (N (N (N (N (L 13) (L 21)) (N (L 22) (L 0))) (N (N (L 16) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 12) (L 0)) (N (L 15) (L 0))) (N (N (L 21) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 24) (L 0))) (N (N (L 21) (L 0)) (N (L 14) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 23) (L 0))))))) (N (N (N (N (N (N (L 10) (L 23)) (N (L 21) (L 0))) (N (N (L 17) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 25) (L 0))) (N (N (L 21) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 20) (L 0))) (N (N (L 18) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 20) (L 0))) (N (N (L 22) (L 0)) (N (L 24) (L 0)))))) (N (N (N (N (N (L 12) (L 21)) (N (L 22) (L 0))) (N (N (L 17) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 24) (L 0))) (N (N (L 21) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 18) (L 0)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 10) (L 0)) (N (L 20) (L 0))) (N (N (L 22) (L 0)) (N (L 21) (L 0)))))))) (N (N (N (N (N (N (N (L 10) (L 23)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 22) (L 0))) (N (N (L 21) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 12) (L 24)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 23) (L 0))) (N (N (L 15) (L 0)) (N (L 21) (L 0)))))) (N (N (N (N (N (L 14) (L 21)) (N (L 20) (L 0))) (N (N (L 21) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 24) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 18) (L 0)) (N (L 21) (L 0))) (N (N (L 15) (L 0)) (N (L 16) (L 0)))) (N (N (N (L 21) (L 0)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 23) (L 0))))))) (N (N (N (N (N (N (L 8) (L 21)) (N (L 18) (L 0))) (N (N (L 22) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 24) (L 0))) (N (N (L 18) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 21) (L 0))) (N (N (L 17) (L 0)) (N (L 25) (L 0)))))) (N (N (N (N (N (L 16) (L 15)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 22) (L 0))) (N (N (L 20) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 21) (L 0))) (N (N (L 17) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 19) (L 0))) (N (N (L 15) (L 0)) (N (L 24) (L 0))))))))) (N (N (N (N (N (N (N (N (L 8) (L 23)) (N (L 22) (L 0))) (N (N (L 21) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 16) (L 21)) (N (L 23) (L 0))) (N (N (L 16) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 25) (L 0)))))) (N (N (N (N (N (L 13) (L 24)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 19) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 24) (L 0))) (N (N (L 13) (L 0)) (N (L 18) (L 0))))))) (N (N (N (N (N (N (L 13) (L 24)) (N (L 23) (L 0))) (N (N (L 18) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 24) (L 0))) (N (N (L 11) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 18) (L 0))) (N (N (L 21) (L 0)) (N (L 21) (L 0)))))) (N (N (N (N (N (L 15) (L 24)) (N (L 15) (L 0))) (N (N (L 21) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 24) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 21) (L 0))) (N (N (L 13) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 24) (L 0))) (N (N (L 16) (L 0)) (N (L 24) (L 0)))))))) (N (N (N (N (N (N (N (L 10) (L 25)) (N (L 20) (L 0))) (N (N (L 16) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 23) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 16) (L 24)) (N (L 18) (L 0))) (N (N (L 21) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 25) (L 0))) (N (N (L 22) (L 0)) (N (L 20) (L 0)))))) (N (N (N (N (N (L 16) (L 20)) (N (L 22) (L 0))) (N (N (L 17) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 22) (L 0))) (N (N (L 21) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 16) (L 0))) (N (N (L 20) (L 0)) (N (L 23) (L 0))))))) (N (N (N (N (N (N (L 13) (L 24)) (N (L 20) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 23) (L 0))) (N (N (L 21) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 20) (L 0))) (N (N (L 16) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 18) (L 0))) (N (N (L 21) (L 0)) (N (L 23) (L 0)))))) (N (N (N (N (N (L 13) (L 23)) (N (L 20) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 24) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))))))))))) (N (N (N (N (N (N (N (N (N (N (N (L 0) (L 25)) (N (L 18) (L 0))) (N (N (L 14) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 8) (L 0)) (N (L 22) (L 0))) (N (N (L 11) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 15) (L 25)) (N (L 14) (L 0))) (N (N (L 14) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 17) (L 0))) (N (N (L 22) (L 0)) (N (L 20) (L 0)))))) (N (N (N (N (N (L 13) (L 19)) (N (L 15) (L 0))) (N (N (L 13) (L 0)) (N (L 15) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 24) (L 0))) (N (N (L 15) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 11) (L 0)) (N (L 16) (L 0))) (N (N (L 22) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 19) (L 0))) (N (N (L 13) (L 0)) (N (L 23) (L 0))))))) (N (N (N (N (N (N (L 11) (L 21)) (N (L 19) (L 0))) (N (N (L 16) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 9) (L 0)) (N (L 20) (L 0))) (N (N (L 19) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 17) (L 16)) (N (L 22) (L 0))) (N (N (L 17) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 24) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0)))))) (N (N (N (N (N (L 11) (L 24)) (N (L 22) (L 0))) (N (N (L 20) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 14) (L 0))) (N (N (L 22) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 12) (L 0)) (N (L 19) (L 0))) (N (N (L 22) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 23) (L 0))) (N (N (L 22) (L 0)) (N (L 19) (L 0)))))))) (N (N (N (N (N (N (N (L 7) (L 25)) (N (L 23) (L 0))) (N (N (L 13) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 14) (L 0))) (N (N (L 21) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 16) (L 22)) (N (L 23) (L 0))) (N (N (L 16) (L 0)) (N (L 13) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 18) (L 0))) (N (N (L 22) (L 0)) (N (L 23) (L 0)))))) (N (N (N (N (N (L 7) (L 21)) (N (L 20) (L 0))) (N (N (L 17) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 19) (L 0))) (N (N (L 23) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 18) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 21) (L 0))) (N (N (L 20) (L 0)) (N (L 25) (L 0))))))) (N (N (N (N (N (N (L 8) (L 22)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 21) (L 0))) (N (N (L 20) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 17) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 25) (L 0))) (N (N (L 17) (L 0)) (N (L 25) (L 0)))))) (N (N (N (N (N (L 13) (L 18)) (N (L 18) (L 0))) (N (N (L 9) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 22) (L 0))) (N (N (L 20) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 24) (L 0))) (N (N (L 14) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 15) (L 0))) (N (N (L 18) (L 0)) (N (L 24) (L 0))))))))) (N (N (N (N (N (N (N (N (L 5) (L 17)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 23) (L 0))) (N (N (L 19) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 13) (L 24)) (N (L 18) (L 0))) (N (N (L 22) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 19) (L 0))) (N (N (L 20) (L 0)) (N (L 25) (L 0)))))) (N (N (N (N (N (L 11) (L 21)) (N (L 19) (L 0))) (N (N (L 18) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 22) (L 0))) (N (N (L 13) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 15) (L 0))) (N (N (L 22) (L 0)) (N (L 16) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 23) (L 0))))))) (N (N (N (N (N (N (L 11) (L 22)) (N (L 22) (L 0))) (N (N (L 20) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 22) (L 0))) (N (N (L 18) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 10) (L 0)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0)))))) (N (N (N (N (N (L 14) (L 25)) (N (L 23) (L 0))) (N (N (L 20) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 10) (L 0)) (N (L 24) (L 0))) (N (N (L 16) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 22) (L 0))) (N (N (L 20) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 14) (L 0)))))))) (N (N (N (N (N (N (N (L 7) (L 25)) (N (L 22) (L 0))) (N (N (L 20) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 12) (L 25)) (N (L 24) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 23) (L 0))) (N (N (L 18) (L 0)) (N (L 21) (L 0)))))) (N (N (N (N (N (L 14) (L 23)) (N (L 22) (L 0))) (N (N (L 16) (L 0)) (N (L 16) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 12) (L 0))) (N (N (L 22) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 18) (L 0))) (N (N (L 8) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 23) (L 0))) (N (N (L 18) (L 0)) (N (L 19) (L 0))))))) (N (N (N (N (N (N (L 11) (L 24)) (N (L 25) (L 0))) (N (N (L 20) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 22) (L 0))) (N (N (L 18) (L 0)) (N (L 14) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 22) (L 0))) (N (N (L 18) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 26) (L 0)))))) (N (N (N (N (N (L 10) (L 20)) (N (L 21) (L 0))) (N (N (L 20) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 23) (L 0))) (N (N (L 20) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 25) (L 0))) (N (N (L 18) (L 0)) (N (L 24) (L 0)))))))))) (N (N (N (N (N (N (N (N (N (L 5) (L 19)) (N (L 12) (L 0))) (N (N (L 22) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 13) (L 0))) (N (N (L 16) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 14) (L 19)) (N (L 22) (L 0))) (N (N (L 20) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 21) (L 0))) (N (N (L 20) (L 0)) (N (L 21) (L 0)))))) (N (N (N (N (N (L 14) (L 22)) (N (L 22) (L 0))) (N (N (L 20) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 22) (L 0))) (N (N (L 17) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 13) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 23) (L 0))) (N (N (L 16) (L 0)) (N (L 20) (L 0))))))) (N (N (N (N (N (N (L 10) (L 25)) (N (L 23) (L 0))) (N (N (L 18) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 20) (L 0))) (N (N (L 22) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 22) (L 0))) (N (N (L 15) (L 0)) (N (L 14) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 14) (L 0))) (N (N (L 22) (L 0)) (N (L 21) (L 0)))))) (N (N (N (N (N (L 12) (L 21)) (N (L 13) (L 0))) (N (N (L 17) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 24) (L 0))) (N (N (L 22) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 23) (L 0))) (N (N (L 19) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 17) (L 0))) (N (N (L 22) (L 0)) (N (L 26) (L 0)))))))) (N (N (N (N (N (N (N (L 9) (L 27)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 20) (L 0))) (N (N (L 22) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 15) (L 11)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 12) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 21) (L 0)))))) (N (N (N (N (N (L 12) (L 20)) (N (L 24) (L 0))) (N (N (L 19) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 22) (L 0))) (N (N (L 22) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 24) (L 0))) (N (N (L 16) (L 0)) (N (L 19) (L 0))))))) (N (N (N (N (N (N (L 13) (L 24)) (N (L 23) (L 0))) (N (N (L 18) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 23) (L 0))) (N (N (L 21) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 20) (L 0))) (N (N (L 19) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 14) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0)))))) (N (N (N (N (N (L 13) (L 18)) (N (L 16) (L 0))) (N (N (L 17) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 22) (L 0))) (N (N (L 22) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 13) (L 0)) (N (L 20) (L 0))) (N (N (L 17) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 20) (L 0))) (N (N (L 24) (L 0)) (N (L 20) (L 0))))))))) (N (N (N (N (N (N (N (N (L 8) (L 21)) (N (L 20) (L 0))) (N (N (L 16) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 23) (L 0))) (N (N (L 22) (L 0)) (N (L 15) (L 0))))) (N (N (N (N (L 17) (L 24)) (N (L 22) (L 0))) (N (N (L 15) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 19) (L 0))) (N (N (L 17) (L 0)) (N (L 25) (L 0)))))) (N (N (N (N (N (L 14) (L 15)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 25) (L 0))) (N (N (L 15) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 20) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 21) (L 0)) (N (L 19) (L 0))) (N (N (L 23) (L 0)) (N (L 25) (L 0))))))) (N (N (N (N (N (N (L 10) (L 25)) (N (L 22) (L 0))) (N (N (L 22) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 20) (L 0))) (N (N (L 17) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 19) (L 0))) (N (N (L 18) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 18) (L 0))) (N (N (L 24) (L 0)) (N (L 24) (L 0)))))) (N (N (N (N (N (L 11) (L 26)) (N (L 21) (L 0))) (N (N (L 17) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 23) (L 0))) (N (N (L 19) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 19) (L 0))) (N (N (L 22) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 18) (L 0)))))))) (N (N (N (N (N (N (N (L 11) (L 25)) (N (L 15) (L 0))) (N (N (L 16) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 21) (L 0))))) (N (N (N (N (L 16) (L 18)) (N (L 24) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 22) (L 0))) (N (N (L 17) (L 0)) (N (L 16) (L 0)))))) (N (N (N (N (N (L 14) (L 26)) (N (L 21) (L 0))) (N (N (L 15) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 14) (L 0))) (N (N (L 20) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 22) (L 0))) (N (N (L 21) (L 0)) (N (L 17) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 22) (L 0))) (N (N (L 23) (L 0)) (N (L 24) (L 0))))))) (N (N (N (N (N (N (L 13) (L 21)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 20) (L 0))) (N (N (L 21) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 12) (L 0)) (N (L 20) (L 0))) (N (N (L 18) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 26) (L 0)))))) (N (N (N (N (N (L 8) (L 24)) (N (L 22) (L 0))) (N (N (L 16) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 22) (L 0))) (N (N (L 22) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 19) (L 0)) (N (L 24) (L 0))) (N (N (L 17) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 20) (L 0))) (N (N (L 20) (L 0)) (N (L 21) (L 0))))))))))) (N (N (N (N (N (N (N (N (N (N (L 3) (L 22)) (N (L 22) (L 0))) (N (N (L 18) (L 0)) (N (L 15) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 17) (L 0))) (N (N (L 11) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 16) (L 18)) (N (L 22) (L 0))) (N (N (L 22) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 17) (L 0)))))) (N (N (N (N (N (L 14) (L 24)) (N (L 19) (L 0))) (N (N (L 14) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 17) (L 0))) (N (N (L 22) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 24) (L 0))) (N (N (L 18) (L 0)) (N (L 16) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 25) (L 0))))))) (N (N (N (N (N (N (L 11) (L 26)) (N (L 19) (L 0))) (N (N (L 20) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 24) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 10) (L 0)) (N (L 20) (L 0))) (N (N (L 13) (L 0)) (N (L 26) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 21) (L 0))) (N (N (L 16) (L 0)) (N (L 23) (L 0)))))) (N (N (N (N (N (L 13) (L 21)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 19) (L 0))) (N (N (L 12) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 21) (L 0))) (N (N (L 21) (L 0)) (N (L 20) (L 0)))))))) (N (N (N (N (N (N (N (L 8) (L 24)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 16) (L 0))) (N (N (L 22) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 11) (L 22)) (N (L 21) (L 0))) (N (N (L 23) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 25) (L 0))) (N (N (L 21) (L 0)) (N (L 25) (L 0)))))) (N (N (N (N (N (L 14) (L 25)) (N (L 17) (L 0))) (N (N (L 18) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 25) (L 0))) (N (N (L 21) (L 0)) (N (L 12) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 23) (L 0))) (N (N (L 22) (L 0)) (N (L 25) (L 0))))))) (N (N (N (N (N (N (L 10) (L 25)) (N (L 19) (L 0))) (N (N (L 20) (L 0)) (N (L 16) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 11) (L 0))) (N (N (L 19) (L 0)) (N (L 19) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 17) (L 0))) (N (N (L 22) (L 0)) (N (L 14) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 11) (L 0))) (N (N (L 23) (L 0)) (N (L 17) (L 0)))))) (N (N (N (N (N (L 16) (L 22)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 21) (L 0))) (N (N (L 16) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 8) (L 0)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0))))))))) (N (N (N (N (N (N (N (N (L 8) (L 25)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 23) (L 0))) (N (N (L 19) (L 0)) (N (L 19) (L 0))))) (N (N (N (N (L 17) (L 9)) (N (L 23) (L 0))) (N (N (L 20) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 23) (L 0))) (N (N (L 19) (L 0)) (N (L 19) (L 0)))))) (N (N (N (N (N (L 10) (L 19)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 19) (L 0))) (N (N (L 20) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 19) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 22) (L 0))))))) (N (N (N (N (N (N (L 12) (L 21)) (N (L 19) (L 0))) (N (N (L 18) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 14) (L 0))) (N (N (L 15) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 13) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 21) (L 0))) (N (N (L 20) (L 0)) (N (L 21) (L 0)))))) (N (N (N (N (N (L 16) (L 25)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 19) (L 0))) (N (N (L 14) (L 0)) (N (L 22) (L 0))))) (N (N (N (N (L 19) (L 0)) (N (L 20) (L 0))) (N (N (L 19) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 20) (L 0))) (N (N (L 21) (L 0)) (N (L 27) (L 0)))))))) (N (N (N (N (N (N (N (L 6) (L 21)) (N (L 19) (L 0))) (N (N (L 16) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 18) (L 0))) (N (N (L 21) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 16) (L 25)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 22) (L 0))) (N (N (L 22) (L 0)) (N (L 25) (L 0)))))) (N (N (N (N (N (L 14) (L 25)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 20) (L 0))) (N (N (L 22) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 14) (L 0)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 25) (L 0))) (N (N (L 23) (L 0)) (N (L 25) (L 0))))))) (N (N (N (N (N (N (L 14) (L 20)) (N (L 13) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 21) (L 0))) (N (N (L 23) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 23) (L 0))) (N (N (L 20) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 15) (L 0))) (N (N (L 21) (L 0)) (N (L 26) (L 0)))))) (N (N (N (N (N (L 14) (L 25)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 24) (L 0))) (N (N (L 15) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 11) (L 0)) (N (L 17) (L 0))) (N (N (L 17) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 13) (L 0)) (N (L 20) (L 0))) (N (N (L 22) (L 0)) (N (L 21) (L 0)))))))))) (N (N (N (N (N (N (N (N (N (L 6) (L 21)) (N (L 21) (L 0))) (N (N (L 20) (L 0)) (N (L 14) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 14) (L 0))))) (N (N (N (N (L 11) (L 24)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 25) (L 0))) (N (N (L 21) (L 0)) (N (L 25) (L 0)))))) (N (N (N (N (N (L 14) (L 18)) (N (L 19) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 17) (L 0))) (N (N (L 22) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 25) (L 0))) (N (N (L 19) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 21) (L 0))) (N (N (L 23) (L 0)) (N (L 23) (L 0))))))) (N (N (N (N (N (N (L 11) (L 24)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 26) (L 0))) (N (N (L 22) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 21) (L 0))) (N (N (L 17) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 21) (L 0))) (N (N (L 20) (L 0)) (N (L 18) (L 0)))))) (N (N (N (N (N (L 13) (L 21)) (N (L 19) (L 0))) (N (N (L 19) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 24) (L 0))) (N (N (L 22) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 16) (L 0))) (N (N (L 22) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 11) (L 0)) (N (L 21) (L 0))) (N (N (L 16) (L 0)) (N (L 15) (L 0)))))))) (N (N (N (N (N (N (N (L 11) (L 19)) (N (L 22) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 16) (L 0)) (N (L 23) (L 0))) (N (N (L 19) (L 0)) (N (L 18) (L 0))))) (N (N (N (N (L 13) (L 24)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 19) (L 0))) (N (N (L 16) (L 0)) (N (L 25) (L 0)))))) (N (N (N (N (N (L 14) (L 24)) (N (L 20) (L 0))) (N (N (L 22) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 9) (L 0)) (N (L 25) (L 0))) (N (N (L 18) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 17) (L 0)) (N (L 23) (L 0))) (N (N (L 16) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 24) (L 0))) (N (N (L 19) (L 0)) (N (L 21) (L 0))))))) (N (N (N (N (N (N (L 13) (L 21)) (N (L 22) (L 0))) (N (N (L 13) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 22) (L 0))) (N (N (L 19) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 22) (L 0))) (N (N (L 22) (L 0)) (N (L 21) (L 0)))))) (N (N (N (N (N (L 13) (L 21)) (N (L 19) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 11) (L 0)) (N (L 23) (L 0))) (N (N (L 21) (L 0)) (N (L 19) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 22) (L 0))) (N (N (L 22) (L 0)) (N (L 18) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 22) (L 0))) (N (N (L 22) (L 0)) (N (L 25) (L 0))))))))) (N (N (N (N (N (N (N (N (L 8) (L 24)) (N (L 23) (L 0))) (N (N (L 18) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 21) (L 0))) (N (N (L 17) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 16) (L 23)) (N (L 19) (L 0))) (N (N (L 21) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 22) (L 0))) (N (N (L 22) (L 0)) (N (L 22) (L 0)))))) (N (N (N (N (N (L 14) (L 25)) (N (L 22) (L 0))) (N (N (L 16) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 18) (L 0))) (N (N (L 16) (L 0)) (N (L 23) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 22) (L 0))) (N (N (L 23) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 25) (L 0))) (N (N (L 18) (L 0)) (N (L 19) (L 0))))))) (N (N (N (N (N (N (L 14) (L 24)) (N (L 18) (L 0))) (N (N (L 20) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 15) (L 0)) (N (L 21) (L 0))) (N (N (L 15) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 13) (L 0)) (N (L 19) (L 0))) (N (N (L 19) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 20) (L 0)) (N (L 19) (L 0))) (N (N (L 22) (L 0)) (N (L 23) (L 0)))))) (N (N (N (N (N (L 13) (L 21)) (N (L 21) (L 0))) (N (N (L 20) (L 0)) (N (L 19) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 24) (L 0))) (N (N (L 19) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 22) (L 0))) (N (N (L 14) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 19) (L 0))) (N (N (L 21) (L 0)) (N (L 18) (L 0)))))))) (N (N (N (N (N (N (N (L 11) (L 20)) (N (L 22) (L 0))) (N (N (L 18) (L 0)) (N (L 20) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 22) (L 0))) (N (N (L 21) (L 0)) (N (L 25) (L 0))))) (N (N (N (N (L 16) (L 25)) (N (L 16) (L 0))) (N (N (L 21) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 26) (L 0))) (N (N (L 18) (L 0)) (N (L 21) (L 0)))))) (N (N (N (N (N (L 13) (L 21)) (N (L 22) (L 0))) (N (N (L 18) (L 0)) (N (L 23) (L 0)))) (N (N (N (L 14) (L 0)) (N (L 16) (L 0))) (N (N (L 23) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 23) (L 0))) (N (N (L 16) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 22) (L 0))) (N (N (L 21) (L 0)) (N (L 24) (L 0))))))) (N (N (N (N (N (N (L 11) (L 25)) (N (L 21) (L 0))) (N (N (L 18) (L 0)) (N (L 22) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 21) (L 0))) (N (N (L 22) (L 0)) (N (L 24) (L 0))))) (N (N (N (N (L 16) (L 0)) (N (L 13) (L 0))) (N (N (L 18) (L 0)) (N (L 24) (L 0)))) (N (N (N (L 18) (L 0)) (N (L 19) (L 0))) (N (N (L 19) (L 0)) (N (L 24) (L 0)))))) (N (N (N (N (N (L 14) (L 21)) (N (L 21) (L 0))) (N (N (L 19) (L 0)) (N (L 25) (L 0)))) (N (N (N (L 19) (L 0)) (N (L 23) (L 0))) (N (N (L 22) (L 0)) (N (L 20) (L 0))))) (N (N (N (N (L 15) (L 0)) (N (L 22) (L 0))) (N (N (L 22) (L 0)) (N (L 21) (L 0)))) (N (N (N (L 17) (L 0)) (N (L 20) (L 0))) (N (N (L 22) (L 0)) (N (L 25) (L 0))))))))))))

/-- Pure structural trial-division finder (kernel-reducible, depth ≤ 48). -/
private def findDiv (k d : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 =>
    if d * d > k then k
    else if k % d = 0 then d
    else findDiv k (d + 1) fuel

private lemma findDiv_spec (k : ℕ) (hk : 2 ≤ k) :
    ∀ fuel d : ℕ, 2 ≤ d → (∀ t, 2 ≤ t → t < d → ¬ t ∣ k) →
      (d + fuel) * (d + fuel) > k →
      let p := findDiv k d fuel
      p.Prime ∧ p ∣ k ∧ (p = k ∨ p < k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd hno hbig
    dsimp only [findDiv]
    have hprime : k.Prime := by
      rw [Nat.prime_def_lt']
      refine ⟨hk, fun m hm2 hmlt hdvd => ?_⟩
      by_cases hmd : m < d
      · exact hno m hm2 hmd hdvd
      · have hq_dvd : k / m ∣ k := Nat.div_dvd_of_dvd hdvd
        have hq_ge2 : 2 ≤ k / m := by
          have : m * (k / m) = k := Nat.mul_div_cancel' hdvd
          nlinarith
        have hq_lt : k / m < d := by
          have : m * (k / m) = k := Nat.mul_div_cancel' hdvd
          nlinarith
        exact hno (k / m) hq_ge2 hq_lt hq_dvd
    exact ⟨hprime, dvd_refl k, Or.inl rfl⟩
  | succ fuel ih =>
    intro d hd hno hbig
    unfold findDiv
    by_cases hgt : d * d > k
    · rw [if_pos hgt]
      have hprime : k.Prime := by
        rw [Nat.prime_def_lt']
        refine ⟨hk, fun m hm2 hmlt hdvd => ?_⟩
        by_cases hmd : m < d
        · exact hno m hm2 hmd hdvd
        · have hq_dvd : k / m ∣ k := Nat.div_dvd_of_dvd hdvd
          have hq_ge2 : 2 ≤ k / m := by
            have : m * (k / m) = k := Nat.mul_div_cancel' hdvd
            nlinarith
          have hq_lt : k / m < d := by
            have : m * (k / m) = k := Nat.mul_div_cancel' hdvd
            nlinarith
          exact hno (k / m) hq_ge2 hq_lt hq_dvd
      exact ⟨hprime, dvd_refl k, Or.inl rfl⟩
    · rw [if_neg hgt]
      by_cases hmod : k % d = 0
      · rw [if_pos hmod]
        have hd_dvd : d ∣ k := Nat.dvd_of_mod_eq_zero hmod
        have hd_prime : d.Prime := by
          rw [Nat.prime_def_lt']
          exact ⟨hd, fun m hm2 hmlt hmd => hno m hm2 hmlt (dvd_trans hmd hd_dvd)⟩
        have hd_lt : d < k := by nlinarith
        exact ⟨hd_prime, hd_dvd, Or.inr hd_lt⟩
      · rw [if_neg hmod]
        have hnd : ¬ d ∣ k := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
        apply ih (d + 1) (by omega)
        · intro t ht2 htlt
          by_cases htd : t = d
          · subst htd; exact hnd
          · exact hno t ht2 (by omega)
        · have : d + 1 + fuel = d + (fuel + 1) := by omega
          rw [this]; exact hbig

/-- Extract maximal power of `p` dividing `n` with fuel `fuel` (depth ≤ 12 for `n < 2210`). -/
private def extractPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % p = 0 then
      let res := extractPow p fuel (n / p)
      (res.1 + 1, res.2)
    else (0, n)

private lemma extractPow_spec (p : ℕ) (hp : 2 ≤ p) :
    ∀ fuel n : ℕ, n < 2 ^ fuel → 1 ≤ n →
      let res := extractPow p fuel n
      p ^ res.1 * res.2 = n ∧ ¬ p ∣ res.2 ∧ (p ∣ n → 1 ≤ res.1) := by
  intro fuel
  induction fuel with
  | zero => intro n h1 h2; simp at h1; omega
  | succ fuel ih =>
    intro n hlt hn
    unfold extractPow
    by_cases hmod : n % p = 0
    · rw [if_pos hmod]
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hdiv_lt : n / p < 2 ^ fuel := by
        have hm : p * (n / p) = n := Nat.mul_div_cancel' hdvd
        rw [pow_succ] at hlt
        nlinarith
      have hrec := ih (n / p) hdiv_lt hdiv_pos
      dsimp only at hrec ⊢
      refine ⟨?_, hrec.2.1, fun _ => by omega⟩
      rw [pow_succ', mul_assoc, hrec.1, Nat.mul_div_cancel' hdvd]
    · rw [if_neg hmod]
      have hnd : ¬ p ∣ n := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
      refine ⟨by simp, hnd, fun h => absurd h hnd⟩

private def checkAt (k : ℕ) : Bool :=
  let v := fTbl.get k
  if v > 27 then false
  else if k < 2 then v == 0
  else if k == 2 then v == 2
  else
    let p := findDiv k 2 48
    if p == k then v == 1 + fTbl.get (k - 1)
    else
      let res := extractPow p 12 k
      let pe := p ^ res.1
      if res.2 == 1 then v == fTbl.get p + fTbl.get res.1
      else v == fTbl.get pe + fTbl.get res.2

/-- Balanced binary check of all `k < 2210` (recursion depth 12). -/
private def checkPow2 (start : ℕ) : ℕ → Bool
  | 0 => if start < 2210 then checkAt start else true
  | d + 1 => checkPow2 start d && checkPow2 (start + 2 ^ d) d

private lemma checkPow2_ok : checkPow2 0 12 = true := by decide

private lemma checkAt_of_checkPow2 :
    ∀ d start : ℕ, checkPow2 start d = true →
      ∀ k, start ≤ k → k < start + 2 ^ d → k < 2210 → checkAt k = true := by
  intro d
  induction d with
  | zero =>
    intro start h k hlo hhi hlt
    have hk : k = start := by simp at hhi; omega
    subst hk
    unfold checkPow2 at h
    rw [if_pos hlt] at h
    exact h
  | succ d ih =>
    intro start h k hlo hhi hlt
    unfold checkPow2 at h
    rw [Bool.and_eq_true] at h
    by_cases hleft : k < start + 2 ^ d
    · exact ih start h.1 k hlo hleft hlt
    · apply ih (start + 2 ^ d) h.2 k (by omega) _ hlt
      rw [pow_succ] at hhi
      omega

private lemma A365092_eq_fTbl_and_le :
    ∀ k < 2210, A365092 k = fTbl.get k ∧ fTbl.get k ≤ 27 := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hchk := checkAt_of_checkPow2 12 0 checkPow2_ok k (by omega) (by norm_num; omega) hk
    unfold checkAt at hchk
    dsimp only at hchk
    have hle27 : fTbl.get k ≤ 27 := by
      by_contra hgt
      have hgt' : fTbl.get k > 27 := by omega
      simp [hgt'] at hchk
    have hnotgt : ¬ fTbl.get k > 27 := by omega
    rw [if_neg hnotgt] at hchk
    refine ⟨?_, hle27⟩
    by_cases hk2 : k < 2
    · rw [if_pos hk2] at hchk
      have hv0 : fTbl.get k = 0 := by simpa using hchk
      rw [hv0]
      interval_cases k
      · exact A365092_zero
      · exact A365092_one
    · rw [if_neg hk2] at hchk
      by_cases hkeq2 : k = 2
      · subst hkeq2
        simp at hchk
        rw [hchk, A365092_prime (by norm_num)]
        rfl
      · have hkne2 : (k == 2) = false := by simp [hkeq2]
        rw [if_neg (by simp [hkne2])] at hchk
        have hfd := findDiv_spec k (by omega) 48 2 (by omega) (fun t h1 h2 => by omega) (by omega)
        dsimp only at hfd
        set p := findDiv k 2 48
        have hp_prime : p.Prime := hfd.1
        have hp_dvd : p ∣ k := hfd.2.1
        have hp2 : 2 ≤ p := hp_prime.two_le
        by_cases hpk : p = k
        · have hpkb : (p == k) = true := by simp [hpk]
          rw [if_pos hpkb] at hchk
          have hv : fTbl.get k = 1 + fTbl.get (k - 1) := by simpa using hchk
          have hk_prime : k.Prime := hpk ▸ hp_prime
          rw [hv, A365092_prime hk_prime, if_neg hkeq2, (ih (k - 1) (by omega) (by omega)).1]
        · have hpkb : (p == k) = false := by simp [hpk]
          rw [if_neg (by simp [hpkb])] at hchk
          have hp_lt : p < k := hfd.2.2.resolve_left hpk
          have hex := extractPow_spec p hp2 12 k (by norm_num; omega) (by omega)
          dsimp only at hex
          set res := extractPow p 12 k
          have he1 : 1 ≤ res.1 := hex.2.2 hp_dvd
          have hmul : p ^ res.1 * res.2 = k := hex.1
          have hnd : ¬ p ∣ res.2 := hex.2.1
          have hr_pos : 1 ≤ res.2 := by
            by_contra h0
            have : res.2 = 0 := by omega
            rw [this, mul_zero] at hmul
            omega
          by_cases hr1 : res.2 = 1
          · have hr1b : (res.2 == 1) = true := by simp [hr1]
            rw [if_pos hr1b] at hchk
            have hv : fTbl.get k = fTbl.get p + fTbl.get res.1 := by simpa using hchk
            rw [hr1, mul_one] at hmul
            have he_lt : res.1 < k := by
              have h1 : res.1 < 2 ^ res.1 := Nat.lt_two_pow_self
              have h2 : 2 ^ res.1 ≤ p ^ res.1 := Nat.pow_le_pow_left hp2 _
              omega
            rw [hv, ← hmul, A365092_prime_pow hp_prime he1,
              (ih p hp_lt (by omega)).1, (ih res.1 he_lt (by omega)).1]
          · have hr1b : (res.2 == 1) = false := by simp [hr1]
            rw [if_neg (by simp [hr1b])] at hchk
            have hv : fTbl.get k = fTbl.get (p ^ res.1) + fTbl.get res.2 := by simpa using hchk
            have hpe_ge2 : 2 ≤ p ^ res.1 := le_trans hp2 (Nat.le_self_pow (by omega) p)
            have hr_ge2 : 2 ≤ res.2 := by omega
            have hpe_lt : p ^ res.1 < k := by nlinarith
            have hr_lt : res.2 < k := by nlinarith
            have hcop : Nat.Coprime (p ^ res.1) res.2 :=
              (hp_prime.coprime_iff_not_dvd.mpr hnd).pow_left res.1
            rw [hv, ← hmul, A365092_mul_coprime (by omega) (by omega) hcop,
              (ih (p ^ res.1) hpe_lt (by omega)).1, (ih res.2 hr_lt (by omega)).1]

private theorem disprove_main : ¬ (type_of% @OMA.S_oeis_a365093.main) := by
  intro h
  have h14 : a 14 ≤ 47 := Nat.sInf_le ⟨by omega, A365092_47⟩
  have hne28 : {k : ℕ | 1 ≤ k ∧ A365092 k = 28}.Nonempty := ⟨2447, by omega, A365092_2447⟩
  have h28 : 2210 ≤ a 28 := by
    apply le_csInf hne28
    intro k hk
    by_contra hlt
    have hk_lt : k < 2210 := by omega
    have hbound := A365092_eq_fTbl_and_le k hk_lt
    have heq : A365092 k = 28 := hk.2
    omega
  have hconj := h 14 14 (by omega) (by omega)
  change a 28 ≤ a 14 * a 14 at hconj
  have hmul : a 14 * a 14 ≤ 47 * 47 := Nat.mul_le_mul h14 h14
  omega

end OMA.D_oeis_a365093

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365093.main) :=
  OMA.D_oeis_a365093.disprove_main
