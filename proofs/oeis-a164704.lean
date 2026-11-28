import OMAStatements.S_oeis_a164704
import Mathlib.Tactic

namespace OMA.P_oeis_a164704

open OMA.S_oeis_a164704

private lemma ten_pow_mod_nine (m : ℕ) : 10 ^ m % 9 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, ih]

private lemma prove_main :
    ∀ n : ℕ, IsKaprekar n → n % 9 = 0 ∨ n % 9 = 1 := by
  intro n ⟨_, ⟨m, q, r, _, _, hqr, hsq⟩, _⟩
  have h1 : (q * 10 ^ m) % 9 = q % 9 := by
    rw [Nat.mul_mod, ten_pow_mod_nine m, mul_one, Nat.mod_mod]
  have hmod : n ^ 2 % 9 = n % 9 := by
    rw [hsq, hqr, Nat.add_mod, h1, ← Nat.add_mod]
  have hsqmod : (n % 9) ^ 2 % 9 = n % 9 := by
    rw [sq, ← Nat.mul_mod, ← sq]
    exact hmod
  have hlt : n % 9 < 9 := Nat.mod_lt n (by decide)
  set d := n % 9
  have hcases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h
  · left; exact h
  · right; exact h
  · rw [h] at hsqmod; norm_num at hsqmod
  · rw [h] at hsqmod; norm_num at hsqmod
  · rw [h] at hsqmod; norm_num at hsqmod
  · rw [h] at hsqmod; norm_num at hsqmod
  · rw [h] at hsqmod; norm_num at hsqmod
  · rw [h] at hsqmod; norm_num at hsqmod
  · rw [h] at hsqmod; norm_num at hsqmod

end OMA.P_oeis_a164704

theorem OMA.solution : type_of% @OMA.S_oeis_a164704.main :=
  OMA.P_oeis_a164704.prove_main
