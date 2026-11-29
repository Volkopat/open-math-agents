import OMAStatements.S_oeis_a227070
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

namespace OMA.P_oeis_a227070

open OMA.S_oeis_a227070

private lemma mem_automorphicSet_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k) :
    k ∈ automorphicSet n ↔ 10 ^ (Nat.log 10 k + 1) ∣ k ^ n - k := by
  have hk_lt : k < 10 ^ (Nat.log 10 k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 10) k
  have hk_le : k ≤ k ^ n := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ n := Nat.pow_le_pow_right hk hn
  constructor
  · intro ⟨_, hmod⟩
    have hmod_eq : k ^ n ≡ k [MOD 10 ^ (Nat.log 10 k + 1)] := by
      change k ^ n % _ = k % _
      rw [hmod, Nat.mod_eq_of_lt hk_lt]
    exact (Nat.modEq_iff_dvd' hk_le).mp hmod_eq.symm
  · intro hdvd
    refine ⟨hk, ?_⟩
    have hmod_eq : k ≡ k ^ n [MOD 10 ^ (Nat.log 10 k + 1)] := (Nat.modEq_iff_dvd' hk_le).mpr hdvd
    have hsym : k ^ n % 10 ^ (Nat.log 10 k + 1) = k % 10 ^ (Nat.log 10 k + 1) := hmod_eq.symm
    rw [hsym, Nat.mod_eq_of_lt hk_lt]

private lemma pow_sub_self_eq (k n : ℕ) (hn : 1 ≤ n) :
    k ^ n - k = k * (k ^ (n - 1) - 1) := by
  have h1 : k ^ n = k * k ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [h1, Nat.mul_sub_left_distrib, mul_one]

private lemma ten_pow_dvd_iff (d x : ℕ) :
    10 ^ d ∣ x ↔ 2 ^ d ∣ x ∧ 5 ^ d ∣ x := by
  have h10 : (10 : ℕ) ^ d = 2 ^ d * 5 ^ d := by
    rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
  have hcop : Nat.Coprime (2 ^ d) (5 ^ d) := (by decide : Nat.Coprime 2 5).pow d d
  rw [h10]
  constructor
  · intro h
    exact ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩
  · intro ⟨h2, h5⟩
    exact hcop.mul_dvd_of_dvd_of_dvd h2 h5

private lemma factor_two_five (q : ℕ) (hq : 1 ≤ q) :
    ∃ a b u : ℕ, q = 2 ^ a * 5 ^ b * u ∧ 1 ≤ u ∧ ¬ 2 ∣ u ∧ ¬ 5 ∣ u := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases h2 : 2 ∣ q
    · obtain ⟨q', rfl⟩ := h2
      have hq'1 : 1 ≤ q' := by omega
      have hq'lt : q' < 2 * q' := by omega
      obtain ⟨a, b, u, heq, hu1, hu2, hu5⟩ := ih q' hq'lt hq'1
      refine ⟨a + 1, b, u, ?_, hu1, hu2, hu5⟩
      rw [heq, pow_succ]
      ring
    · by_cases h5 : 5 ∣ q
      · obtain ⟨q', rfl⟩ := h5
        have hq'1 : 1 ≤ q' := by omega
        have hq'lt : q' < 5 * q' := by omega
        obtain ⟨a, b, u, heq, hu1, hu2, hu5⟩ := ih q' hq'lt hq'1
        refine ⟨a, b + 1, u, ?_, hu1, hu2, hu5⟩
        rw [heq, pow_succ]
        ring
      · exact ⟨0, 0, q, by ring, hq, h2, h5⟩

private lemma prime_pow_dvd_pow_sub_self_iff {p d k e u : ℕ}
    (hp : p.Prime) (_hd : 1 ≤ d) (hk : 1 ≤ k) (he : 1 ≤ e) (hu : 1 ≤ u)
    (hcop_u : Nat.Coprime u (Nat.totient (p ^ d))) :
    p ^ d ∣ k ^ (e * u + 1) - k ↔ p ^ d ∣ k ^ (e + 1) - k := by
  have hsub : ∀ m : ℕ, 1 ≤ m → k ^ (m + 1) - k = k * (k ^ m - 1) := by
    intro m _
    rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
  have heu : 1 ≤ e * u := Nat.mul_pos he hu
  rw [hsub (e * u) heu, hsub e he]
  by_cases hpk : p ∣ k
  · have hnot_dvd : ∀ m : ℕ, 1 ≤ m → Nat.Coprime (p ^ d) (k ^ m - 1) := by
      intro m hm
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have hpm : p ∣ k ^ m := dvd_trans hpk (dvd_pow_self k (by omega))
      have h1 : p ∣ k ^ m - (k ^ m - 1) := Nat.dvd_sub hpm hdvd
      have hpos : 1 ≤ k ^ m := Nat.one_le_pow m k hk
      rw [Nat.sub_sub_self hpos] at h1
      exact hp.not_dvd_one h1
    rw [(hnot_dvd (e * u) heu).dvd_mul_right, (hnot_dvd e he).dvd_mul_right]
  · have hcop_k : Nat.Coprime (p ^ d) k := (hp.coprime_iff_not_dvd.mpr hpk).pow_left d
    rw [hcop_k.dvd_mul_left, hcop_k.dvd_mul_left]
    have hiff_mod : ∀ m : ℕ, p ^ d ∣ k ^ m - 1 ↔ k ^ m ≡ 1 [MOD p ^ d] := by
      intro m
      have h1 : 1 ≤ k ^ m := Nat.one_le_pow m k hk
      rw [← Nat.modEq_iff_dvd' h1]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hiff_mod (e * u), hiff_mod e]
    constructor
    · intro h
      set φ := Nat.totient (p ^ d)
      by_cases hφ1 : φ ≤ 1
      · have hφ_pos : 0 < φ := Nat.totient_pos.mpr (pow_pos hp.pos d)
        have hφ_eq : φ = 1 := by omega
        have heuler : (k ^ e) ^ φ ≡ 1 [MOD p ^ d] :=
          Nat.ModEq.pow_totient (hcop_k.symm.pow_left e)
        rw [hφ_eq, pow_one] at heuler
        exact heuler
      · have htot_pos : 0 < Nat.totient φ := Nat.totient_pos.mpr (by omega)
        set v := u ^ (Nat.totient φ - 1)
        have huv_mod : u * v ≡ 1 [MOD φ] := by
          have huv_eq : u * v = u ^ Nat.totient φ := by
            simp only [v]
            conv_rhs => rw [show Nat.totient φ = (Nat.totient φ - 1) + 1 by omega, pow_succ']
          rw [huv_eq]
          exact Nat.ModEq.pow_totient hcop_u
        have hv : (u * v) % φ = 1 := by
          change (u * v) % φ = 1 % φ at huv_mod
          rw [huv_mod, Nat.mod_eq_of_lt (by omega)]
        have huv : u * v = 1 + φ * (u * v / φ) := by
          have hdiv := Nat.div_add_mod (u * v) φ
          rw [hv] at hdiv
          omega
        have h1 : (k ^ e) ^ (u * v) ≡ 1 [MOD p ^ d] := by
          rw [pow_mul]
          simpa [one_pow] using (show (k ^ e) ^ u ≡ 1 [MOD p ^ d] by rwa [← pow_mul]).pow v
        have heuler : (k ^ e) ^ φ ≡ 1 [MOD p ^ d] :=
          Nat.ModEq.pow_totient (hcop_k.symm.pow_left e)
        have h2 : (k ^ e) ^ (u * v) ≡ k ^ e [MOD p ^ d] := by
          rw [huv, pow_add, pow_one, pow_mul]
          have hp1 : ((k ^ e) ^ φ) ^ (u * v / φ) ≡ 1 [MOD p ^ d] := by
            simpa [one_pow] using heuler.pow (u * v / φ)
          simpa [mul_one] using Nat.ModEq.mul_left (k ^ e) hp1
        exact h2.symm.trans h1
    · intro h
      rw [pow_mul]
      simpa [one_pow] using h.pow u

private lemma automorphicSet_eq_two_five_part {r a b u : ℕ}
    (hr : r = 2 ^ a * 5 ^ b * u + 1) (hu1 : 1 ≤ u) (hu2 : ¬ 2 ∣ u) (hu5 : ¬ 5 ∣ u) :
    automorphicSet r = automorphicSet (2 ^ a * 5 ^ b + 1) := by
  ext k
  by_cases hk : 0 < k
  · rw [mem_automorphicSet_iff (by omega) hk, mem_automorphicSet_iff (by omega) hk]
    rw [ten_pow_dvd_iff, ten_pow_dvd_iff]
    set d := Nat.log 10 k + 1
    have hd : 1 ≤ d := by omega
    have he : 1 ≤ 2 ^ a * 5 ^ b := Nat.mul_pos (pow_pos (by decide) a) (pow_pos (by decide) b)
    have hcop2 : Nat.Coprime u (Nat.totient (2 ^ d)) := by
      rw [Nat.totient_prime_pow (by decide : Nat.Prime 2) hd]
      simp only [show 2 - 1 = 1 by decide, mul_one]
      exact ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hu2).symm.pow_right (d - 1)
    have hcop5 : Nat.Coprime u (Nat.totient (5 ^ d)) := by
      rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) hd]
      have hc5 : Nat.Coprime u (5 ^ (d - 1)) :=
        ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hu5).symm.pow_right (d - 1)
      have hc4 : Nat.Coprime u 4 := by
        have hc2 : Nat.Coprime u 2 := ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hu2).symm
        simpa [show (4 : ℕ) = 2 ^ 2 by decide] using hc2.pow_right 2
      exact hc5.mul_right hc4
    rw [hr]
    exact and_congr
      (prime_pow_dvd_pow_sub_self_iff (by decide : Nat.Prime 2) hd hk he hu1 hcop2)
      (prime_pow_dvd_pow_sub_self_iff (by decide : Nat.Prime 5) hd hk he hu1 hcop5)
  · simp [automorphicSet, hk]

private lemma two_adic_lift {k : ℕ} (hk : k % 8 = 3 ∨ k % 8 = 5) :
    ∀ j : ℕ, k ^ (2 ^ (j + 1)) % 2 ^ (j + 4) = 1 + 2 ^ (j + 3) := by
  intro j
  induction j with
  | zero =>
    have hmod : k % 16 ∈ ({3, 5, 11, 13} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hsq : k ^ 2 % 16 = (k % 16) ^ 2 % 16 := by
      rw [sq, sq, Nat.mul_mod]
    rw [show 2 ^ (0 + 1) = 2 by decide, show 2 ^ (0 + 4) = 16 by decide,
      show 1 + 2 ^ (0 + 3) = 9 by decide, hsq]
    rcases Finset.mem_insert.mp hmod with h | h
    · rw [h]; decide
    · rcases Finset.mem_insert.mp h with h | h
      · rw [h]; decide
      · rcases Finset.mem_insert.mp h with h | h
        · rw [h]; decide
        · rw [Finset.mem_singleton.mp h]; decide
  | succ j ih =>
    set y := k ^ (2 ^ (j + 1))
    set M := 2 ^ (j + 3)
    have h2M : 2 * M = 2 ^ (j + 4) := by simp only [M, pow_succ']
    have hy : y = 1 + M * (2 * (y / (2 * M)) + 1) := by
      have hdiv := Nat.div_add_mod y (2 * M)
      have hrem : y % (2 * M) = 1 + M := by rw [h2M]; exact ih
      rw [hrem] at hdiv
      calc y = 2 * M * (y / (2 * M)) + (1 + M) := hdiv.symm
        _ = 1 + M * (2 * (y / (2 * M)) + 1) := by ring
    set q := y / (2 * M)
    have hpow : k ^ (2 ^ (j + 2)) = y ^ 2 := by
      have h1 : y ^ 2 = k ^ (2 ^ (j + 1) * 2) := by simp only [y, ← pow_mul]
      rw [h1, ← pow_succ]
    rw [hpow, hy]
    have hexp : (1 + M * (2 * q + 1)) ^ 2 =
        1 + 2 * M + 4 * M * (q + (2 * q + 1) ^ 2 * 2 ^ (j + 1)) := by
      have hM : M = 4 * 2 ^ (j + 1) := by simp only [M, pow_succ']; ring
      calc (1 + M * (2 * q + 1)) ^ 2
          = 1 + 2 * M + 4 * M * q + M * M * (2 * q + 1) ^ 2 := by ring
        _ = 1 + 2 * M + 4 * M * q + 4 * M * ((2 * q + 1) ^ 2 * 2 ^ (j + 1)) := by
            conv_lhs => rhs; rw [hM]
            ring
        _ = 1 + 2 * M + 4 * M * (q + (2 * q + 1) ^ 2 * 2 ^ (j + 1)) := by ring
    have h4M : 4 * M = 2 ^ (j + 5) := by simp only [M, pow_succ']; ring
    rw [hexp, h4M, Nat.add_mul_mod_self_left, h2M]
    have hlt : 1 + 2 ^ (j + 4) < 2 ^ (j + 5) := by
      have hpos : 2 ≤ 2 ^ (j + 4) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ (j + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ']
      omega
    exact Nat.mod_eq_of_lt hlt

private lemma odd_pow_mod_two_pow {y r u : ℕ} (hr : 2 ≤ r)
    (hy : y % 2 ^ (r + 1) = 1 + 2 ^ r) (hu : u % 2 = 1) :
    y ^ u % 2 ^ (r + 1) = 1 + 2 ^ r := by
  have hy_sq : y ^ 2 ≡ 1 [MOD 2 ^ (r + 1)] := by
    have h1 : y ≡ 1 + 2 ^ r [MOD 2 ^ (r + 1)] := by
      change y % _ = (1 + 2 ^ r) % _
      rw [hy, Nat.mod_eq_of_lt (by
        have hpos : 2 ≤ 2 ^ r := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ']; omega)]
    have h2 : y ^ 2 ≡ (1 + 2 ^ r) ^ 2 [MOD 2 ^ (r + 1)] := h1.pow 2
    have h3 : (1 + 2 ^ r) ^ 2 = 1 + 2 ^ (r + 1) * (1 + 2 ^ (r - 1)) := by
      have h2r : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ']
      have hrr : 2 ^ r * 2 ^ r = 2 ^ (r + 1) * 2 ^ (r - 1) := by
        rw [← pow_add, ← pow_add, show r + r = r + 1 + (r - 1) by omega]
      calc (1 + 2 ^ r) ^ 2 = 1 + 2 * 2 ^ r + 2 ^ r * 2 ^ r := by ring
        _ = 1 + 2 ^ (r + 1) + 2 ^ (r + 1) * 2 ^ (r - 1) := by rw [h2r, hrr]
        _ = 1 + 2 ^ (r + 1) * (1 + 2 ^ (r - 1)) := by ring
    refine h2.trans ?_
    change (1 + 2 ^ r) ^ 2 % 2 ^ (r + 1) = 1 % 2 ^ (r + 1)
    rw [h3, Nat.add_mul_mod_self_left]
  have hu_eq : u = 2 * (u / 2) + 1 := by omega
  have hmod : y ^ u ≡ y [MOD 2 ^ (r + 1)] := by
    conv_lhs => rw [hu_eq, pow_add, pow_one, pow_mul]
    simpa [one_pow, one_mul] using (hy_sq.pow (u / 2)).mul_right y
  change y ^ u % 2 ^ (r + 1) = y % 2 ^ (r + 1) at hmod
  rw [hmod, hy]

private lemma odd_pow_mod_eight {k u : ℕ} (hk : k % 8 = 3 ∨ k % 8 = 5) (hu : u % 2 = 1) :
    k ^ u % 8 = k % 8 := by
  have hk2 : k ^ 2 ≡ 1 [MOD 8] := by
    change k ^ 2 % 8 = 1 % 8
    rw [sq, Nat.mul_mod]
    rcases hk with h | h <;> rw [h]
  have hu_eq : u = 2 * (u / 2) + 1 := by omega
  have hmod : k ^ u ≡ k [MOD 8] := by
    conv_lhs => rw [hu_eq, pow_add, pow_one, pow_mul]
    simpa [one_pow, one_mul] using (hk2.pow (u / 2)).mul_right k
  exact hmod

private lemma five_adic_pow_unit {y c j u : ℕ}
    (hy : y ≡ 1 + c * 5 ^ (j + 1) [MOD 5 ^ (j + 2)]) :
    y ^ u ≡ 1 + u * c * 5 ^ (j + 1) [MOD 5 ^ (j + 2)] := by
  induction u with
  | zero =>
    simp [Nat.ModEq]
  | succ u ih =>
    rw [pow_succ]
    refine (ih.mul hy).trans ?_
    have hexp : (1 + u * c * 5 ^ (j + 1)) * (1 + c * 5 ^ (j + 1)) =
        1 + (u + 1) * c * 5 ^ (j + 1) + 5 ^ (j + 2) * (u * c ^ 2 * 5 ^ j) := by
      have hp : 5 ^ (j + 1) * 5 ^ (j + 1) = 5 ^ (j + 2) * 5 ^ j := by
        rw [← pow_add, ← pow_add, show j + 1 + (j + 1) = j + 2 + j by omega]
      calc (1 + u * c * 5 ^ (j + 1)) * (1 + c * 5 ^ (j + 1))
          = 1 + (u + 1) * c * 5 ^ (j + 1) + u * c ^ 2 * (5 ^ (j + 1) * 5 ^ (j + 1)) := by ring
        _ = 1 + (u + 1) * c * 5 ^ (j + 1) + 5 ^ (j + 2) * (u * c ^ 2 * 5 ^ j) := by rw [hp]; ring
    change ((1 + u * c * 5 ^ (j + 1)) * (1 + c * 5 ^ (j + 1))) % 5 ^ (j + 2) =
      (1 + (u + 1) * c * 5 ^ (j + 1)) % 5 ^ (j + 2)
    rw [hexp, Nat.add_mul_mod_self_left]

private lemma five_adic_lift_clean {k : ℕ} (hk : k % 25 = 6) :
    ∀ j : ℕ, ∃ M : ℕ, ¬ 5 ∣ M ∧ k ^ (5 ^ j) = 1 + M * 5 ^ (j + 1) := by
  intro j
  induction j with
  | zero =>
    have hk_ge : 1 ≤ k := by omega
    have h5 : 5 ∣ k - 1 := by omega
    obtain ⟨M, hM⟩ := h5
    have hM5 : ¬ 5 ∣ M := by omega
    refine ⟨M, hM5, ?_⟩
    rw [pow_zero, pow_one, pow_one]
    omega
  | succ j ih =>
    obtain ⟨M, hM5, hy⟩ := ih
    set P := 5 ^ (j + 1)
    have hpow : k ^ (5 ^ (j + 1)) = (1 + M * P) ^ 5 := by
      rw [pow_succ, pow_mul, hy]
    have hP5 : 5 * P = 5 ^ (j + 2) := by simp only [P, pow_succ']
    have hexp : (1 + M * P) ^ 5 =
        1 + (M + 5 * (2 * M ^ 2 * 5 ^ j + 2 * M ^ 3 * 5 ^ (2 * j + 1) +
            M ^ 4 * 5 ^ (3 * j + 2) + M ^ 5 * 5 ^ (4 * j + 2))) * 5 ^ (j + 2) := by
      have h2 : 10 * P ^ 2 = 5 * (2 * 5 ^ j) * 5 ^ (j + 2) := by
        have hsum : 2 * (j + 1) = j + (j + 2) := by omega
        calc 10 * P ^ 2 = 5 * 2 * 5 ^ (2 * (j + 1)) := by simp only [P, ← pow_mul]; ring
          _ = 5 * 2 * (5 ^ j * 5 ^ (j + 2)) := by rw [hsum, pow_add]
          _ = 5 * (2 * 5 ^ j) * 5 ^ (j + 2) := by ring
      have h3 : 10 * P ^ 3 = 5 * (2 * 5 ^ (2 * j + 1)) * 5 ^ (j + 2) := by
        have hsum : 3 * (j + 1) = (2 * j + 1) + (j + 2) := by omega
        calc 10 * P ^ 3 = 5 * 2 * 5 ^ (3 * (j + 1)) := by simp only [P, ← pow_mul]; ring
          _ = 5 * 2 * (5 ^ (2 * j + 1) * 5 ^ (j + 2)) := by rw [hsum, pow_add]
          _ = 5 * (2 * 5 ^ (2 * j + 1)) * 5 ^ (j + 2) := by ring
      have h4 : 5 * P ^ 4 = 5 * 5 ^ (3 * j + 2) * 5 ^ (j + 2) := by
        have hsum : 4 * (j + 1) = (3 * j + 2) + (j + 2) := by omega
        calc 5 * P ^ 4 = 5 * 5 ^ (4 * (j + 1)) := by simp only [P, ← pow_mul]; ring
          _ = 5 * (5 ^ (3 * j + 2) * 5 ^ (j + 2)) := by rw [hsum, pow_add]
          _ = 5 * 5 ^ (3 * j + 2) * 5 ^ (j + 2) := by ring
      have h5 : P ^ 5 = 5 * 5 ^ (4 * j + 2) * 5 ^ (j + 2) := by
        have hsum : 5 * (j + 1) = 1 + (4 * j + 2) + (j + 2) := by omega
        calc P ^ 5 = 5 ^ (5 * (j + 1)) := by simp only [P, ← pow_mul]; ring
          _ = 5 ^ 1 * 5 ^ (4 * j + 2) * 5 ^ (j + 2) := by rw [hsum, pow_add, pow_add]
          _ = 5 * 5 ^ (4 * j + 2) * 5 ^ (j + 2) := by ring
      calc (1 + M * P) ^ 5
          = 1 + M * (5 * P) + M ^ 2 * (10 * P ^ 2) + M ^ 3 * (10 * P ^ 3) +
              M ^ 4 * (5 * P ^ 4) + M ^ 5 * P ^ 5 := by ring
        _ = 1 + M * 5 ^ (j + 2) + M ^ 2 * (5 * (2 * 5 ^ j) * 5 ^ (j + 2)) +
              M ^ 3 * (5 * (2 * 5 ^ (2 * j + 1)) * 5 ^ (j + 2)) +
              M ^ 4 * (5 * 5 ^ (3 * j + 2) * 5 ^ (j + 2)) +
              M ^ 5 * (5 * 5 ^ (4 * j + 2) * 5 ^ (j + 2)) := by
            rw [hP5, h2, h3, h4, h5]
        _ = 1 + (M + 5 * (2 * M ^ 2 * 5 ^ j + 2 * M ^ 3 * 5 ^ (2 * j + 1) +
            M ^ 4 * 5 ^ (3 * j + 2) + M ^ 5 * 5 ^ (4 * j + 2))) * 5 ^ (j + 2) := by ring
    refine ⟨M + 5 * (2 * M ^ 2 * 5 ^ j + 2 * M ^ 3 * 5 ^ (2 * j + 1) +
        M ^ 4 * 5 ^ (3 * j + 2) + M ^ 5 * 5 ^ (4 * j + 2)), ?_, ?_⟩
    · intro hdvd
      have h5t : 5 ∣ 5 * (2 * M ^ 2 * 5 ^ j + 2 * M ^ 3 * 5 ^ (2 * j + 1) +
          M ^ 4 * 5 ^ (3 * j + 2) + M ^ 5 * 5 ^ (4 * j + 2)) := dvd_mul_right _ _
      exact hM5 ((Nat.dvd_add_left h5t).mp hdvd)
    · rw [hpow, hexp]

private lemma not_dvd_pow_factor {p x e : ℕ} (hp : p.Prime) (hx : 1 ≤ x) (hndvd : ¬ p ^ e ∣ x) :
    ∃ j u : ℕ, x = p ^ j * u ∧ j < e ∧ ¬ p ∣ u := by
  induction x using Nat.strongRecOn generalizing e with
  | ind x ih =>
    by_cases hpx : p ∣ x
    · obtain ⟨x', rfl⟩ := hpx
      cases e with
      | zero => exact absurd (one_dvd _) hndvd
      | succ e' =>
        have hndvd' : ¬ p ^ e' ∣ x' := by
          intro h
          apply hndvd
          rw [pow_succ']
          exact mul_dvd_mul_left p h
        have hx'1 : 1 ≤ x' := by
          rcases Nat.eq_zero_or_pos x' with rfl | hpos
          · simp at hx
          · exact hpos
        have hx'lt : x' < p * x' := lt_mul_of_one_lt_left hx'1 hp.one_lt
        obtain ⟨j, u, heq, hj, hu⟩ := ih x' hx'lt hx'1 hndvd'
        refine ⟨j + 1, u, ?_, by omega, hu⟩
        rw [heq, pow_succ']
        ring
    · cases e with
      | zero => exact absurd (one_dvd _) hndvd
      | succ e' =>
        exact ⟨0, x, by simp, by omega, hpx⟩

private lemma automorphicSet_ne_of_lt {a b m : ℕ} (hm1 : 1 ≤ m) (hmlt : m < 2 ^ a * 5 ^ b + 1) :
    automorphicSet m ≠ automorphicSet (2 ^ a * 5 ^ b + 1) := by
  set n := 2 ^ a * 5 ^ b + 1
  have hn2 : 2 ≤ n := by
    have : 1 ≤ 2 ^ a * 5 ^ b := Nat.mul_pos (pow_pos (by decide) a) (pow_pos (by decide) b)
    omega
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    intro heq
    have h10_in : 10 ∈ automorphicSet 1 := by
      refine ⟨by decide, ?_⟩
      have hlog : Nat.log 10 10 = 1 :=
        (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).mpr ⟨by decide, by decide⟩
      rw [hlog]
      decide
    rw [heq] at h10_in
    have hlog : Nat.log 10 10 = 1 :=
      (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).mpr ⟨by decide, by decide⟩
    have h100 : 100 ∣ 10 ^ n := by
      rw [show (100 : ℕ) = 10 ^ 2 by decide]
      exact Nat.pow_dvd_pow 10 hn2
    have hmod0 : 10 ^ n % 100 = 0 := Nat.mod_eq_zero_of_dvd h100
    have h10m := h10_in.2
    rw [hlog, show 10 ^ (1 + 1) = 100 by decide, hmod0] at h10m
    omega
  · have hm2 : 2 ≤ m := by omega
    have hnot_both : ¬ (2 ^ a ∣ m - 1 ∧ 5 ^ b ∣ m - 1) := by
      intro ⟨h2, h5⟩
      have hcop : Nat.Coprime (2 ^ a) (5 ^ b) := (by decide : Nat.Coprime 2 5).pow a b
      have hdvd : 2 ^ a * 5 ^ b ∣ m - 1 := hcop.mul_dvd_of_dvd_of_dvd h2 h5
      have hle : 2 ^ a * 5 ^ b ≤ m - 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    by_cases h2dvd : 2 ^ a ∣ m - 1
    · -- Case ¬ 5 ^ b ∣ m - 1 (so b ≥ 1)
      have h5ndvd : ¬ 5 ^ b ∣ m - 1 := fun h5 => hnot_both ⟨h2dvd, h5⟩
      have hb1 : 1 ≤ b := by
        rcases Nat.eq_zero_or_pos b with rfl | hpos
        · exact absurd (one_dvd _) h5ndvd
        · exact hpos
      set d := b + 1
      have hd2 : 2 ≤ d := by omega
      set u := (6 * (2 ^ d) ^ 19) % 25
      have hcop25 : Nat.Coprime (2 ^ d) 25 := by
        simpa [show (25 : ℕ) = 5 ^ 2 by decide] using (by decide : Nat.Coprime 2 5).pow d 2
      have h2d_u : (2 ^ d * u) % 25 = 6 := by
        have htot : Nat.totient 25 = 20 := by decide
        have heuler : (2 ^ d) ^ 20 ≡ 1 [MOD 25] := by
          rw [← htot]; exact Nat.ModEq.pow_totient hcop25
        have h1 : 2 ^ d * u ≡ 2 ^ d * (6 * (2 ^ d) ^ 19) [MOD 25] :=
          Nat.ModEq.mul_left (2 ^ d) (Nat.mod_modEq _ 25)
        have h2 : 2 ^ d * (6 * (2 ^ d) ^ 19) = 6 * (2 ^ d) ^ 20 := by ring
        have h3 : 6 * (2 ^ d) ^ 20 ≡ 6 * 1 [MOD 25] := Nat.ModEq.mul_left 6 heuler
        exact (h1.trans (h2 ▸ h3))
      have hu_lt : u < 25 := Nat.mod_lt _ (by decide)
      have hu_pos : 1 ≤ u := by
        by_contra h0
        have hu0 : u = 0 := by omega
        rw [hu0, mul_zero] at h2d_u
        omega
      have h25_le_5d : 25 ≤ 5 ^ d := by
        calc 25 = 5 ^ 2 := by decide
          _ ≤ 5 ^ d := Nat.pow_le_pow_right (by decide) hd2
      set t := 5 ^ d - 25 + u
      set k := t * 2 ^ d
      have hk_ge : 10 ^ (d - 1) ≤ k := by
        by_cases hd_eq2 : d = 2
        · have hu14 : u = 14 := by
            simp only [u, hd_eq2]; decide
          simp only [k, t, hd_eq2, hu14]; decide
        · have hd3 : 3 ≤ d := by omega
          have h5dm1 : 25 ≤ 5 ^ (d - 1) := by
            calc 25 = 5 ^ 2 := by decide
              _ ≤ 5 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have ht_ge : 5 ^ (d - 1) ≤ t := by
            have h5d : 5 ^ d = 5 * 5 ^ (d - 1) := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
            omega
          calc 10 ^ (d - 1) = 5 ^ (d - 1) * 2 ^ (d - 1) := by rw [show (10 : ℕ) = 5 * 2 by decide, mul_pow]
            _ ≤ 5 ^ (d - 1) * 2 ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
            _ ≤ t * 2 ^ d := Nat.mul_le_mul_right _ ht_ge
      have hk_lt : k < 10 ^ d := by
        have ht_lt : t < 5 ^ d := by omega
        calc k = t * 2 ^ d := rfl
          _ < 5 ^ d * 2 ^ d := Nat.mul_lt_mul_of_pos_right ht_lt (pow_pos (by decide) d)
          _ = 10 ^ d := by rw [show (10 : ℕ) = 5 * 2 by decide, mul_pow]
      have hk_pos : 0 < k := lt_of_lt_of_le (pow_pos (by decide) _) hk_ge
      have hlog_k : Nat.log 10 k + 1 = d := by
        have hlog : Nat.log 10 k = d - 1 :=
          (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr
            ⟨hk_ge, by rwa [show d - 1 + 1 = d by omega]⟩
        omega
      have hk_mod25 : k % 25 = 6 := by
        have h25_dvd : 25 ∣ 5 ^ d - 25 := by
          have : 25 ∣ 5 ^ d := by
            rw [show (25 : ℕ) = 5 ^ 2 by decide]
            exact Nat.pow_dvd_pow 5 hd2
          exact Nat.dvd_sub this (dvd_refl 25)
        obtain ⟨q, hq⟩ := h25_dvd
        calc k % 25 = ((25 * q + u) * 2 ^ d) % 25 := by simp only [k, t, hq]
          _ = (u * 2 ^ d + 25 * (q * 2 ^ d)) % 25 := by ring_nf
          _ = (2 ^ d * u) % 25 := by rw [Nat.add_mul_mod_self_left, mul_comm]
          _ = 6 := h2d_u
      -- k ∈ automorphicSet n
      have hk_sub_n : k ^ n - k = k * (k ^ (n - 1) - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hk_in_n : k ∈ automorphicSet n := by
        rw [mem_automorphicSet_iff (by omega) hk_pos, hlog_k, ten_pow_dvd_iff]
        constructor
        · rw [hk_sub_n]
          exact dvd_trans (dvd_mul_left (2 ^ d) t) (dvd_mul_right k _)
        · rw [hk_sub_n]
          apply dvd_mul_of_dvd_right
          obtain ⟨M, _, hlift⟩ := five_adic_lift_clean hk_mod25 b
          have h5b_mod : k ^ (5 ^ b) ≡ 1 [MOD 5 ^ d] := by
            rw [hlift, show b + 1 = d by rfl]
            change (1 + M * 5 ^ d) % 5 ^ d = 1 % 5 ^ d
            rw [mul_comm M, Nat.add_mul_mod_self_left]
          have hnm : n - 1 = 5 ^ b * 2 ^ a := by
            show 2 ^ a * 5 ^ b + 1 - 1 = 5 ^ b * 2 ^ a
            rw [Nat.add_sub_cancel, mul_comm]
          have hpow_mod : k ^ (n - 1) ≡ 1 [MOD 5 ^ d] := by
            rw [hnm, pow_mul]
            simpa [one_pow] using h5b_mod.pow (2 ^ a)
          have h1le : 1 ≤ k ^ (n - 1) := Nat.one_le_pow _ _ hk_pos
          exact (Nat.modEq_iff_dvd' h1le).mp hpow_mod.symm
      -- k ∉ automorphicSet m
      have hk_not_m : k ∉ automorphicSet m := by
        intro hmem
        rw [mem_automorphicSet_iff (by omega) hk_pos, hlog_k, ten_pow_dvd_iff] at hmem
        have h5_dvd : 5 ^ d ∣ k ^ m - k := hmem.2
        have hk_sub_m : k ^ m - k = k * (k ^ (m - 1) - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hk_sub_m] at h5_dvd
        have hcop_5k : Nat.Coprime (5 ^ d) k := by
          apply Nat.Coprime.pow_left
          rw [(by decide : Nat.Prime 5).coprime_iff_not_dvd]
          intro h5k
          have : k % 5 = 0 := Nat.mod_eq_zero_of_dvd h5k
          omega
        have h5_sub : 5 ^ d ∣ k ^ (m - 1) - 1 := hcop_5k.dvd_of_dvd_mul_left h5_dvd
        obtain ⟨j, u', hm_eq, hjb, hu'5⟩ := not_dvd_pow_factor (by decide : Nat.Prime 5) (by omega) h5ndvd
        obtain ⟨M, hM5, hlift⟩ := five_adic_lift_clean hk_mod25 j
        have hmod_j : k ^ (m - 1) ≡ 1 + u' * M * 5 ^ (j + 1) [MOD 5 ^ (j + 2)] := by
          rw [hm_eq, pow_mul]
          exact five_adic_pow_unit (by rw [hlift])
        have h5_j2 : 5 ^ (j + 2) ∣ k ^ (m - 1) - 1 :=
          dvd_trans (Nat.pow_dvd_pow 5 (by omega : j + 2 ≤ d)) h5_sub
        have hmod_1 : k ^ (m - 1) ≡ 1 [MOD 5 ^ (j + 2)] :=
          ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hk_pos)).mpr h5_j2).symm
        have hcomb : 1 + u' * M * 5 ^ (j + 1) ≡ 1 [MOD 5 ^ (j + 2)] := hmod_j.symm.trans hmod_1
        have hdvd_prod : 5 ^ (j + 2) ∣ u' * M * 5 ^ (j + 1) := by
          have h := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + u' * M * 5 ^ (j + 1))).mp hcomb.symm
          simpa using h
        have h5_dvd_prod : 5 ∣ u' * M := by
          rw [pow_succ] at hdvd_prod
          have hpos : 0 < 5 ^ (j + 1) := pow_pos (by decide) _
          have hd : 5 ^ (j + 1) * 5 ∣ 5 ^ (j + 1) * (u' * M) := by
            rwa [mul_comm (5 ^ (j + 1)) (u' * M)]
          exact (mul_dvd_mul_iff_left (by omega)).mp hd
        rcases (by decide : Nat.Prime 5).dvd_mul.mp h5_dvd_prod with h | h
        · exact hu'5 h
        · exact hM5 h
      intro heq
      rw [heq] at hk_not_m
      exact hk_not_m hk_in_n
    · -- Case ¬ 2 ^ a ∣ m - 1 (so a ≥ 1)
      have ha1 : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · exact absurd (one_dvd _) h2dvd
        · exact hpos
      by_cases ha_eq1 : a = 1
      · -- Witness k = 4
        have h4_in : 4 ∈ automorphicSet n := by
          refine ⟨by decide, ?_⟩
          have hlog : Nat.log 10 4 = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by decide))
          rw [hlog, show 10 ^ (0 + 1) = 10 by decide]
          have h2n : 2 ∣ n - 1 := by
            simp only [n, ha_eq1]; exact ⟨5 ^ b, by omega⟩
          obtain ⟨q, hq⟩ := h2n
          have hn_eq : n = 2 * q + 1 := by omega
          rw [hn_eq, pow_add, pow_one, pow_mul]
          have h16 : (4 ^ 2) ^ q ≡ 6 ^ q [MOD 10] := (by decide : 4 ^ 2 ≡ 6 [MOD 10]).pow q
          have h6q : ∀ r : ℕ, (6 ^ r * 4) % 10 = 4 := by
            intro r; induction r with
            | zero => decide
            | succ r ih => rw [pow_succ, mul_right_comm, Nat.mul_mod, ih]
          have hmod : (4 ^ 2) ^ q * 4 ≡ 6 ^ q * 4 [MOD 10] := h16.mul_right 4
          change ((4 ^ 2) ^ q * 4) % 10 = (6 ^ q * 4) % 10 at hmod
          rw [hmod, h6q q]
        have h4_not : 4 ∉ automorphicSet m := by
          intro hmem
          have hlog : Nat.log 10 4 = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by decide))
          have hmod := hmem.2
          rw [hlog, show 10 ^ (0 + 1) = 10 by decide] at hmod
          have hm_even : m % 2 = 0 := by
            rw [ha_eq1, pow_one] at h2dvd; omega
          have h4e : ∀ r : ℕ, 1 ≤ r → 4 ^ (2 * r) % 10 = 6 := by
            intro r hr
            induction r with
            | zero => omega
            | succ r ih =>
              cases r with
              | zero => decide
              | succ r' =>
                rw [show 2 * (r' + 1 + 1) = 2 * (r' + 1) + 2 by omega, pow_add, Nat.mul_mod, ih (by omega)]
                decide
          have h6 : 4 ^ m % 10 = 6 := by
            rw [show m = 2 * (m / 2) by omega]
            exact h4e (m / 2) (by omega)
          omega
        intro heq; rw [heq] at h4_not; exact h4_not h4_in
      · by_cases ha_eq2 : a = 2
        · -- Witness k = 2
          have h2_in : 2 ∈ automorphicSet n := by
            refine ⟨by decide, ?_⟩
            have hlog : Nat.log 10 2 = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by decide))
            rw [hlog, show 10 ^ (0 + 1) = 10 by decide]
            have h4n : 4 ∣ n - 1 := by
              simp only [n, ha_eq2]; exact ⟨5 ^ b, by omega⟩
            obtain ⟨q, hq⟩ := h4n
            have hn_eq : n = 4 * q + 1 := by omega
            rw [hn_eq, pow_add, pow_one, pow_mul]
            have h16 : (2 ^ 4) ^ q ≡ 6 ^ q [MOD 10] := (by decide : 2 ^ 4 ≡ 6 [MOD 10]).pow q
            have h6q : ∀ r : ℕ, (6 ^ r * 2) % 10 = 2 := by
              intro r; induction r with
              | zero => decide
              | succ r ih => rw [pow_succ, mul_right_comm, Nat.mul_mod, ih]
            have hmod : (2 ^ 4) ^ q * 2 ≡ 6 ^ q * 2 [MOD 10] := h16.mul_right 2
            change ((2 ^ 4) ^ q * 2) % 10 = (6 ^ q * 2) % 10 at hmod
            rw [hmod, h6q q]
          have h2_not : 2 ∉ automorphicSet m := by
            intro hmem
            have hlog : Nat.log 10 2 = 0 := Nat.log_eq_zero_iff.mpr (Or.inl (by decide))
            have hmod := hmem.2
            rw [hlog, show 10 ^ (0 + 1) = 10 by decide] at hmod
            have hcyc : ∀ r : ℕ, 1 ≤ r → 2 ^ (r + 4) % 10 = 2 ^ r % 10 := by
              intro r hr
              rw [pow_add, Nat.mul_mod]
              have h4 : 2 ^ 4 % 10 = 6 := by decide
              rw [h4]
              have hrem : 2 ^ r % 10 ∈ ({2, 4, 8, 6} : Finset ℕ) := by
                induction r with
                | zero => omega
                | succ r ih =>
                  cases r with
                  | zero => decide
                  | succ r' =>
                    rw [pow_succ, Nat.mul_mod]
                    have hmem' := ih (by omega)
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem' ⊢
                    rcases hmem' with h | h | h | h <;> rw [h] <;> decide
              simp only [Finset.mem_insert, Finset.mem_singleton] at hrem
              rcases hrem with h | h | h | h <;> rw [h]
            have hred : ∀ q r : ℕ, 1 ≤ r → 2 ^ (4 * q + r) % 10 = 2 ^ r % 10 := by
              intro q r hr
              induction q with
              | zero => simp
              | succ q ih =>
                rw [show 4 * (q + 1) + r = (4 * q + r) + 4 by omega, hcyc _ (by omega), ih]
            have hm_rem : m = 4 * ((m - 1) / 4) + ((m - 1) % 4 + 1) := by omega
            rw [hm_rem, hred _ _ (by omega)] at hmod
            have hne0 : (m - 1) % 4 ≠ 0 := by
              rw [ha_eq2, show (2 : ℕ) ^ 2 = 4 by decide] at h2dvd
              exact fun h0 => h2dvd (Nat.dvd_of_mod_eq_zero h0)
            have hcases : (m - 1) % 4 = 1 ∨ (m - 1) % 4 = 2 ∨ (m - 1) % 4 = 3 := by omega
            rcases hcases with h | h | h <;> rw [h] at hmod <;> omega
          intro heq; rw [heq] at h2_not; exact h2_not h2_in
        · -- Case a ≥ 3: witness d = a + 2, k = t * 5 ^ d
          have ha3 : 3 ≤ a := by omega
          set d := a + 2
          have hd5 : 5 ≤ d := by omega
          set t := if d % 2 = 0 then 2 ^ d - 3 else 2 ^ d - 1
          set k := t * 5 ^ d
          have h2d_ge : 32 ≤ 2 ^ d := by
            calc 32 = 2 ^ 5 := by decide
              _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd5
          have hk_ge : 10 ^ (d - 1) ≤ k := by
            have ht_ge : 2 ^ d - 3 ≤ t := by simp only [t]; split_ifs <;> omega
            have h10t : 2 ^ d ≤ 10 * t := by omega
            have hle : 10 ^ (d - 1) * 10 ≤ k * 10 := calc
              10 ^ (d - 1) * 10 = 10 ^ d := by
                conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
              _ = 2 ^ d * 5 ^ d := by rw [← mul_pow]; norm_num
              _ ≤ (10 * t) * 5 ^ d := Nat.mul_le_mul_right _ h10t
              _ = k * 10 := by simp only [k]; ring
            omega
          have hk_lt : k < 10 ^ d := by
            have ht_lt : t < 2 ^ d := by simp only [t]; split_ifs <;> omega
            calc k = t * 5 ^ d := rfl
              _ < 2 ^ d * 5 ^ d := Nat.mul_lt_mul_of_pos_right ht_lt (pow_pos (by decide) d)
              _ = 10 ^ d := by rw [show (10 : ℕ) = 2 * 5 by decide, mul_pow]
          have hk_pos : 0 < k := lt_of_lt_of_le (pow_pos (by decide) _) hk_ge
          have hlog_k : Nat.log 10 k + 1 = d := by
            have hlog : Nat.log 10 k = d - 1 :=
              (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr
                ⟨hk_ge, by rwa [show d - 1 + 1 = d by omega]⟩
            omega
          have h5d_mod8 : (d % 2 = 0 → 5 ^ d % 8 = 1) ∧ (d % 2 = 1 → 5 ^ d % 8 = 5) := by
            have heven : ∀ r : ℕ, 5 ^ (2 * r) % 8 = 1 := by
              intro r; induction r with
              | zero => decide
              | succ r ih =>
                rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, Nat.mul_mod, ih]; decide
            constructor
            · intro h; rw [show d = 2 * (d / 2) by omega]; exact heven (d / 2)
            · intro h
              rw [show d = 2 * (d / 2) + 1 by omega, pow_add, pow_one, Nat.mul_mod, heven (d / 2)]
          have h2d_mod8 : 2 ^ d % 8 = 0 := by
            apply Nat.mod_eq_zero_of_dvd
            rw [show (8 : ℕ) = 2 ^ 3 by decide]
            exact Nat.pow_dvd_pow 2 (by omega)
          have hk_mod8 : k % 8 = 3 ∨ k % 8 = 5 := by
            simp only [k]
            rw [Nat.mul_mod]
            by_cases hde : d % 2 = 0
            · right
              have ht5 : t % 8 = 5 := by simp only [t, if_pos hde]; omega
              rw [ht5, h5d_mod8.1 hde]
            · left
              have hdo : d % 2 = 1 := by omega
              have ht7 : t % 8 = 7 := by simp only [t, if_neg hde]; omega
              rw [ht7, h5d_mod8.2 hdo]
          -- k ∈ automorphicSet n
          have hk_sub_n : k ^ n - k = k * (k ^ (n - 1) - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
            rw [Nat.mul_sub_left_distrib, mul_one]
          have hk_in_n : k ∈ automorphicSet n := by
            rw [mem_automorphicSet_iff (by omega) hk_pos, hlog_k, ten_pow_dvd_iff]
            constructor
            · rw [hk_sub_n]
              apply dvd_mul_of_dvd_right
              have hlift := two_adic_lift hk_mod8 (a - 2)
              have ha_eq : a - 2 + 1 = a - 1 := by omega
              have hd_eq : a - 2 + 4 = d := by omega
              have h3_eq : a - 2 + 3 = d - 1 := by omega
              rw [ha_eq, hd_eq, h3_eq] at hlift
              have hsq : k ^ (2 ^ a) ≡ 1 [MOD 2 ^ d] := by
                have h2a : 2 ^ a = 2 ^ (a - 1) * 2 := by
                  conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
                rw [h2a, pow_mul]
                have h1 : k ^ (2 ^ (a - 1)) ≡ 1 + 2 ^ (d - 1) [MOD 2 ^ d] := by
                  change _ % 2 ^ d = (1 + 2 ^ (d - 1)) % 2 ^ d
                  rw [hlift, Nat.mod_eq_of_lt (by
                    have hpos : 2 ≤ 2 ^ (d - 1) := by
                      calc 2 = 2 ^ 1 := by decide
                        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
                    omega)]
                refine (h1.pow 2).trans ?_
                have hexp : (1 + 2 ^ (d - 1)) ^ 2 = 1 + 2 ^ d * (1 + 2 ^ (d - 2)) := by
                  have h1d : 2 * 2 ^ (d - 1) = 2 ^ d := by
                    conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
                  have h2d : 2 ^ (d - 1) * 2 ^ (d - 1) = 2 ^ d * 2 ^ (d - 2) := by
                    rw [← pow_add, ← pow_add, show d - 1 + (d - 1) = d + (d - 2) by omega]
                  calc (1 + 2 ^ (d - 1)) ^ 2
                      = 1 + 2 * 2 ^ (d - 1) + 2 ^ (d - 1) * 2 ^ (d - 1) := by ring
                    _ = 1 + 2 ^ d + 2 ^ d * 2 ^ (d - 2) := by rw [h1d, h2d]
                    _ = 1 + 2 ^ d * (1 + 2 ^ (d - 2)) := by ring
                change (1 + 2 ^ (d - 1)) ^ 2 % 2 ^ d = 1 % 2 ^ d
                rw [hexp, Nat.add_mul_mod_self_left]
              have hnm : n - 1 = 2 ^ a * 5 ^ b := by simp only [n]; omega
              have hpow_mod : k ^ (n - 1) ≡ 1 [MOD 2 ^ d] := by
                rw [hnm, pow_mul]
                simpa [one_pow] using hsq.pow (5 ^ b)
              exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hk_pos)).mp hpow_mod.symm
            · rw [hk_sub_n]
              exact dvd_trans (dvd_mul_left (5 ^ d) t) (dvd_mul_right k _)
          -- k ∉ automorphicSet m
          have hk_not_m : k ∉ automorphicSet m := by
            intro hmem
            rw [mem_automorphicSet_iff (by omega) hk_pos, hlog_k, ten_pow_dvd_iff] at hmem
            have h2_dvd : 2 ^ d ∣ k ^ m - k := hmem.1
            have hk_sub_m : k ^ m - k = k * (k ^ (m - 1) - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              rw [Nat.mul_sub_left_distrib, mul_one]
            rw [hk_sub_m] at h2_dvd
            have hcop_2k : Nat.Coprime (2 ^ d) k := by
              apply Nat.Coprime.pow_left
              rw [(by decide : Nat.Prime 2).coprime_iff_not_dvd]
              intro h2k
              have : k % 2 = 0 := Nat.mod_eq_zero_of_dvd h2k
              omega
            have h2_sub : 2 ^ d ∣ k ^ (m - 1) - 1 := hcop_2k.dvd_of_dvd_mul_left h2_dvd
            obtain ⟨j, u', hm_eq, hja, hu'2⟩ := not_dvd_pow_factor (by decide : Nat.Prime 2) (by omega) h2dvd
            have hu'odd : u' % 2 = 1 := by omega
            cases j with
            | zero =>
              have h8_dvd : 8 ∣ k ^ (m - 1) - 1 :=
                dvd_trans (by rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 (by omega)) h2_sub
              have hmod1 : k ^ (m - 1) % 8 = 1 :=
                ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hk_pos)).mpr h8_dvd).symm
              rw [hm_eq, pow_zero, one_mul, odd_pow_mod_eight hk_mod8 hu'odd] at hmod1
              omega
            | succ j' =>
              have hlift := two_adic_lift hk_mod8 j'
              have hodd_pow : k ^ (m - 1) % 2 ^ (j' + 4) = 1 + 2 ^ (j' + 3) := by
                rw [hm_eq, pow_mul]
                exact odd_pow_mod_two_pow (by omega : 2 ≤ j' + 3) hlift hu'odd
              have hj4_dvd : 2 ^ (j' + 4) ∣ k ^ (m - 1) - 1 :=
                dvd_trans (Nat.pow_dvd_pow 2 (by omega : j' + 4 ≤ d)) h2_sub
              have hmod1 : k ^ (m - 1) % 2 ^ (j' + 4) = 1 := by
                have h := ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hk_pos)).mpr hj4_dvd).symm
                change k ^ (m - 1) % 2 ^ (j' + 4) = 1 % 2 ^ (j' + 4) at h
                have h1lt : 1 < 2 ^ (j' + 4) :=
                  lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
                rw [Nat.mod_eq_of_lt h1lt] at h
                exact h
              have hpos : 0 < 2 ^ (j' + 3) := pow_pos (by decide) _
              omega
          intro heq; rw [heq] at hk_not_m; exact hk_not_m hk_in_n

private lemma isA227070_iff (n : ℕ) :
    IsA227070 n ↔ n = 1 ∨ (2 ≤ n ∧ IsA003592 (n - 1)) := by
  constructor
  · intro ⟨hn1, hmin⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    · right
      refine ⟨by omega, ?_⟩
      obtain ⟨a, b, u, hfac, hu1, hu2, hu5⟩ := factor_two_five (n - 1) (by omega)
      by_cases hu_eq1 : u = 1
      · exact ⟨a, b, by rw [hfac, hu_eq1, mul_one]⟩
      · exfalso
        set m := 2 ^ a * 5 ^ b + 1
        have hm1 : 1 ≤ m := by omega
        have hmlt : m < n := by
          have hpos : 1 ≤ 2 ^ a * 5 ^ b := Nat.mul_pos (pow_pos (by decide) a) (pow_pos (by decide) b)
          have h2u : 2 ≤ u := by omega
          have : 2 ^ a * 5 ^ b * 2 ≤ 2 ^ a * 5 ^ b * u := Nat.mul_le_mul_left _ h2u
          omega
        have heq := automorphicSet_eq_two_five_part (r := n) (a := a) (b := b) (u := u) (by omega) hu1 hu2 hu5
        exact hmin m hm1 hmlt heq.symm
  · intro h
    rcases h with rfl | ⟨hn2, a, b, hfac⟩
    · exact ⟨le_refl 1, fun m hm1 hmlt => by omega⟩
    · refine ⟨by omega, fun m hm1 hmlt => ?_⟩
      have hn_eq : n = 2 ^ a * 5 ^ b + 1 := by omega
      rw [hn_eq] at hmlt ⊢
      exact automorphicSet_ne_of_lt hm1 hmlt

private lemma infinite_isA003592 : {m : ℕ | IsA003592 m}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun i => 2 ^ i) ?_ ?_
  · intro i j hij
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hij
  · intro i
    exact ⟨i, 0, by simp⟩

private lemma infinite_isA227070 : {n : ℕ | IsA227070 n}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun i => 2 ^ i + 1) ?_ ?_
  · intro i j hij
    simp only at hij
    exact Nat.pow_right_injective (le_refl 2) (show 2 ^ i = 2 ^ j by omega)
  · intro i
    show IsA227070 (2 ^ i + 1)
    rw [isA227070_iff]
    right
    refine ⟨by have : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide); omega, i, 0, by simp⟩

private lemma nth_eq_of_strictMono_range {P : ℕ → Prop} (hinf : {n | P n}.Infinite)
    (f : ℕ → ℕ) (hmono : StrictMono f) (hrange : ∀ n, P n ↔ ∃ k, f k = n) :
    ∀ k, Nat.nth P k = f k := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hfk_mem : P (f k) := (hrange (f k)).mpr ⟨k, rfl⟩
    have hnth_mem : P (Nat.nth P k) := Nat.nth_mem_of_infinite hinf k
    obtain ⟨j, hj⟩ := (hrange (Nat.nth P k)).mp hnth_mem
    have hle : f k ≤ Nat.nth P k := by
      by_contra hlt
      have hjk : j < k := by
        by_contra hge
        have : f k ≤ f j := hmono.monotone (by omega)
        omega
      have hprev := ih j hjk
      have hlt_nth : Nat.nth P j < Nat.nth P k := Nat.nth_strictMono hinf hjk
      omega
    have hge : Nat.nth P k ≤ f k := by
      by_contra hlt
      have hkj : k < j := by
        by_contra hle'
        have : f j ≤ f k := hmono.monotone (by omega)
        omega
      have hcount : Nat.count P (f k) = k := by
        have hmem_k : Nat.nth P (Nat.count P (f k)) = f k := Nat.nth_count hfk_mem
        by_contra hne
        rcases lt_or_gt_of_ne hne with hc_lt | hc_gt
        · have hprev := ih (Nat.count P (f k)) hc_lt
          rw [hmem_k] at hprev
          exact absurd (hmono.injective hprev.symm) (by omega)
        · have hlt' : Nat.nth P k < Nat.nth P (Nat.count P (f k)) := Nat.nth_strictMono hinf hc_gt
          rw [hmem_k] at hlt'
          omega
      have hlt' := Nat.nth_count hfk_mem
      rw [hcount] at hlt'
      omega
    omega

private theorem prove_main : type_of% @OMA.S_oeis_a227070.main := by
  classical
  intro n hn
  let f : ℕ → ℕ := fun k =>
    match k with
    | 0 => 1
    | k + 1 => Nat.nth IsA003592 k + 1
  have h0_pos : 1 ≤ Nat.nth IsA003592 0 := by
    obtain ⟨a, b, hab⟩ := Nat.nth_mem_of_infinite infinite_isA003592 0
    change Nat.nth IsA003592 0 = 2 ^ a * 5 ^ b at hab
    have hpos : 1 ≤ 2 ^ a * 5 ^ b := Nat.mul_pos (pow_pos (by decide) a) (pow_pos (by decide) b)
    omega
  have hf_mono : StrictMono f := by
    intro i j hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [f]
        have hle : Nat.nth IsA003592 0 ≤ Nat.nth IsA003592 j' :=
          (Nat.nth_strictMono infinite_isA003592).monotone (Nat.zero_le j')
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [f]
        have hlt : Nat.nth IsA003592 i' < Nat.nth IsA003592 j' := Nat.nth_strictMono infinite_isA003592 (show i' < j' by omega)
        omega
  have hf_range : ∀ m, IsA227070 m ↔ ∃ k, f k = m := by
    intro m
    rw [isA227070_iff]
    constructor
    · intro hm
      rcases hm with rfl | ⟨hm2, h3592⟩
      · exact ⟨0, rfl⟩
      · refine ⟨Nat.count IsA003592 (m - 1) + 1, ?_⟩
        simp only [f, Nat.nth_count h3592]
        omega
    · intro ⟨k, hk⟩
      cases k with
      | zero => exact Or.inl hk.symm
      | succ k' =>
        right
        simp only [f] at hk
        have hmem : IsA003592 (Nat.nth IsA003592 k') :=
          Nat.nth_mem_of_infinite infinite_isA003592 k'
        obtain ⟨a, b, hab⟩ := hmem
        have hpos : 1 ≤ 2 ^ a * 5 ^ b := Nat.mul_pos (pow_pos (by decide) a) (pow_pos (by decide) b)
        refine ⟨by omega, ?_⟩
        rw [show m - 1 = Nat.nth IsA003592 k' by omega]
        exact ⟨a, b, hab⟩
  have hnth := nth_eq_of_strictMono_range infinite_isA227070 f hf_mono hf_range
  unfold A227070 A003592
  rw [show n + 1 - 1 = (n - 1) + 1 by omega, hnth ((n - 1) + 1)]

end OMA.P_oeis_a227070

theorem OMA.solution : type_of% @OMA.S_oeis_a227070.main :=
  OMA.P_oeis_a227070.prove_main
