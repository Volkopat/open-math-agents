import OMAStatements.S_oeis_a080978
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

namespace OMA.P_oeis_a080978

open OMA.S_oeis_a080978

/-- Binary weight `wt(n) = (Nat.digits 2 n).sum` satisfies `wt(2m) = wt(m)` and `wt(2m+1) = wt(m)+1`. -/
private lemma digits2_sum_zero : (Nat.digits 2 0).sum = 0 := by simp

private lemma digits2_sum_even (m : ℕ) (hm : 0 < m) :
    (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := by
  have h := Nat.digits_add 2 (by decide : 1 < 2) 0 m (by decide : 0 < 2) (Or.inr hm.ne')
  simpa using congrArg List.sum h

private lemma digits2_sum_odd (m : ℕ) :
    (Nat.digits 2 (2 * m + 1)).sum = (Nat.digits 2 m).sum + 1 := by
  have h := Nat.digits_add 2 (by decide : 1 < 2) 1 m (by decide : 1 < 2) (Or.inl (by decide))
  rw [show 1 + 2 * m = 2 * m + 1 by omega] at h
  rw [h, List.sum_cons]; omega

/-- For every `k : ℕ`, `wt(k) ≤ k` and `k! = 2^(k - wt(k)) * u` for some odd `u`. -/
private lemma factorial_two_decomp (k : ℕ) :
    (Nat.digits 2 k).sum ≤ k ∧ ∃ u : ℕ, Odd u ∧ k.factorial = 2 ^ (k - (Nat.digits 2 k).sum) * u := by
  induction k with
  | zero =>
    exact ⟨by simp, 1, ⟨0, rfl⟩, by simp⟩
  | succ k ih =>
    rcases ih with ⟨hle, u, hu, hfac⟩
    -- Write k + 1 = 2^t * v with Odd v, and show wt(k) + 1 = wt(k + 1) + t
    have hcarry : ∀ m : ℕ, 1 ≤ m →
        ∃ t v : ℕ, Odd v ∧ m = 2 ^ t * v ∧ (Nat.digits 2 (m - 1)).sum + 1 = (Nat.digits 2 m).sum + t := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ihm =>
        intro hm1
        rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · have hq : 1 ≤ q := by omega
          have hlt : q < q + q := by omega
          rcases ihm q hlt hq with ⟨t, v, hv, hqv, hwt⟩
          refine ⟨t + 1, v, hv, by rw [hqv]; ring, ?_⟩
          have h1 : q + q = 2 * q := by omega
          have h2 : 2 * q - 1 = 2 * (q - 1) + 1 := by omega
          rw [h1, h2, digits2_sum_even q hq, digits2_sum_odd (q - 1)]
          omega
        · refine ⟨0, 2 * q + 1, ⟨q, rfl⟩, by ring, ?_⟩
          have h2 : 2 * q + 1 - 1 = 2 * q := by omega
          rw [h2, digits2_sum_odd q]
          cases q with
          | zero => simp
          | succ q' => rw [digits2_sum_even (q' + 1) (by omega), add_zero]
    rcases hcarry (k + 1) (by omega) with ⟨t, v, hv, hk1, hwt⟩
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub] at hwt
    have hle' : (Nat.digits 2 (k + 1)).sum ≤ k + 1 := by omega
    refine ⟨hle', v * u, hv.mul hu, ?_⟩
    rw [Nat.factorial_succ, hfac]
    have hexp : t + (k - (Nat.digits 2 k).sum) = k + 1 - (Nat.digits 2 (k + 1)).sum := by omega
    calc (k + 1) * (2 ^ (k - (Nat.digits 2 k).sum) * u)
        = (2 ^ t * v) * (2 ^ (k - (Nat.digits 2 k).sum) * u) := by rw [hk1]
      _ = (2 ^ t * 2 ^ (k - (Nat.digits 2 k).sum)) * (v * u) := by ring
      _ = 2 ^ (t + (k - (Nat.digits 2 k).sum)) * (v * u) := by rw [← pow_add]
      _ = 2 ^ (k + 1 - (Nat.digits 2 (k + 1)).sum) * (v * u) := by rw [hexp]

private lemma rat_den_eq_of_coprime (m d : ℕ) (hd : d ≠ 0) (hcop : Nat.Coprime m d) :
    ((m : ℚ) / (d : ℚ)).den = d := by
  set q : ℚ := (m : ℚ) / (d : ℚ)
  have hq : (q.num : ℚ) / (q.den : ℚ) = (m : ℚ) / (d : ℚ) := Rat.num_div_den q
  have hcross_q : (q.num : ℚ) * (d : ℚ) = (m : ℚ) * (q.den : ℚ) := by
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    field_simp at hq
    linarith
  have hcross_z : q.num * (d : ℤ) = (m : ℤ) * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hnum_nonneg : 0 ≤ q.num := by
    have hq_nn : 0 ≤ q := div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg d)
    exact Rat.num_nonneg.mpr hq_nn
  have hcross_n : q.num.natAbs * d = m * q.den := by
    zify
    rw [abs_of_nonneg hnum_nonneg]
    exact hcross_z
  have hdvd1 : q.den ∣ d := by
    have h1 : q.den ∣ q.num.natAbs * d := ⟨m, by linarith⟩
    exact (q.reduced.symm).dvd_of_dvd_mul_left h1
  have hdvd2 : d ∣ q.den := by
    have h1 : d ∣ m * q.den := ⟨q.num.natAbs, by linarith⟩
    exact hcop.symm.dvd_of_dvd_mul_left h1
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma a131136_succ (k : ℕ) :
    a131136 (k + 1) = 2 * 2 ^ (Nat.digits 2 k).sum := by
  unfold a131136
  rw [if_neg (Nat.succ_ne_zero k), show k + 1 - 1 = k by omega]
  rcases factorial_two_decomp k with ⟨hle, u, hu, hfac⟩
  set w := (Nat.digits 2 k).sum
  have hpow_ge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have hq : ((k.factorial : ℚ) * (1 - (2 : ℚ)⁻¹ ^ (k + 1))) =
      (((u * (2 ^ (k + 1) - 1) : ℕ) : ℚ) / ((2 ^ (w + 1) : ℕ) : ℚ)) := by
    rw [hfac]
    have hsub : ((2 ^ (k + 1) - 1 : ℕ) : ℚ) = (2 : ℚ) ^ (k + 1) - 1 := by
      rw [Nat.cast_sub hpow_ge]; push_cast; rfl
    have hexp : (2 : ℚ) ^ (k + 1) = (2 : ℚ) ^ (k - w) * (2 : ℚ) ^ (w + 1) := by
      rw [← pow_add]; congr 1; omega
    push_cast
    rw [hsub, inv_pow, hexp]
    have h2a : (2 : ℚ) ^ (k - w) ≠ 0 := by positivity
    have h2b : (2 : ℚ) ^ (w + 1) ≠ 0 := by positivity
    field_simp
  rw [hq]
  have hodd_prod : Odd (u * (2 ^ (k + 1) - 1)) := by
    refine hu.mul ?_
    have hev : Even (2 ^ (k + 1)) := ⟨2 ^ k, by ring⟩
    rcases hev with ⟨t, ht⟩
    have ht1 : 1 ≤ t := by omega
    exact ⟨t - 1, by omega⟩
  have hcop : Nat.Coprime (u * (2 ^ (k + 1) - 1)) (2 ^ (w + 1)) := by
    exact (Nat.coprime_two_right.mpr hodd_prod).pow_right (w + 1)
  rw [rat_den_eq_of_coprime _ _ (by positivity) hcop]
  ring

private lemma prove_main :
    ∀ n : ℕ, a080978 n = ∑ k ∈ Finset.range (n + 1), a131136 k := by
  intro n
  unfold a080978 a006046
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have h0 : a131136 0 = 1 := by unfold a131136; simp
  rw [h0]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact (a131136_succ k).symm

end OMA.P_oeis_a080978

theorem OMA.solution : type_of% @OMA.S_oeis_a080978.main :=
  OMA.P_oeis_a080978.prove_main
