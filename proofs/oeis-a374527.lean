import OMAStatements.S_oeis_a374527
import Mathlib.Tactic

namespace OMA.P_oeis_a374527

open OMA.S_oeis_a374527

/-- Binary popcount (number of `1`-bits in the binary representation of `n`). -/
private def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

private lemma popcount_zero : popcount 0 = 0 := by simp [popcount]

private lemma popcount_two_mul (n : ℕ) : popcount (2 * n) = popcount n := by
  cases n with
  | zero => rfl
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
    conv_lhs => unfold popcount
    simp [show (2 * m + 1 + 1) % 2 = 0 by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega]

private lemma popcount_two_mul_add_one (n : ℕ) : popcount (2 * n + 1) = 1 + popcount n := by
  conv_lhs => unfold popcount
  simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]

private lemma popcount_four_mul_add_one (n : ℕ) : popcount (4 * n + 1) = 1 + popcount n := by
  rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega, popcount_two_mul_add_one, popcount_two_mul]

private lemma popcount_four_mul_add_three (n : ℕ) : popcount (4 * n + 3) = 2 + popcount n := by
  rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega, popcount_two_mul_add_one,
    popcount_two_mul_add_one]
  omega

private lemma popcount_pow_two (a : ℕ) : popcount (2 ^ a) = 1 := by
  induction a with
  | zero => rw [pow_zero]; unfold popcount; simp [popcount_zero]
  | succ a ih => rw [pow_succ', popcount_two_mul, ih]

private lemma popcount_add_pow_two_le (n a : ℕ) : popcount (n + 2 ^ a) ≤ popcount n + 1 := by
  induction a generalizing n with
  | zero =>
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [pow_zero, show m + m = 2 * m by omega, popcount_two_mul_add_one, popcount_two_mul]
        omega
      · rw [pow_zero, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, popcount_two_mul,
          popcount_two_mul_add_one]
        have := ih m (by omega)
        rw [pow_zero] at this
        omega
  | succ a ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [pow_succ', show m + m + 2 * 2 ^ a = 2 * (m + 2 ^ a) by omega, popcount_two_mul,
        show m + m = 2 * m by omega, popcount_two_mul]
      exact ih m
    · rw [pow_succ', show 2 * m + 1 + 2 * 2 ^ a = 2 * (m + 2 ^ a) + 1 by omega,
        popcount_two_mul_add_one, popcount_two_mul_add_one]
      have := ih m
      omega

private lemma popcount_pow_two_add_pow_two_le (a b : ℕ) : popcount (2 ^ a + 2 ^ b) ≤ 2 := by
  have h := popcount_add_pow_two_le (2 ^ a) b
  rw [popcount_pow_two] at h
  exact h

/-- `xSeq k = (4^k - 1) / 3`. -/
private def xSeq : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 * xSeq k + 1

private lemma three_mul_xSeq (k : ℕ) : 3 * xSeq k + 1 = 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xSeq, pow_succ']
    omega

private lemma xSeq_eq_div (k : ℕ) : xSeq k = (4 ^ k - 1) / 3 := by
  have h := three_mul_xSeq k
  omega

private lemma xSeq_odd {k : ℕ} (hk : 1 ≤ k) : Odd (xSeq k) := by
  cases k with
  | zero => omega
  | succ m => exact ⟨2 * xSeq m, by simp [xSeq]; ring⟩

private lemma popcount_xSeq (k : ℕ) : popcount (xSeq k) = k := by
  induction k with
  | zero => simp [xSeq, popcount]
  | succ k ih =>
    simp only [xSeq, popcount_four_mul_add_one, ih]
    omega

/-- Key popcount lower bound: adding any single power of `2` to `xSeq k` never drops its
popcount below `k`, because `xSeq k` has no adjacent `1`-bits! -/
private lemma le_popcount_xSeq_add_pow_two (k a : ℕ) : k ≤ popcount (xSeq k + 2 ^ a) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    simp only [xSeq]
    cases a with
    | zero =>
      rw [pow_zero, show 4 * xSeq k + 1 + 1 = 2 * (2 * xSeq k + 1) by omega,
        popcount_two_mul, popcount_two_mul_add_one, popcount_xSeq]
      omega
    | succ a' =>
      cases a' with
      | zero =>
        rw [pow_one, show 4 * xSeq k + 1 + 2 = 4 * xSeq k + 3 by omega,
          popcount_four_mul_add_three, popcount_xSeq]
        omega
      | succ a'' =>
        rw [show 2 ^ (a'' + 2) = 4 * 2 ^ a'' by rw [pow_succ, pow_succ]; ring,
          show 4 * xSeq k + 1 + 4 * 2 ^ a'' = 4 * (xSeq k + 2 ^ a'') + 1 by omega,
          popcount_four_mul_add_one]
        have := ih a''
        omega

/-- Uniqueness of representation as a sum of two powers of `2`. -/
private lemma pow_two_sum_unique_le {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have h1 : a = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hac | hca
    · -- 2^a + 2^b = 2^c + 2^d with a < c ≤ d
      have hdvd_rhs : 2 ^ (a + 1) ∣ 2 ^ c + 2 ^ d :=
        dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega))
      rw [← heq] at hdvd_rhs
      rcases eq_or_lt_of_le hab with rfl | hab_lt
      · -- a = b: 2^(a+1) = 2^c + 2^d, so 2^c < 2^(a+1) impossible since a + 1 ≤ c!
        have hc_ge : 2 ^ (a + 1) ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hd_pos : 0 < 2 ^ d := by positivity
        rw [pow_succ'] at hc_ge
        omega
      · -- a < b: 2^(a+1) ∣ 2^b, so 2^(a+1) ∣ 2^a, contradiction!
        have hdvd_b : 2 ^ (a + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
        have hdvd_a : 2 ^ (a + 1) ∣ 2 ^ a := (Nat.dvd_add_left hdvd_b).mp hdvd_rhs
        have hle := Nat.le_of_dvd (by positivity) hdvd_a
        rw [pow_succ'] at hle
        have hpos : 0 < 2 ^ a := by positivity
        omega
    · have hdvd_lhs : 2 ^ (c + 1) ∣ 2 ^ a + 2 ^ b :=
        dvd_add (Nat.pow_dvd_pow 2 (by omega)) (Nat.pow_dvd_pow 2 (by omega))
      rw [heq] at hdvd_lhs
      rcases eq_or_lt_of_le hcd with rfl | hcd_lt
      · have ha_ge : 2 ^ (c + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hb_pos : 0 < 2 ^ b := by positivity
        rw [pow_succ'] at ha_ge
        omega
      · have hdvd_d : 2 ^ (c + 1) ∣ 2 ^ d := Nat.pow_dvd_pow 2 (by omega)
        have hdvd_c : 2 ^ (c + 1) ∣ 2 ^ c := (Nat.dvd_add_left hdvd_d).mp hdvd_lhs
        have hle := Nat.le_of_dvd (by positivity) hdvd_c
        rw [pow_succ'] at hle
        have hpos : 0 < 2 ^ c := by positivity
        omega
  subst h1
  have hbd : 2 ^ b = 2 ^ d := by omega
  exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 2) hbd⟩

private lemma pow_two_sum_unique {a b c d : ℕ} (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) :
    (2 ^ a = 2 ^ c ∧ 2 ^ b = 2 ^ d) ∨ (2 ^ a = 2 ^ d ∧ 2 ^ b = 2 ^ c) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · obtain ⟨rfl, rfl⟩ := pow_two_sum_unique_le hab hcd heq; exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := pow_two_sum_unique_le hab hdc (by omega); exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := pow_two_sum_unique_le hba hcd (by omega); exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := pow_two_sum_unique_le hba hdc (by omega); exact Or.inl ⟨rfl, rfl⟩

private lemma collatzStep_pow_two_succ (m : ℕ) : collatzStep (2 ^ (m + 1)) = 2 ^ m := by
  unfold collatzStep
  rw [pow_succ', if_pos (by omega), Nat.mul_div_cancel_left _ (by norm_num)]

private lemma collatzStep_iterate_pow_two (m j : ℕ) (hj : j ≤ m) :
    collatzStep^[j] (2 ^ m) = 2 ^ (m - j) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases m with
    | zero => omega
    | succ m' =>
      rw [collatzStep_pow_two_succ, ih m' (by omega), Nat.succ_sub_succ]

private lemma collatzStep_iterate_xSeq {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * k + 1) :
    collatzStep^[j] (xSeq k) = 2 ^ (2 * k + 1 - j) := by
  rcases Nat.exists_eq_add_of_le hj1 with ⟨r, rfl⟩
  rw [show 1 + r = r + 1 by omega, Function.iterate_succ_apply]
  have hstep1 : collatzStep (xSeq k) = 2 ^ (2 * k) := by
    obtain ⟨m, hm⟩ := xSeq_odd hk
    unfold collatzStep
    rw [if_neg (by omega), three_mul_xSeq, show (4 : ℕ) ^ k = 2 ^ (2 * k) by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]]
  rw [hstep1, collatzStep_iterate_pow_two (2 * k) r (by omega), show 2 * k + 1 - (r + 1) = 2 * k - r by omega]

private theorem prove_main : type_of% @OMA.S_oeis_a374527.main := by
  intro k hk hk2
  rw [← xSeq_eq_div k]
  refine ⟨xSeq_odd hk, ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨0, rfl, fun j hj => by omega, ?_⟩
    intro a ha b hb c hc d hd _
    rcases ha with ⟨ja, hja, rfl⟩
    rcases hb with ⟨jb, hjb, rfl⟩
    rcases hc with ⟨jc, hjc, rfl⟩
    rcases hd with ⟨jd, hjd, rfl⟩
    have hja0 : ja = 0 := by omega
    have hjb0 : jb = 0 := by omega
    have hjc0 : jc = 0 := by omega
    have hjd0 : jd = 0 := by omega
    subst hja0 hjb0 hjc0 hjd0
    exact Or.inl ⟨rfl, rfl⟩
  · have hk3 : 3 ≤ k := by omega
    refine ⟨2 * k + 1, ?_, ?_, ?_⟩
    · rw [collatzStep_iterate_xSeq hk (by omega) le_rfl, Nat.sub_self, pow_zero]
    · intro j hj
      cases j with
      | zero =>
        simp only [Function.iterate_zero, id_eq]
        have h4 : 4 ^ 3 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
        have h3 := three_mul_xSeq k
        omega
      | succ j' =>
        rw [collatzStep_iterate_xSeq hk (by omega) (by omega)]
        have hpos : 1 ≤ 2 * k + 1 - (j' + 1) := by omega
        have h2 : 2 ≤ 2 ^ (2 * k + 1 - (j' + 1)) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 * k + 1 - (j' + 1)) := Nat.pow_le_pow_right (by norm_num) hpos
        omega
    · -- Show IsSidonSet of trajectory
      have hmem : ∀ z, (∃ j ≤ 2 * k + 1, collatzStep^[j] (xSeq k) = z) →
          z = xSeq k ∨ ∃ r : ℕ, z = 2 ^ r := by
        rintro z ⟨j, hj, rfl⟩
        cases j with
        | zero => exact Or.inl rfl
        | succ j' => exact Or.inr ⟨2 * k + 1 - (j' + 1), collatzStep_iterate_xSeq hk (by omega) hj⟩
      have h_no_x_eq_pow : ∀ r : ℕ, xSeq k ≠ 2 ^ r := by
        intro r h
        have hp := congrArg popcount h
        rw [popcount_xSeq, popcount_pow_two] at hp
        omega
      have h_no_2x_eq_pows : ∀ r s : ℕ, xSeq k + xSeq k ≠ 2 ^ r + 2 ^ s := by
        intro r s h
        have hp := congrArg popcount h
        rw [← two_mul, popcount_two_mul, popcount_xSeq] at hp
        have hle := popcount_pow_two_add_pow_two_le r s
        omega
      have h_no_xp_eq_pows : ∀ a r s : ℕ, xSeq k + 2 ^ a ≠ 2 ^ r + 2 ^ s := by
        intro a r s h
        have hp := congrArg popcount h
        have hge := le_popcount_xSeq_add_pow_two k a
        have hle := popcount_pow_two_add_pow_two_le r s
        omega
      intro a ha b hb c hc d hd heq
      rcases hmem a ha with rfl | ⟨ra, rfl⟩ <;>
      rcases hmem b hb with rfl | ⟨rb, rfl⟩ <;>
      rcases hmem c hc with rfl | ⟨rc, rfl⟩ <;>
      rcases hmem d hd with rfl | ⟨rd, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd (by omega : xSeq k = 2 ^ rd) (h_no_x_eq_pow rd)
      · exact absurd (by omega : xSeq k = 2 ^ rc) (h_no_x_eq_pow rc)
      · exact absurd heq (h_no_2x_eq_pows rc rd)
      · exact absurd (by omega : xSeq k = 2 ^ rb) (h_no_x_eq_pow rb)
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
      · exact absurd heq (h_no_xp_eq_pows rb rc rd)
      · exact absurd (by omega : xSeq k = 2 ^ ra) (h_no_x_eq_pow ra)
      · exact Or.inr ⟨by omega, rfl⟩
      · exact Or.inl ⟨by omega, rfl⟩
      · exact absurd (by omega : xSeq k + 2 ^ ra = 2 ^ rc + 2 ^ rd) (h_no_xp_eq_pows ra rc rd)
      · exact absurd heq.symm (h_no_2x_eq_pows ra rb)
      · exact absurd (by omega : xSeq k + 2 ^ rd = 2 ^ ra + 2 ^ rb) (h_no_xp_eq_pows rd ra rb)
      · exact absurd (by omega : xSeq k + 2 ^ rc = 2 ^ ra + 2 ^ rb) (h_no_xp_eq_pows rc ra rb)
      · exact pow_two_sum_unique heq

end OMA.P_oeis_a374527

theorem OMA.solution : type_of% @OMA.S_oeis_a374527.main :=
  OMA.P_oeis_a374527.prove_main
