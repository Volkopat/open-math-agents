import OMAStatements.S_mo_83962

open OMA.S_mo_83962

lemma P_neg {K : Type} [Field K] (q : K) (n : ℕ) : P q n (-1) = 0 := by
  cases n <;> simp [P]

lemma ballot_succ (n j : ℕ) : ballot (n + 1) (j + 1) = ballot n (j + 1) + ballot n j := by
  rcases j with _ | j
  · simp [ballot]
  · simp only [ballot, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Nat.choose_succ_succ]
    push_cast
    ring

lemma asum_succ {K : Type} [CommRing K] (q : K) (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 2), (ballot (n + 1) j : K) * q ^ j =
      ∑ j ∈ Finset.range (k + 2), (ballot n j : K) * q ^ j +
        q * ∑ j ∈ Finset.range (k + 1), (ballot n j : K) * q ^ j := by
  rw [Finset.sum_range_succ' (fun j => (ballot (n + 1) j : K) * q ^ j) (k + 1),
    Finset.sum_range_succ' (fun j => (ballot n j : K) * q ^ j) (k + 1)]
  have h0 : ballot (n + 1) 0 = ballot n 0 := by simp [ballot]
  have e : ∑ j ∈ Finset.range (k + 1), (ballot n j : K) * q ^ (j + 1) =
      ∑ j ∈ Finset.range (k + 1), q * ((ballot n j : K) * q ^ j) :=
    Finset.sum_congr rfl (fun j _ => by ring)
  simp only [ballot_succ, h0, pow_zero, mul_one, Int.cast_add, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [e]
  ring

lemma ballot_mid (k : ℕ) : ballot (2 * k + 1) (k + 1) = 0 := by
  simp only [ballot, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  have : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
    congr 1
    omega
  rw [this]
  ring

lemma asum_mid {K : Type} [CommRing K] (q : K) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 2), (ballot (2 * k + 2) j : K) * q ^ j =
      (1 + q) * ∑ j ∈ Finset.range (k + 1), (ballot (2 * k + 1) j : K) * q ^ j := by
  have h : ∑ j ∈ Finset.range (k + 2), (ballot (2 * k + 2) j : K) * q ^ j =
      ∑ j ∈ Finset.range (k + 2), (ballot (2 * k + 1) j : K) * q ^ j +
        q * ∑ j ∈ Finset.range (k + 1), (ballot (2 * k + 1) j : K) * q ^ j :=
    asum_succ q (2 * k + 1) k
  rw [h, Finset.sum_range_succ _ (k + 1), ballot_mid]
  simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_83962.main := by
  intro K _ _ q hq n
  induction n with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp [P, ballot]
  | succ n ih =>
    intro k hk
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    rcases k with _ | k
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [P, ballot]
        field_simp
        try ring
      · have c1 : ¬ (((0 : ℕ) : ℤ) < 0) := by omega
        have c2 : (2 : ℤ) * ((0 : ℕ) : ℤ) + 2 ≤ (n : ℤ) + 1 := by omega
        have e : P q (n + 1) ((0 : ℕ) : ℤ) = q * P q n (-1) + q⁻¹ * P q n 0 := by
          rw [P, if_neg c1, if_pos c2]
          simp
        have hp := ih 0 (by omega)
        have c3 : ¬ (2 * 0 = n) := by omega
        have c4 : ¬ (2 * 0 = n + 1) := by omega
        rw [e, P_neg]
        simp only [Nat.cast_zero] at hp
        rw [hp, if_neg c3, if_neg c4]
        have s0 : ∀ m : ℕ, ∑ j ∈ Finset.range (0 + 1), (ballot m j : K) * q ^ j = 1 := by
          intro m
          simp [ballot]
        simp only [s0, Nat.sub_zero]
        rw [pow_succ]
        field_simp
        ring
    · have hk' : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      have c1 : ¬ (((k + 1 : ℕ) : ℤ) < 0) := by omega
      by_cases hA : 2 * (k + 1) + 2 ≤ n + 1
      · have c2 : (2 : ℤ) * ((k + 1 : ℕ) : ℤ) + 2 ≤ (n : ℤ) + 1 := by omega
        have e : P q (n + 1) ((k + 1 : ℕ) : ℤ) =
            q * P q n (k : ℤ) + q⁻¹ * P q n ((k + 1 : ℕ) : ℤ) := by
          rw [P, if_neg c1, if_pos c2, hk']
        have d1 : ¬ (2 * k = n) := by omega
        have d2 : ¬ (2 * (k + 1) = n) := by omega
        have d3 : ¬ (2 * (k + 1) = n + 1) := by omega
        rw [e, ih k (by omega), ih (k + 1) (by omega), if_neg d1, if_neg d2, if_neg d3, asum_succ]
        obtain ⟨m, hm⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
        have a1 : n - k = m + 1 := by omega
        have a2 : n - (k + 1) = m := by omega
        have a3 : n + 1 - (k + 1) = m + 1 := by omega
        rw [a1, a2, a3, pow_succ]
        field_simp
        ring
      · by_cases hB : 2 * (k + 1) + 1 = n + 1
        · obtain rfl : n = 2 * k + 2 := by omega
          have c2 : ¬ ((2 : ℤ) * ((k + 1 : ℕ) : ℤ) + 2 ≤ ((2 * k + 2 : ℕ) : ℤ) + 1) := by omega
          have c3 : (2 : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 = ((2 * k + 2 : ℕ) : ℤ) + 1 := by omega
          have e : P q (2 * k + 2 + 1) ((k + 1 : ℕ) : ℤ) =
              q * P q (2 * k + 2) (k : ℤ) +
                (1 / 2) * (1 + q⁻¹) * P q (2 * k + 2) ((k + 1 : ℕ) : ℤ) := by
            rw [P, if_neg c1, if_neg c2, if_pos c3, hk']
          have d1 : ¬ (2 * k = 2 * k + 2) := by omega
          have d2 : (2 * (k + 1) = 2 * k + 2) := by omega
          have d3 : ¬ (2 * (k + 1) = 2 * k + 2 + 1) := by omega
          have h5 : ∑ j ∈ Finset.range (k + 1 + 1), (ballot (2 * k + 2 + 1) j : K) * q ^ j =
              ∑ j ∈ Finset.range (k + 1 + 1), (ballot (2 * k + 2) j : K) * q ^ j +
                q * ∑ j ∈ Finset.range (k + 1), (ballot (2 * k + 2) j : K) * q ^ j :=
            asum_succ q (2 * k + 2) k
          rw [e, ih k (by omega), ih (k + 1) (by omega), if_neg d1, if_pos d2, if_neg d3, h5]
          have a1 : 2 * k + 2 - k = k + 2 := by omega
          have a2 : 2 * k + 2 - (k + 1) = k + 1 := by omega
          have a3 : 2 * k + 2 + 1 - (k + 1) = k + 2 := by omega
          rw [a1, a2, a3, pow_succ, pow_succ]
          field_simp
          ring
        · obtain rfl : n = 2 * k + 1 := by omega
          have c2 : ¬ ((2 : ℤ) * ((k + 1 : ℕ) : ℤ) + 2 ≤ ((2 * k + 1 : ℕ) : ℤ) + 1) := by omega
          have c3 : ¬ ((2 : ℤ) * ((k + 1 : ℕ) : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) + 1) := by omega
          have c4 : (2 : ℤ) * ((k + 1 : ℕ) : ℤ) = ((2 * k + 1 : ℕ) : ℤ) + 1 := by omega
          have e : P q (2 * k + 1 + 1) ((k + 1 : ℕ) : ℤ) = 2 * P q (2 * k + 1) (k : ℤ) := by
            rw [P, if_neg c1, if_neg c2, if_neg c3, if_pos c4, hk']
          have d1 : ¬ (2 * k = 2 * k + 1) := by omega
          have d2 : (2 * (k + 1) = 2 * k + 1 + 1) := by omega
          rw [e, ih k (by omega), if_neg d1, if_pos d2]
          have a1 : 2 * k + 1 - k = k + 1 := by omega
          have a3 : 2 * k + 1 + 1 - (k + 1) = k + 1 := by omega
          rw [a1, a3]
          have h3 := asum_mid q k
          have h4 : ∑ j ∈ Finset.range (k + 1 + 1), (ballot (2 * k + 1 + 1) j : K) * q ^ j =
              (1 + q) * ∑ j ∈ Finset.range (k + 1), (ballot (2 * k + 1) j : K) * q ^ j := h3
          rw [h4]
          field_simp
