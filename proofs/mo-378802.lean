import OMAStatements.S_mo_378802

open OMA.S_mo_378802

private lemma triangular_sum (n : ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), f k j) =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico j n, f k j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    have htail (j : ℕ) (hj : j ∈ Finset.range n) :
        (∑ k ∈ Finset.Ico j (Nat.succ n), f k j) =
          (∑ k ∈ Finset.Ico j n, f k j) + f n j := by
      apply Finset.sum_Ico_succ_top
      exact Nat.le_of_lt (Finset.mem_range.mp hj)
    rw [Finset.sum_congr rfl htail]
    rw [Finset.sum_add_distrib]
    rw [Finset.sum_range_succ]
    have hlast : (∑ k ∈ Finset.Ico n (n + 1), f k n) = f n n := by
      rw [Finset.sum_Ico_succ_top (le_refl n)]
      simp
    rw [hlast]
    abel

private lemma alternating_choose_term (n k : ℕ) :
    (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) =
      (-1 : ℂ) ^ k * (n.choose k : ℂ) -
        (-1 : ℂ) ^ (k + 1) * (n.choose (k + 1) : ℂ) := by
  rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
  ring

private lemma alternating_choose_sum (n j r : ℕ) :
    (∑ k ∈ Finset.range r,
        (-1 : ℂ) ^ (j + k) * ((n + 1).choose (j + k + 1) : ℂ)) =
      (-1 : ℂ) ^ j * (n.choose j : ℂ) -
        (-1 : ℂ) ^ (j + r) * (n.choose (j + r) : ℂ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, alternating_choose_term]
    ring

private lemma alternating_choose_tail (n j : ℕ) (hj : j ≤ n) :
    (∑ k ∈ Finset.Ico j (n + 1),
        (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ)) =
      (-1 : ℂ) ^ j * (n.choose j : ℂ) := by
  rw [Finset.sum_Ico_eq_sum_range]
  rw [alternating_choose_sum]
  have h : j + (n + 1 - j) = n + 1 := by omega
  rw [h]
  have hz : n.choose (n + 1) = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)
  rw [hz]
  simp

private lemma binomial_partial_sum (n : ℕ) (a : ℕ → ℂ) :
    (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) * a k) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) *
          ∑ j ∈ Finset.range (k + 1), a j := by
  symm
  calc
    (∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) *
          ∑ j ∈ Finset.range (k + 1), a j) =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ)) * a j := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.Ico j (n + 1),
          ((-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ)) * a j :=
      triangular_sum (n + 1)
        (fun k j => ((-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ)) * a j)
    _ = ∑ j ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.Ico j (n + 1),
            (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ)) * a j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
    _ = ∑ j ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ j * (n.choose j : ℂ)) * a j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < n + 1 := Finset.mem_range.mp hj
      have hjn : j ≤ n := by omega
      rw [alternating_choose_tail n j hjn]
    _ = ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (n.choose k : ℂ) * a k := rfl

theorem OMA.solution : type_of% @OMA.S_mo_378802.main := by
  intro θ z n
  exact binomial_partial_sum n (fun k => θ (k + 1) / ((k : ℂ) + 1) ^ z)
