import OMAStatements.S_mo_425056

open Finset

lemma mo425056_A (N m : ℕ) :
    ∑ i ∈ range (m + 1), (N + 1).choose i = 2 * ∑ i ∈ range m, N.choose i + N.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => N.choose i) m, Nat.choose_succ_succ' N m]
    ring

lemma mo425056_B (k : ℕ) : ∀ K : ℕ, k ≤ K →
    ∑ n ∈ range (K + 1), n.choose k * 2 ^ (K - n) = ∑ i ∈ range (K - k + 1), (K + 1).choose i := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    rw [sum_range_succ, sum_eq_zero (fun n hn => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hn), zero_mul])]
    simp
  | succ K hK ih =>
    have e1 : ∑ n ∈ range (K + 1 + 1), n.choose k * 2 ^ (K + 1 - n) =
        2 * ∑ n ∈ range (K + 1), n.choose k * 2 ^ (K - n) + (K + 1).choose k := by
      rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_sum]
      congr 1
      · refine sum_congr rfl (fun n hn => ?_)
        have : n ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hn)
        rw [show K + 1 - n = (K - n) + 1 by omega, pow_succ]
        ring
    rw [e1, ih]
    have e2 : K + 1 - k + 1 = (K - k + 1) + 1 := by omega
    have e3 := mo425056_A (K + 1) (K - k + 1)
    rw [show K + 1 + 1 = K + 1 + 1 from rfl, e2, e3]
    have : K - k + 1 = K + 1 - k := by omega
    rw [this, Nat.choose_symm (by omega)]

lemma mo425056_C (K k : ℕ) (hk : k ≤ K) :
    ∑ n ∈ range (K + 1), ((n.choose k : ℂ) / (2:ℂ) ^ (n + 1)) =
      (∑ i ∈ range (K - k + 1), (((K + 1).choose i : ℕ) : ℂ)) / (2:ℂ) ^ (K + 1) := by
  have h := congrArg (Nat.cast : ℕ → ℂ) (mo425056_B k K hk)
  push_cast at h
  rw [eq_div_iff (pow_ne_zero _ two_ne_zero), ← h, sum_mul]
  refine sum_congr rfl (fun n hn => ?_)
  have : n ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have e : (2:ℂ) ^ (K + 1) = 2 ^ (n + 1) * 2 ^ (K - n) := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_425056.main := by
  intro s K
  congr 1
  have hR : ∀ n ∈ range (K + 1), ∑ k ∈ range (K - n + 1), (((K + 1).choose (K - n - k) : ℕ) : ℂ) =
      ∑ i ∈ range (K - n + 1), (((K + 1).choose i : ℕ) : ℂ) := by
    intro n _
    have := sum_range_reflect (fun i => (((K + 1).choose i : ℕ) : ℂ)) (K - n + 1)
    simpa using this
  have hL : ∀ n ∈ range (K + 1),
      ∑ k ∈ range (n + 1), ((n.choose k : ℂ) * (-1) ^ k / ((k:ℂ) + 1) ^ s) =
      ∑ k ∈ range (K + 1), ((n.choose k : ℂ) * (-1) ^ k / ((k:ℂ) + 1) ^ s) := by
    intro n hn
    refine sum_subset (range_subset_range.mpr (by
      have := mem_range.mp hn; omega)) (fun k _ hk => ?_)
    have : n < k := by
      have := mem_range.not.mp hk; omega
    rw [Nat.choose_eq_zero_of_lt this]; simp
  have e1 : ∑ n ∈ range (K + 1), (1 / (2:ℂ) ^ (n + 1)) *
        ∑ k ∈ range (n + 1), ((n.choose k : ℂ) * (-1) ^ k / ((k:ℂ) + 1) ^ s) =
      ∑ n ∈ range (K + 1), ∑ k ∈ range (K + 1),
        1 / (2:ℂ) ^ (n + 1) * (((n.choose k : ℕ) : ℂ) * (-1) ^ k / ((k:ℂ) + 1) ^ s) :=
    sum_congr rfl (fun n hn => by rw [hL n hn, mul_sum])
  have e2 : (1 / (2:ℂ) ^ (K + 1)) *
        ∑ n ∈ range (K + 1), (-1) ^ n / ((n:ℂ) + 1) ^ s *
          ∑ k ∈ range (K - n + 1), (((K + 1).choose (K - n - k) : ℕ) : ℂ) =
      ∑ k ∈ range (K + 1), (1 / (2:ℂ) ^ (K + 1)) * ((-1) ^ k / ((k:ℂ) + 1) ^ s *
          ∑ i ∈ range (K - k + 1), (((K + 1).choose i : ℕ) : ℂ)) := by
    rw [mul_sum]
    exact sum_congr rfl (fun n hn => by rw [hR n hn])
  rw [e1, e2, sum_comm]
  refine sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have := mo425056_C K k hk'
  calc ∑ n ∈ range (K + 1), 1 / (2:ℂ) ^ (n + 1) * (((n.choose k : ℕ) : ℂ) * (-1) ^ k / ((k:ℂ) + 1) ^ s)
      = (∑ n ∈ range (K + 1), ((n.choose k : ℂ) / (2:ℂ) ^ (n + 1))) * ((-1) ^ k / ((k:ℂ) + 1) ^ s) := by
        rw [sum_mul]
        refine sum_congr rfl (fun n _ => ?_)
        ring
    _ = _ := by rw [this]; ring
