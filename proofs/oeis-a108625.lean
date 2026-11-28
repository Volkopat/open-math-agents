import OMAStatements.S_oeis_a108625
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace OMA.P_oeis_a108625

open OMA.S_oeis_a108625

/-- Iterated forward difference of binomial coefficients:
`∑_{j=0}^{i} (-1)^(i - j) * C(i, j) * C(N + j, M) = C(N, M - i)` for `i ≤ M`. -/
private lemma diff_choose : ∀ i N M : ℕ, i ≤ M →
    ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - j) * (Nat.choose i j : ℤ) * (Nat.choose (N + j) M : ℤ) =
      (Nat.choose N (M - i) : ℤ) := by
  intro i
  induction i with
  | zero =>
    intro N M _
    simp
  | succ i ih =>
    intro N M hle
    have h1 := ih (N + 1) M (by omega)
    have h2 := ih N M (by omega)
    have hsub : (Nat.choose (N + 1) (M - i) : ℤ) - (Nat.choose N (M - i) : ℤ) =
        (Nat.choose N (M - (i + 1)) : ℤ) := by
      have hm : M - i = (M - (i + 1)) + 1 := by omega
      rw [hm, Nat.choose_succ_succ]
      push_cast; ring
    rw [← hsub, ← h1, ← h2]
    -- Rewrite LHS using Pascal's identity C(i+1, j) = C(i, j-1) + C(i, j)
    have hL : ∑ j ∈ Finset.range (i + 2),
          (-1 : ℤ) ^ (i + 1 - j) * (Nat.choose (i + 1) j : ℤ) * (Nat.choose (N + j) M : ℤ) =
        (∑ j ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ (i - j) * (Nat.choose i j : ℤ) * (Nat.choose (N + 1 + j) M : ℤ)) -
        (∑ j ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ (i - j) * (Nat.choose i j : ℤ) * (Nat.choose (N + j) M : ℤ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.add_zero]
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.choose_self, pow_zero, one_mul, Nat.cast_one]
      have hsplit : ∑ j ∈ Finset.range i,
            (-1 : ℤ) ^ (i + 1 - (j + 1)) * (Nat.choose (i + 1) (j + 1) : ℤ) * (Nat.choose (N + (j + 1)) M : ℤ) =
          (∑ j ∈ Finset.range i,
            (-1 : ℤ) ^ (i - j) * (Nat.choose i j : ℤ) * (Nat.choose (N + 1 + j) M : ℤ)) +
          (∑ j ∈ Finset.range i,
            (-1 : ℤ) ^ (i - j) * (Nat.choose i (j + 1) : ℤ) * (Nat.choose (N + (j + 1)) M : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [show i + 1 - (j + 1) = i - j by omega, Nat.choose_succ_succ,
            show N + (j + 1) = N + 1 + j by omega]
        push_cast; ring
      rw [hsplit]
      -- Expand the two RHS sums: first split off j = i, second split off j = 0
      rw [Finset.sum_range_succ (fun j => (-1 : ℤ) ^ (i - j) * (Nat.choose i j : ℤ) * (Nat.choose (N + 1 + j) M : ℤ)) i]
      simp only [Nat.sub_self, Nat.choose_self, pow_zero, one_mul, Nat.cast_one,
                 show N + 1 + i = N + (i + 1) by omega]
      rw [Finset.sum_range_succ' (fun j => (-1 : ℤ) ^ (i - j) * (Nat.choose i j : ℤ) * (Nat.choose (N + j) M : ℤ)) i]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.add_zero]
      have hneg : ∑ j ∈ Finset.range i,
            (-1 : ℤ) ^ (i - (j + 1)) * (Nat.choose i (j + 1) : ℤ) * (Nat.choose (N + (j + 1)) M : ℤ) =
          -(∑ j ∈ Finset.range i,
            (-1 : ℤ) ^ (i - j) * (Nat.choose i (j + 1) : ℤ) * (Nat.choose (N + (j + 1)) M : ℤ)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [show i - j = (i - (j + 1)) + 1 by omega, pow_succ]
        ring
      rw [hneg, pow_succ]
      ring
    exact hL

/-- Alternating convolution identity:
`∑_{r=0}^{s} (-1)^r * C(a, r) * C(N + s - r, N) = C(N - a + s, s)` for `a ≤ N`. -/
private lemma alt_conv_choose : ∀ a N s : ℕ, a ≤ N →
    ∑ r ∈ Finset.range (s + 1), (-1 : ℤ) ^ r * (Nat.choose a r : ℤ) * (Nat.choose (N + s - r) N : ℤ) =
      (Nat.choose (N - a + s) s : ℤ) := by
  intro a
  induction a with
  | zero =>
    intro N s _
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    have hzero : ∑ r ∈ Finset.range s,
        (-1 : ℤ) ^ (r + 1) * (Nat.choose 0 (r + 1) : ℤ) * (Nat.choose (N + s - (r + 1)) N : ℤ) = 0 := by
      apply Finset.sum_eq_zero; intro r _
      simp [Nat.choose_zero_succ]
    rw [hzero, zero_add]
    have hsym : Nat.choose (N + s) N = Nat.choose (N + s) s := by
      rw [← Nat.choose_symm (by omega : s ≤ N + s), show N + s - s = N by omega]
    rw [hsym]
  | succ a ih =>
    intro N s hle
    cases s with
    | zero => simp
    | succ s' =>
      have h1 := ih N (s' + 1) (by omega)
      have h2 := ih N s' (by omega)
      have hstep : (Nat.choose (N - a + (s' + 1)) (s' + 1) : ℤ) - (Nat.choose (N - a + s') s' : ℤ) =
          (Nat.choose (N - (a + 1) + (s' + 1)) (s' + 1) : ℤ) := by
        have hm1 : N - a + (s' + 1) = (N - (a + 1) + s') + 1 + 1 := by omega
        have hm2 : N - a + s' = (N - (a + 1) + s') + 1 := by omega
        have hm3 : N - (a + 1) + (s' + 1) = (N - (a + 1) + s') + 1 := by omega
        -- Actually Pascal: C(X + 1, s' + 1) = C(X, s') + C(X, s' + 1) with X = N - a + s'
        have hp : N - a + (s' + 1) = (N - a + s') + 1 := by omega
        have hq : N - (a + 1) + (s' + 1) = N - a + s' := by omega
        rw [hp, hq, Nat.choose_succ_succ]
        push_cast; ring
      rw [← hstep, ← h1, ← h2]
      rw [Finset.sum_range_succ' (fun r => (-1 : ℤ) ^ r * (Nat.choose (a + 1) r : ℤ) * (Nat.choose (N + (s' + 1) - r) N : ℤ)) (s' + 1)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have hsplit : ∑ r ∈ Finset.range (s' + 1),
            (-1 : ℤ) ^ (r + 1) * (Nat.choose (a + 1) (r + 1) : ℤ) * (Nat.choose (N + (s' + 1) - (r + 1)) N : ℤ) =
          (∑ r ∈ Finset.range (s' + 1),
            (-1 : ℤ) ^ (r + 1) * (Nat.choose a (r + 1) : ℤ) * (Nat.choose (N + (s' + 1) - (r + 1)) N : ℤ)) -
          (∑ r ∈ Finset.range (s' + 1),
            (-1 : ℤ) ^ r * (Nat.choose a r : ℤ) * (Nat.choose (N + s' - r) N : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro r _
        rw [Nat.choose_succ_succ, show N + (s' + 1) - (r + 1) = N + s' - r by omega, pow_succ]
        push_cast; ring
      rw [hsplit]
      rw [Finset.sum_range_succ' (fun r => (-1 : ℤ) ^ r * (Nat.choose a r : ℤ) * (Nat.choose (N + (s' + 1) - r) N : ℤ)) (s' + 1)]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      ring

/-- Equivalence of the two formulas for OEIS A108625:
`a108625 N k = ∑_{j=0}^{k} C(N, j) * C(N + j, j) * C(k, j)`. -/
private lemma a108625_eq_bala (N k : ℕ) :
    (a108625 N k : ℤ) =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose N j : ℤ) * (Nat.choose (N + j) j : ℤ) * (Nat.choose k j : ℤ) := by
  unfold a108625
  push_cast
  have hstep1 : ∑ i ∈ Finset.range (k + 1),
        (Nat.choose N i : ℤ) ^ 2 * (Nat.choose (N + k - i) (k - i) : ℤ) =
      ∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ (i - j) * (Nat.choose N j : ℤ) * (Nat.choose (N - j) (i - j) : ℤ) *
          (Nat.choose (N + j) j : ℤ) * (Nat.choose (N + k - i) N : ℤ) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hsym : Nat.choose (N + k - i) (k - i) = Nat.choose (N + k - i) N := by
      rw [← Nat.choose_symm (by omega : N ≤ N + k - i), show N + k - i - N = k - i by omega]
    rw [hsym]
    by_cases hiN : i ≤ N
    · have hdiff := diff_choose i N N hiN
      have hNi : Nat.choose N (N - i) = Nat.choose N i := Nat.choose_symm hiN
      rw [hNi] at hdiff
      have hmul : (Nat.choose N i : ℤ) ^ 2 * (Nat.choose (N + k - i) N : ℤ) =
          (Nat.choose N i : ℤ) * (Nat.choose (N + k - i) N : ℤ) *
            ∑ j ∈ Finset.range (i + 1),
              (-1 : ℤ) ^ (i - j) * (Nat.choose i j : ℤ) * (Nat.choose (N + j) N : ℤ) := by
        rw [hdiff]; ring
      rw [hmul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hcmul : Nat.choose N i * Nat.choose i j = Nat.choose N j * Nat.choose (N - j) (i - j) :=
        Nat.choose_mul (n := N) (k := i) (s := j) (by omega)
      have hsym2 : Nat.choose (N + j) N = Nat.choose (N + j) j := by
        rw [← Nat.choose_symm (by omega : j ≤ N + j), show N + j - j = N by omega]
      rw [hsym2]
      have hcmulz : (Nat.choose N i : ℤ) * (Nat.choose i j : ℤ) =
          (Nat.choose N j : ℤ) * (Nat.choose (N - j) (i - j) : ℤ) := by exact_mod_cast hcmul
      calc (Nat.choose N i : ℤ) * (Nat.choose (N + k - i) N : ℤ) *
              ((-1 : ℤ) ^ (i - j) * (Nat.choose i j : ℤ) * (Nat.choose (N + j) j : ℤ))
          = (-1 : ℤ) ^ (i - j) * ((Nat.choose N i : ℤ) * (Nat.choose i j : ℤ)) *
              (Nat.choose (N + j) j : ℤ) * (Nat.choose (N + k - i) N : ℤ) := by ring
        _ = (-1 : ℤ) ^ (i - j) * (Nat.choose N j : ℤ) * (Nat.choose (N - j) (i - j) : ℤ) *
              (Nat.choose (N + j) j : ℤ) * (Nat.choose (N + k - i) N : ℤ) := by rw [hcmulz]; ring
    · have hzero : Nat.choose N i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero]; simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hjN : j ≤ N
      · have hzero2 : Nat.choose (N - j) (i - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hzero2]
      · have hzero2 : Nat.choose N j = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hzero2]
  rw [hstep1]
  -- Swap the double sum over 0 <= j <= i <= k
  have hswap : (∑ i ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ (i - j) * (Nat.choose N j : ℤ) * (Nat.choose (N - j) (i - j) : ℤ) *
          (Nat.choose (N + j) j : ℤ) * (Nat.choose (N + k - i) N : ℤ)) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose N j : ℤ) * (Nat.choose (N + j) j : ℤ) *
        (∑ r ∈ Finset.range (k - j + 1),
          (-1 : ℤ) ^ r * (Nat.choose (N - j) r : ℤ) * (Nat.choose (N + (k - j) - r) N : ℤ)) := by
    let f : ℕ → ℕ → ℤ := fun i j =>
      (-1 : ℤ) ^ (i - j) * (Nat.choose N j : ℤ) * (Nat.choose (N - j) (i - j) : ℤ) *
      (Nat.choose (N + j) j : ℤ) * (Nat.choose (N + k - i) N : ℤ)
    have hL : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1), f i j) =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), if j ≤ i then f i j else 0 := by
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.mem_range] at hi
      rw [← Finset.sum_filter]
      congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hL, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mul_sum]
    have hR : (∑ i ∈ Finset.range (k + 1), if j ≤ i then f i j else 0) =
        ∑ i ∈ Finset.Icc j k, f i j := by
      rw [← Finset.sum_filter]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hR]
    symm
    apply Finset.sum_bij (fun r _ => j + r)
    · intro r hr; simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega
    · intro r1 _ r2 _ h; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi
      exact ⟨i - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      simp only [f, show j + r - j = r by omega, show N + k - (j + r) = N + (k - j) - r by omega]
      ring
  rw [hswap]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases hjN : j ≤ N
  · rw [alt_conv_choose (N - j) N (k - j) (by omega)]
    have h1 : N - (N - j) + (k - j) = k := by omega
    rw [h1, Nat.choose_symm (by omega : j ≤ k)]
  · have hzero : Nat.choose N j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hzero]

/-- Binomial inversion orthogonality:
`∑_{k=j}^{n} (-1)^(n + k) * C(n, k) * C(k, j) = if j = n then 1 else 0` for `j ≤ n`. -/
private lemma binom_inv (n j : ℕ) (hjn : j ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (Nat.choose k j : ℤ) =
      if j = n then 1 else 0 := by
  by_cases h : j = n
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single j]
    · simp [Nat.choose_self]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      have hlt : k < j := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg h]
    have hlt : j < n := by omega
    have h1 : (∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (Nat.choose k j : ℤ)) =
        (-1 : ℤ) ^ (n + j) * (Nat.choose n j : ℤ) *
          ∑ r ∈ Finset.range (n - j + 1), (-1 : ℤ) ^ r * (Nat.choose (n - j) r : ℤ) := by
      have hfilt : (∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (Nat.choose k j : ℤ)) =
          ∑ k ∈ Finset.Icc j n,
            (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (Nat.choose k j : ℤ) := by
        symm
        apply Finset.sum_subset
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro k hk hnot; simp only [Finset.mem_range, Finset.mem_Icc] at hk hnot
          have hkj : k < j := by omega
          simp [Nat.choose_eq_zero_of_lt hkj]
      rw [hfilt, Finset.mul_sum]
      symm
      apply Finset.sum_bij (fun r _ => j + r)
      · intro r hr; simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega
      · intro r1 _ r2 _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr
        rw [Finset.mem_range] at hr
        have hcmul : Nat.choose n (j + r) * Nat.choose (j + r) j =
            Nat.choose n j * Nat.choose (n - j) r := by
          have hmul := Nat.choose_mul (n := n) (k := j + r) (s := j) (by omega)
          rw [show j + r - j = r by omega] at hmul
          exact hmul
        have hcmulz : (Nat.choose n (j + r) : ℤ) * (Nat.choose (j + r) j : ℤ) =
            (Nat.choose n j : ℤ) * (Nat.choose (n - j) r : ℤ) := by exact_mod_cast hcmul
        have hpow : (-1 : ℤ) ^ (n + (j + r)) = (-1 : ℤ) ^ (n + j) * (-1 : ℤ) ^ r := by
          rw [show n + (j + r) = (n + j) + r by omega, pow_add]
        rw [hpow]
        calc (-1 : ℤ) ^ (n + j) * (Nat.choose n j : ℤ) * ((-1 : ℤ) ^ r * (Nat.choose (n - j) r : ℤ))
            = (-1 : ℤ) ^ (n + j) * (-1 : ℤ) ^ r * ((Nat.choose n j : ℤ) * (Nat.choose (n - j) r : ℤ)) := by ring
          _ = (-1 : ℤ) ^ (n + j) * (-1 : ℤ) ^ r * ((Nat.choose n (j + r) : ℤ) * (Nat.choose (j + r) j : ℤ)) := by rw [← hcmulz]
          _ = (-1 : ℤ) ^ (n + j) * (-1 : ℤ) ^ r * (Nat.choose n (j + r) : ℤ) * (Nat.choose (j + r) j : ℤ) := by ring
    rw [h1]
    have halt : ∑ r ∈ Finset.range (n - j + 1), (-1 : ℤ) ^ r * (Nat.choose (n - j) r : ℤ) = 0 := by
      have h := Int.alternating_sum_range_choose_of_ne (by omega : n - j ≠ 0)
      convert h using 2 with r
    rw [halt, mul_zero]

private lemma prove_main :
    ∀ m n : ℕ, 1 ≤ m →
      (((m - 1) * n).factorial * n.factorial ^ 2 : ℤ) *
        (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (a108625 (m * n) k : ℤ)) =
      (((m + 1) * n).factorial : ℤ) := by
  intro m n hm
  have hsum : ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (a108625 (m * n) k : ℤ) =
      (Nat.choose (m * n) n : ℤ) * (Nat.choose ((m + 1) * n) n : ℤ) := by
    have h1 : ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (a108625 (m * n) k : ℤ) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) *
            ((Nat.choose (m * n) j : ℤ) * (Nat.choose (m * n + j) j : ℤ) * (Nat.choose k j : ℤ)) := by
      apply Finset.sum_congr rfl; intro k hk
      rw [Finset.mem_range] at hk
      rw [a108625_eq_bala (m * n) k, Finset.mul_sum]
      apply Finset.sum_subset
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j hj hnot; rw [Finset.mem_range] at hj hnot
        have hlt : k < j := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    rw [h1, Finset.sum_comm]
    have h2 : (∑ j ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) *
            ((Nat.choose (m * n) j : ℤ) * (Nat.choose (m * n + j) j : ℤ) * (Nat.choose k j : ℤ))) =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.choose (m * n) j : ℤ) * (Nat.choose (m * n + j) j : ℤ) *
            (if j = n then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mem_range] at hj
      rw [← binom_inv n j (by omega), Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [h2, Finset.sum_eq_single n]
    · simp [show m * n + n = (m + 1) * n by ring]
    · intro j _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hsum]
  have hle1 : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
  have hle2 : n ≤ (m + 1) * n := Nat.le_mul_of_pos_left n (by omega)
  have hc1 : Nat.choose (m * n) n * n.factorial * ((m - 1) * n).factorial = (m * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial hle1
    have hsub : m * n - n = (m - 1) * n := by
      cases m with
      | zero => omega
      | succ m' => rw [show m' + 1 - 1 = m' by omega]; ring_nf; omega
    rwa [hsub] at h
  have hc2 : Nat.choose ((m + 1) * n) n * n.factorial * (m * n).factorial = ((m + 1) * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial hle2
    have hsub : (m + 1) * n - n = m * n := by ring_nf; omega
    rwa [hsub] at h
  have hc1z : (Nat.choose (m * n) n : ℤ) * (n.factorial : ℤ) * (((m - 1) * n).factorial : ℤ) =
      ((m * n).factorial : ℤ) := by exact_mod_cast hc1
  have hc2z : (Nat.choose ((m + 1) * n) n : ℤ) * (n.factorial : ℤ) * ((m * n).factorial : ℤ) =
      (((m + 1) * n).factorial : ℤ) := by exact_mod_cast hc2
  calc (((m - 1) * n).factorial * n.factorial ^ 2 : ℤ) *
          ((Nat.choose (m * n) n : ℤ) * (Nat.choose ((m + 1) * n) n : ℤ))
      = (Nat.choose ((m + 1) * n) n : ℤ) * (n.factorial : ℤ) *
          ((Nat.choose (m * n) n : ℤ) * (n.factorial : ℤ) * (((m - 1) * n).factorial : ℤ)) := by ring
    _ = (Nat.choose ((m + 1) * n) n : ℤ) * (n.factorial : ℤ) * ((m * n).factorial : ℤ) := by rw [hc1z]
    _ = (((m + 1) * n).factorial : ℤ) := hc2z

end OMA.P_oeis_a108625

theorem OMA.solution : type_of% @OMA.S_oeis_a108625.main :=
  OMA.P_oeis_a108625.prove_main
