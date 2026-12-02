import OMAStatements.S_mo_192201
import Mathlib

open scoped BigOperators
open OMA.S_mo_192201

lemma binomPoly_natDegree_le (n : ℕ) : (binomPoly n).natDegree ≤ n := by
  classical
  unfold binomPoly
  calc
    (Polynomial.C ((Nat.factorial n : ℚ)⁻¹) *
        Finset.prod (Finset.range n)
          (fun i => Polynomial.X - Polynomial.C (i : ℚ))).natDegree
        ≤ (Finset.prod (Finset.range n)
          (fun i => Polynomial.X - Polynomial.C (i : ℚ))).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    _ ≤ ∑ i ∈ Finset.range n,
        (Polynomial.X - Polynomial.C (i : ℚ)).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (Polynomial.X - Polynomial.C (i : ℚ)).natDegree
            ≤ max Polynomial.X.natDegree (Polynomial.C (i : ℚ)).natDegree :=
          Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by simp
    _ = n := by simp

lemma binomPoly_eval (m n : ℕ) :
    (binomPoly n).eval (m : ℚ) = (Nat.choose m n : ℚ) := by
  classical
  unfold binomPoly
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X]
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
      by_cases h : n + 1 ≤ m
      · have hn : n ≤ m := by omega
        have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
        have hfact : (n.factorial : ℚ) ≠ 0 := by positivity
        have hsub : ((m - n : ℕ) : ℚ) = (m : ℚ) - (n : ℚ) := Nat.cast_sub hn
        have hnat : Nat.choose m (n + 1) * (n + 1) =
            Nat.choose m n * (m - n) := Nat.choose_succ_right_eq m n
        have hc : (Nat.choose m (n + 1) : ℚ) * ((n : ℚ) + 1) =
            (Nat.choose m n : ℚ) * ((m : ℚ) - (n : ℚ)) := by
          rw [← hsub]
          exact_mod_cast hnat
        rw [Finset.prod_range_succ]
        calc
          ((Nat.factorial (n + 1) : ℚ))⁻¹ *
              ((∏ i ∈ Finset.range n, ((m : ℚ) - (i : ℚ))) *
                ((m : ℚ) - (n : ℚ)))
              = (((n.factorial : ℚ))⁻¹ *
                  (∏ i ∈ Finset.range n, ((m : ℚ) - (i : ℚ)))) *
                (((m : ℚ) - (n : ℚ)) / ((n : ℚ) + 1)) := by
                  rw [Nat.factorial_succ]
                  push_cast
                  field_simp [hfact, hn1]
                  <;> ring
          _ = (Nat.choose m n : ℚ) *
                (((m : ℚ) - (n : ℚ)) / ((n : ℚ) + 1)) := by rw [ih]
          _ = (Nat.choose m (n + 1) : ℚ) := by
                  field_simp [hn1]
                  simpa [mul_comm] using hc.symm
      · have hm : m < n + 1 := by omega
        have hp : (∏ i ∈ Finset.range (n + 1), ((m : ℚ) - (i : ℚ))) = 0 := by
          refine Finset.prod_eq_zero (i := m) (Finset.mem_range.mpr hm) ?_
          simp
        rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, hp, mul_zero]

lemma alternating_choose_sum (r : ℕ) (hr : 0 < r) :
    (∑ i ∈ Finset.range (r + 1),
      (-1 : ℚ) ^ i * (Nat.choose r i : ℚ)) = 0 := by
  have h := add_pow (-1 : ℚ) 1 r
  have hr0 : r ≠ 0 := Nat.ne_of_gt hr
  simpa [zero_pow hr0] using h.symm

lemma newton_matrix (k j : ℕ) (hj : j ≤ k) :
    (∑ n ∈ Finset.range (k + 1),
      (-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * (Nat.choose k n : ℚ)) =
      if j = k then 1 else 0 := by
  classical
  have hsub : Finset.Ico j (k + 1) ⊆ Finset.range (k + 1) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    exact Finset.mem_range.mpr hn.2
  have hrewrite :
      (∑ n ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * (Nat.choose k n : ℚ)) =
      ∑ n ∈ Finset.Ico j (k + 1),
        (-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * (Nat.choose k n : ℚ) := by
    symm
    apply Finset.sum_subset hsub
    intro n hn hni
    have hnj : n < j := by
      have hnlt : n < k + 1 := Finset.mem_range.mp hn
      have hnot : ¬j ≤ n := by
        intro hjn
        exact hni (Finset.mem_Ico.mpr ⟨hjn, hnlt⟩)
      omega
    simp [Nat.choose_eq_zero_of_lt hnj]
  rw [hrewrite, Finset.sum_Ico_eq_sum_range]
  have hlen : k + 1 - j = k - j + 1 := by omega
  rw [hlen]
  calc
    _ = ∑ i ∈ Finset.range (k - j + 1),
        (Nat.choose k j : ℚ) *
          ((-1 : ℚ) ^ i * (Nat.choose (k - j) i : ℚ)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hnat : k.choose (j + i) * (j + i).choose j =
          k.choose j * (k - j).choose ((j + i) - j) :=
        Nat.choose_mul (show j ≤ j + i by omega)
      have hcast := congrArg (fun t : ℕ => (t : ℚ)) hnat
      simp only [Nat.cast_mul, Nat.add_sub_cancel_left] at hcast
      have hc : ((j + i).choose j : ℚ) * (k.choose (j + i) : ℚ) =
          (k.choose j : ℚ) * ((k - j).choose i : ℚ) := by
        calc
          ((j + i).choose j : ℚ) * (k.choose (j + i) : ℚ) =
              (k.choose (j + i) : ℚ) * ((j + i).choose j : ℚ) := mul_comm _ _
          _ = (k.choose j : ℚ) * ((k - j).choose i : ℚ) := hcast
      simp only [Nat.add_sub_cancel_left]
      linear_combination (-1 : ℚ) ^ i * hc
    _ = (Nat.choose k j : ℚ) *
        ∑ i ∈ Finset.range (k - j + 1),
          ((-1 : ℚ) ^ i * (Nat.choose (k - j) i : ℚ)) := by
      rw [Finset.mul_sum]
    _ = if j = k then 1 else 0 := by
      by_cases hjk : j = k
      · subst j
        simp
      · have hlt : j < k := by omega
        have hr : 0 < k - j := by omega
        rw [alternating_choose_sum (k - j) hr]
        simp [hjk]

lemma newton_inversion (F : ℕ → ℚ) (k : ℕ) :
    (∑ n ∈ Finset.range (k + 1),
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * F j) *
          (Nat.choose k n : ℚ)) = F k := by
  classical
  have hcoef (n : ℕ) (hn : n ≤ k) :
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * F j) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * F j := by
    apply Finset.sum_subset
    · exact Finset.range_mono (Nat.succ_le_succ hn)
    · intro j _ hj
      have hnj : n < j := by
        have hnot : ¬j < n + 1 := by
          intro hlt
          exact hj (Finset.mem_range.mpr hlt)
        omega
      simp [Nat.choose_eq_zero_of_lt hnj]
  calc
    _ = ∑ n ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (k + 1),
          (-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * F j) *
            (Nat.choose k n : ℚ) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hcoef n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
    _ = ∑ n ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (((-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * F j) *
          (Nat.choose k n : ℚ)) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_mul]
    _ = ∑ j ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1),
        (((-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * F j) *
          (Nat.choose k n : ℚ)) := by
      rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range (k + 1), F j * (if j = k then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc
        _ = F j * ∑ n ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) *
              (Nat.choose k n : ℚ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n _
          ring
        _ = F j * (if j = k then 1 else 0) := by rw [newton_matrix k j hjk]
    _ = F k := by simp

lemma sum_range_choose_nat (m n : ℕ) :
    (∑ k ∈ Finset.range (m + 1), Nat.choose k n) =
      Nat.choose (m + 1) (n + 1) := by
  induction m with
  | zero =>
      cases n with
      | zero => simp
      | succ n =>
          have h : Nat.choose 1 (Nat.succ n + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (by omega)
          simp [h]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simpa [Nat.succ_eq_add_one, Nat.add_comm] using
        (Nat.choose_succ_succ (m + 1) n).symm

lemma sum_range_choose_cast (m n : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (Nat.choose k n : ℚ)) =
      (Nat.choose (m + 1) (n + 1) : ℚ) := by
  exact_mod_cast sum_range_choose_nat m n

theorem OMA.solution : type_of% @OMA.S_mo_192201.main := by
  classical
  intro f m
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℚ,
      p = ∑ n ∈ Finset.range (f.natDegree + 1),
        Polynomial.C (newtonCoeff f n) * binomPoly n := ⟨_, rfl⟩
  have hpdeg : p.natDegree ≤ f.natDegree := by
    rw [hp]
    calc
      _ ≤ (Finset.range (f.natDegree + 1)).sup
          (fun n => (Polynomial.C (newtonCoeff f n) * binomPoly n).natDegree) :=
        Polynomial.natDegree_sum_le _ _
      _ ≤ f.natDegree := by
        apply Finset.sup_le
        intro n hn
        have hnN : n ≤ f.natDegree :=
          Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        calc
          (Polynomial.C (newtonCoeff f n) * binomPoly n).natDegree
              ≤ (binomPoly n).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ n := binomPoly_natDegree_le n
          _ ≤ f.natDegree := hnN
  have hp_eval (k : ℕ) :
      p.eval (k : ℚ) = ∑ n ∈ Finset.range (f.natDegree + 1),
        newtonCoeff f n * (Nat.choose k n : ℚ) := by
    rw [hp, Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval]
  have hroots_nat (k : ℕ) (hkN : k ≤ f.natDegree) :
      (f - p).eval (k : ℚ) = 0 := by
    have hinv : (∑ n ∈ Finset.range (k + 1),
        newtonCoeff f n * (Nat.choose k n : ℚ)) = f.eval (k : ℚ) := by
      simpa only [newtonCoeff] using
        (newton_inversion (fun j : ℕ => f.eval (j : ℚ)) k)
    have hext : (∑ n ∈ Finset.range (k + 1),
        newtonCoeff f n * (Nat.choose k n : ℚ)) =
        ∑ n ∈ Finset.range (f.natDegree + 1),
          newtonCoeff f n * (Nat.choose k n : ℚ) := by
      apply Finset.sum_subset
      · exact Finset.range_mono (Nat.succ_le_succ hkN)
      · intro n _ hn
        have hkn : k < n := by
          have hnot : ¬n < k + 1 := by
            intro hlt
            exact hn (Finset.mem_range.mpr hlt)
          omega
        simp [Nat.choose_eq_zero_of_lt hkn]
    rw [Polynomial.eval_sub, hp_eval, ← hext, hinv, sub_self]
  have hqzero : f - p = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (f - p)
      (show Function.Injective
        (fun i : Fin (f.natDegree + 1) => ((i : ℕ) : ℚ)) by
          intro a b hab
          change ((a : ℕ) : ℚ) = ((b : ℕ) : ℚ) at hab
          apply Fin.ext
          exact_mod_cast hab) ?_ ?_
    · intro i
      exact hroots_nat i.1 (Nat.le_of_lt_succ i.isLt)
    · have hd : (f - p).natDegree ≤ f.natDegree := by
        calc
          (f - p).natDegree ≤ max f.natDegree p.natDegree :=
            Polynomial.natDegree_sub_le _ _
          _ ≤ f.natDegree := max_le le_rfl hpdeg
      have hlt : (f - p).natDegree < f.natDegree + 1 := by omega
      rw [Fintype.card_fin]
      exact hlt
  have hfp : f = p := sub_eq_zero.mp hqzero
  have hfeval (k : ℕ) :
      f.eval (k : ℚ) = ∑ n ∈ Finset.range (f.natDegree + 1),
        newtonCoeff f n * (Nat.choose k n : ℚ) := by
    calc
      f.eval (k : ℚ) = p.eval (k : ℚ) := by rw [hfp]
      _ = _ := hp_eval k
  have htotal : (∑ k ∈ Finset.range (m + 1), f.eval (k : ℚ)) =
      ∑ n ∈ Finset.range (f.natDegree + 1),
        newtonCoeff f n * (Nat.choose (m + 1) (n + 1) : ℚ) := by
    calc
      _ = ∑ k ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (f.natDegree + 1),
          newtonCoeff f n * (Nat.choose k n : ℚ) := by
        apply Finset.sum_congr rfl
        intro k _
        exact hfeval k
      _ = ∑ n ∈ Finset.range (f.natDegree + 1), ∑ k ∈ Finset.range (m + 1),
          newtonCoeff f n * (Nat.choose k n : ℚ) := by
        rw [Finset.sum_comm]
      _ = ∑ n ∈ Finset.range (f.natDegree + 1),
          newtonCoeff f n * ∑ k ∈ Finset.range (m + 1),
            (Nat.choose k n : ℚ) := by
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.mul_sum]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro n _
        rw [sum_range_choose_cast]
  simp only [newtonDivide, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, binomPoly_eval]
  rw [htotal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hnat : (m + 1) * Nat.choose m n =
      (n + 1) * Nat.choose (m + 1) (n + 1) := by
    have h := Nat.choose_mul (n := m + 1) (k := n + 1) (s := 1)
      (show 1 ≤ n + 1 by omega)
    simpa [Nat.mul_comm] using h.symm
  have habs : (((m + 1 : ℕ) : ℚ)) * (Nat.choose m n : ℚ) =
      (((n + 1 : ℕ) : ℚ)) * (Nat.choose (m + 1) (n + 1) : ℚ) := by
    exact_mod_cast hnat
  have hm : (((m + 1 : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero m
  have hn : (((n + 1 : ℕ) : ℚ)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  field_simp [hm, hn]
  linear_combination (newtonCoeff f n) * habs
