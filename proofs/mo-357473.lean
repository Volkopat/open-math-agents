import OMAStatements.S_mo_357473

open OMA.S_mo_357473

private lemma no_rep_of_bounded {N : ℕ}
    (h : ∀ n < N + 1, n + Nat.totient n ≠ N) :
    ∀ n, n + Nat.totient n ≠ N := by
  intro n heq
  exact h n (by omega) heq

private lemma squarefree_of_finite_check {N : ℕ} (hN : 0 < N)
    (h : ∀ x ≤ N, x * x ∣ N → IsUnit x) : Squarefree N := by
  intro x hx
  apply h x
  · have hle : x * x ≤ N := Nat.le_of_dvd hN hx
    have hxx : x ≤ x * x := by
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · simp
      · have hx1 : 1 ≤ x := hxpos
        calc
          x = x * 1 := by simp
          _ ≤ x * x := Nat.mul_le_mul_left x hx1
    omega
  · exact hx

private lemma primeFactors_eq_range_filter (N : ℕ) :
    N.primeFactors =
      (Finset.range (N + 1)).filter (fun p => p.Prime ∧ p ∣ N) := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hdiv, hN⟩
    have hle : p ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hdiv
    have hp0 : 0 < p := hp.pos
    exact ⟨by omega, hp, hdiv⟩
  · rintro ⟨hlt, hp, hdiv⟩
    have h2 : 2 ≤ p := hp.two_le
    refine ⟨hp, hdiv, ?_⟩
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_357473.main := by
  have sq7 : Squarefree 7 := by
    exact squarefree_of_finite_check (by norm_num) (by decide)
  have sq35 : Squarefree 35 := by
    exact squarefree_of_finite_check (by norm_num) (by decide)
  have sq195 : Squarefree 195 := by
    exact squarefree_of_finite_check (by norm_num) (by decide)
  have card7 : (Nat.primeFactors 7).card = 1 := by
    rw [primeFactors_eq_range_filter]
    decide
  have card35 : (Nat.primeFactors 35).card = 2 := by
    rw [primeFactors_eq_range_filter]
    decide
  have card195 : (Nat.primeFactors 195).card = 3 := by
    rw [primeFactors_eq_range_filter]
    decide
  have class1 :
      ∀ M < 7, M % 2 = 1 → M.primeFactors.card = 1 → M = 3 ∨ M = 5 := by
    simp_rw [primeFactors_eq_range_filter]
    decide
  have class2 :
      ∀ M < 35, M % 2 = 1 → M.primeFactors.card = 2 →
        M = 15 ∨ M = 21 ∨ M = 33 := by
    simp_rw [primeFactors_eq_range_filter]
    decide
  have class3 :
      ∀ M < 195, M % 2 = 1 → M.primeFactors.card = 3 →
        M = 105 ∨ M = 165 := by
    simp_rw [primeFactors_eq_range_filter]
    decide
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨⟨Nat.odd_iff.mpr (by decide), sq7, card7⟩, ?_⟩, ?_⟩
    · apply no_rep_of_bounded
      decide
    · rintro M ⟨⟨hodd, _hsq, hcard⟩, hno⟩
      by_contra hle
      have hlt : M < 7 := by omega
      rcases class1 M hlt (Nat.odd_iff.mp hodd) hcard with rfl | rfl
      · exact hno 2 (by decide)
      · exact hno 3 (by decide)
  · refine ⟨⟨⟨Nat.odd_iff.mpr (by decide), sq35, card35⟩, ?_⟩, ?_⟩
    · apply no_rep_of_bounded
      decide
    · rintro M ⟨⟨hodd, _hsq, hcard⟩, hno⟩
      by_contra hle
      have hlt : M < 35 := by omega
      rcases class2 M hlt (Nat.odd_iff.mp hodd) hcard with rfl | rfl | rfl
      · exact hno 9 (by decide)
      · exact hno 11 (by decide)
      · exact hno 17 (by decide)
  · refine ⟨⟨⟨Nat.odd_iff.mpr (by decide), sq195, card195⟩, ?_⟩, ?_⟩
    · apply no_rep_of_bounded
      decide
    · rintro M ⟨⟨hodd, _hsq, hcard⟩, hno⟩
      by_contra hle
      have hlt : M < 195 := by omega
      rcases class3 M hlt (Nat.odd_iff.mp hodd) hcard with rfl | rfl
      · exact hno 53 (by decide)
      · exact hno 83 (by decide)
