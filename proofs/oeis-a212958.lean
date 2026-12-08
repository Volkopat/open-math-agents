import OMAStatements.S_oeis_a212958

open OMA.S_oeis_a212958

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a212958.main) := by
  intro h
  have h2 := h 2 (by norm_num)
  have hp : pairCount 2 = 6 := by
    decide
  have ht : (2 - 1).totient + 1 = 2 := by
    decide
  rw [hp, ht] at h2
  have hbad : (6 : ℕ) = 2 := h2.2
  omega
