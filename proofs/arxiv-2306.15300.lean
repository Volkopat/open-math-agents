import OMAStatements.S_arxiv_2306_15300

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_15300.main := by
  intro n hn
  simpa only [OMA.S_arxiv_2306_15300.IsBertrandPrime] using
    Nat.exists_prime_lt_and_le_two_mul n hn.ne'
