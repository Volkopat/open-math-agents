import OMAStatements.S_arxiv_2511_14526

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14526.main := by
  intro a d hd had
  exact Nat.infinite_setOfPred_prime_and_modEq hd.ne' had
