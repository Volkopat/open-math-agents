import OMAStatements.S_arxiv_2605_16542

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_16542.main := by
  intro n
  induction n with
  | zero =>
      simp [OMA.S_arxiv_2605_16542.triangularNumber]
  | succ n ih =>
      have h :
          OMA.S_arxiv_2605_16542.triangularNumber (n + 1) =
            OMA.S_arxiv_2605_16542.triangularNumber n + (n + 1) := by
        simp [OMA.S_arxiv_2605_16542.triangularNumber, Finset.sum_range_succ]
      change 2 * OMA.S_arxiv_2605_16542.triangularNumber (n + 1) =
        (n + 1) * (n + 1 + 1)
      rw [h]
      calc
        2 * (OMA.S_arxiv_2605_16542.triangularNumber n + (n + 1)) =
            2 * OMA.S_arxiv_2605_16542.triangularNumber n + 2 * (n + 1) := by
              ring
        _ = n * (n + 1) + 2 * (n + 1) := by rw [ih]
        _ = (n + 1) * (n + 1 + 1) := by ring
