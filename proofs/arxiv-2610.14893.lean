import OMAStatements.S_arxiv_2610_14893

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_14893.main := by
  intro a b n
  rw [add_pow]
  refine Finset.sum_congr rfl ?_
  intro k _
  ring
