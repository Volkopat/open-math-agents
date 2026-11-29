import OMAStatements.S_arxiv_2511_16335

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16335.main := by
  intro α hex
  obtain ⟨f, hf⟩ := hex
  let S : Set α := {x | x ∉ f x}
  obtain ⟨a, ha⟩ := hf S
  by_cases h : a ∈ f a
  · have hS : a ∈ S := by
      rw [← ha]
      exact h
    change a ∉ f a at hS
    exact hS h
  · have hS : a ∈ S := by
      change a ∉ f a
      exact h
    have hfa : a ∈ f a := by
      rw [ha]
      exact hS
    exact h hfa
