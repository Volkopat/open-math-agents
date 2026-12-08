import OMAStatements.S_mo_116080

open OMA.S_mo_116080

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116080.main) := by
  intro hmain
  obtain ⟨A, B, C, D, h⟩ :=
    hmain (2 : ℂ) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at h
  obtain ⟨hact, hrel⟩ := h
  rcases hact with
    ⟨_, _, _, _, hB0, hB1, _, _, hC0, _, hC2, _, _, _, _, _⟩
  rcases hrel with ⟨_, _, _, _, hBC, _, _⟩
  have hcomm := congrArg (fun T : Module.End ℂ V => T (e 0)) hBC
  simp [hC0, hB1, hB0, hC2] at hcomm
  have hcoord := congrArg (fun v : V => v 3) hcomm
  simp [e] at hcoord
  norm_num at hcoord
