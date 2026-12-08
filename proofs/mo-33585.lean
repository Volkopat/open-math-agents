import OMAStatements.S_mo_33585

open OMA.S_mo_33585

theorem OMA.solution : type_of% @OMA.S_mo_33585.main := by
  intro k _ O H _ _ T A
  let B : Graded T ℤ (fun n => (n : ZMod 2)) :=
    { piece := fun a b n => A.piece a b (n : ZMod 2)
      unit_mem := by
        intro a
        simpa using A.unit_mem a
      mul_mem := by
        intro a b c i j y x hy hx
        simpa using A.mul_mem hy hx
      d_mem := by
        intro a b i x hx
        simpa using A.d_mem hx
      leib := by
        intro a b c i y x hy
        exact A.leib x hy }
  exact ⟨B, fun _ _ _ => rfl⟩
