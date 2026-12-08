import OMAStatements.S_mo_203931

open OMA.S_mo_203931

theorem OMA.solution : type_of% @OMA.S_mo_203931.main := by
  intro X Y Z U f g y
  refine ⟨fun p => ?_, fun w t h => ?_⟩
  · rw [p.2]
  · have h1 : f w.1.1 = t := congrArg Prod.fst h
    have h2 : y w.1.2 = t := congrArg Prod.snd h
    refine ⟨⟨w.1, h1.trans h2.symm⟩, ⟨rfl, h2⟩, ?_⟩
    rintro ⟨q, hq⟩ ⟨hq1, _⟩
    exact Subtype.ext hq1
