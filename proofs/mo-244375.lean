import OMAStatements.S_mo_244375

open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory

universe u v w

instance finitaryExtensive_fintypeCat : FinitaryExtensive FintypeCat.{w} := by
  have h : FinitaryExtensive (Type w) := inferInstance
  exact finitaryExtensive_of_preserves_and_reflects_isomorphism FintypeCat.incl

theorem OMA.solution : type_of% @OMA.S_mo_244375.main := by
  intro C _ _ F _
  exact finitaryExtensive_of_preserves_and_reflects_isomorphism F
