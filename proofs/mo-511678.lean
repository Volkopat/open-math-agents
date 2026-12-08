import OMAStatements.S_mo_511678

open OMA.S_mo_511678

theorem OMA.solution : type_of% @OMA.S_mo_511678.main := by
  intro G _
  let f : G →* Equiv.Perm G :=
    { toFun := fun g =>
        { toFun := fun x => g * x
          invFun := fun x => g⁻¹ * x
          left_inv := fun x => by simp
          right_inv := fun x => by simp }
      map_one' := by
        ext x
        simp
      map_mul' := by
        intro a b
        ext x
        simp [mul_assoc] }
  refine ⟨f, ?_⟩
  intro a b hab
  have h := congrArg (fun e : Equiv.Perm G => e (1 : G)) hab
  simpa [f] using h
