import OMAStatements.S_mo_393592

open OMA.S_mo_393592

theorem OMA.solution : type_of% @OMA.S_mo_393592.main := by
  constructor
  · intro A B
    constructor
    · rintro ⟨E, hE, f⟩ a
      exact f hE a
    · intro f
      exact ⟨True, True.intro, fun _ => f⟩
  · intro A B
    let ev : Quotient (packSetoid A B) → (A → B) :=
      Quotient.lift packEval (by
        intro p q h
        induction h with
        | rel x y hxy =>
            obtain ⟨g, hg, hcode⟩ := hxy
            funext a
            calc
              packEval x a = y.2.2 (g x.2.1) a := hcode x.2.1 a
              _ = packEval y a := by rw [hg]; rfl
        | refl x => rfl
        | symm x y h ih => exact ih.symm
        | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz)
    refine ⟨{
      toFun := ev
      invFun := fun f => Quotient.mk (packSetoid A B) (unitPack f)
      left_inv := ?_
      right_inv := ?_ }, ?_, ?_⟩
    · intro q
      refine Quotient.inductionOn q ?_
      intro p
      change Quotient.mk (packSetoid A B) (unitPack (packEval p)) =
        Quotient.mk (packSetoid A B) p
      apply Quotient.sound
      exact Relation.EqvGen.rel _ _
        ⟨fun _ => p.2.1, rfl, fun _ _ => rfl⟩
    · intro f
      rfl
    · intro p
      rfl
    · intro f
      rfl
