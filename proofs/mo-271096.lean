import OMAStatements.S_mo_271096
import Mathlib

open OMA.S_mo_271096
open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_271096.main := by
  intro C _ J
  let F : Ideals J → SubOne J := fun I =>
    ⟨{ obj := fun X => {x | unop X ∈ I.val}
       map := by
         intro X Y f x hx
         exact I.property.1 f.unop hx }, by
      intro X S hS
      intro x _
      have hX : X ∈ I.val :=
        I.property.2 X S hS (fun {Y} f hf => (x f hf).property)
      refine ⟨⟨PUnit.unit, hX⟩, ?_, ?_⟩
      · intro Y f hf
        apply Subtype.ext
        rfl
      · intro y _
        apply Subtype.ext
        rfl⟩
  let G : SubOne J → Ideals J := fun A =>
    ⟨{X | Nonempty (A.val.toFunctor.obj (op X))}, by
      constructor
      · intro X Y f hX
        obtain ⟨x⟩ := hX
        exact ⟨A.val.toFunctor.map f.op x⟩
      · intro X S hS h
        let x : Presieve.FamilyOfElements A.val.toFunctor S.arrows :=
          fun {Y} f hf => Classical.choice (h f hf)
        have hx : x.Compatible := by
          unfold Presieve.FamilyOfElements.Compatible
          intros
          apply Subtype.ext
          rfl
        obtain ⟨t, -, -⟩ := A.property S hS x hx
        exact ⟨t⟩⟩
  have hGF : Function.LeftInverse G F := by
    intro I
    apply Subtype.ext
    ext X
    constructor
    · intro h
      obtain ⟨t⟩ := h
      exact t.property
    · intro h
      exact ⟨⟨PUnit.unit, h⟩⟩
  have hFG : Function.LeftInverse F G := by
    intro A
    apply Subtype.ext
    ext X x
    constructor
    · intro h
      obtain ⟨⟨y, hy⟩⟩ := h
      have hxy : x = y := by
        cases x
        cases y
        rfl
      simpa only [hxy] using hy
    · intro hx
      exact ⟨⟨x, hx⟩⟩
  refine ⟨{ toFun := F
            invFun := G
            left_inv := hGF
            right_inv := hFG
            map_rel_iff' := ?_ }⟩
  intro I K
  constructor
  · intro h X hX
    exact h (op X) (a := PUnit.unit) hX
  · intro h X x hx
    exact h hx
