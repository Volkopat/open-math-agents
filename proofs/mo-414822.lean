import OMAStatements.S_mo_414822
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_414822

universe u v w z

theorem OMA.solution : type_of% @OMA.S_mo_414822.main := by
  intro C _ I K _ H
  let e : Operation K H ≃ H.obj (op (∏ᶜ K)) :=
    { toFun := fun t => t.val (∏ᶜ K) (Pi.π K)
      invFun := fun c =>
        ⟨fun X a => H.map (Pi.lift a).op c, by
          intro X Y f a
          change H.map (Pi.lift (fun i : I => f ≫ a i)).op c =
            H.map f.op (H.map (Pi.lift a).op c)
          have h : Pi.lift (fun i : I => f ≫ a i) = f ≫ Pi.lift a := by
            apply Pi.hom_ext
            intro i
            simp
          simp [h, op_comp]
        ⟩
      left_inv := by
        intro t
        apply Subtype.ext
        funext X a
        change H.map (Pi.lift a).op (t.val (∏ᶜ K) (Pi.π K)) = t.val X a
        have hnat := t.property X (∏ᶜ K) (Pi.lift a) (Pi.π K)
        have hfun : (fun i : I => Pi.lift a ≫ Pi.π K i) = a := by
          funext i
          exact Pi.lift_π a i
        rw [← hnat, hfun]
      right_inv := by
        intro c
        change H.map (Pi.lift (Pi.π K)).op c = c
        have h : Pi.lift (Pi.π K) = 𝟙 (∏ᶜ K) := by
          apply Pi.hom_ext
          intro i
          simp
        rw [h]
        simp
    }
  refine ⟨e, ?_, ?_⟩
  · intro t
    rfl
  · intro c X a
    rfl
