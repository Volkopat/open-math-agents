import OMAStatements.S_mo_409505

open OMA.S_mo_409505
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_409505.main := by
  intro C inst t e hcongr hassoc hunit hcomm
  let _ := inst
  let m : CommMonoid (Quotient (isoRel C)) :=
    { mul := fun x y =>
        Quotient.liftOn₂ x y (fun A B => cl (t A B)) (by
          intro A B A' B' hA hB
          exact Quotient.sound (hcongr hA hB))
      one := cl e
      mul_assoc := by
        intro x y z
        induction x using Quotient.inductionOn with
        | _ A =>
          induction y using Quotient.inductionOn with
          | _ B =>
            induction z using Quotient.inductionOn with
            | _ D =>
              exact Quotient.sound (hassoc A B D)
      one_mul := by
        intro x
        induction x using Quotient.inductionOn with
        | _ A => exact Quotient.sound (hunit A)
      mul_one := by
        intro x
        induction x using Quotient.inductionOn with
        | _ A =>
          obtain ⟨f⟩ := hcomm A e
          obtain ⟨g⟩ := hunit A
          exact Quotient.sound ⟨f.trans g⟩
      mul_comm := by
        intro x y
        induction x using Quotient.inductionOn with
        | _ A =>
          induction y using Quotient.inductionOn with
          | _ B => exact Quotient.sound (hcomm A B) }
  refine ⟨m, ?_⟩
  let _ := m
  dsimp only
  have hone : (1 : Quotient (isoRel C)) = cl e := rfl
  have hmul (A B : C) : cl A * cl B = cl (t A B) := rfl
  have unit_iff (A : C) :
      IsUnit (cl A) ↔ ∃ B, Nonempty (t A B ≅ e) := by
    constructor
    · intro hA
      obtain ⟨x, hx⟩ := isUnit_iff_exists_inv.mp hA
      revert hx
      induction x using Quotient.inductionOn with
      | _ B =>
        intro hx
        exact ⟨B, Quotient.exact hx⟩
    · rintro ⟨B, ⟨f⟩⟩
      apply isUnit_iff_exists_inv.mpr
      exact ⟨cl B, Quotient.sound ⟨f⟩⟩
  have factor_iff (A D : C) :
      cl A ∣ cl D ↔ ∃ B, Nonempty (D ≅ t A B) := by
    constructor
    · rintro ⟨x, hx⟩
      revert hx
      induction x using Quotient.inductionOn with
      | _ B =>
        intro hx
        exact ⟨B, Quotient.exact hx⟩
    · rintro ⟨B, hB⟩
      exact ⟨cl B, Quotient.sound hB⟩
  refine ⟨hone, hmul, unit_iff, factor_iff, ?_, ?_⟩
  · intro P
    constructor
    · intro hP
      refine ⟨fun h => hP.1 ((unit_iff P).mpr h), ?_⟩
      intro A B hAB
      have heq : cl P = cl A * cl B := by
        change cl P = cl (t A B)
        exact Quotient.sound hAB
      rcases hP.2 heq with hA | hB
      · exact Or.inl ((unit_iff A).mp hA)
      · exact Or.inr ((unit_iff B).mp hB)
    · intro hP
      refine ⟨fun h => hP.1 ((unit_iff P).mp h), ?_⟩
      intro x y hxy
      revert hxy
      induction x using Quotient.inductionOn with
      | _ A =>
        induction y using Quotient.inductionOn with
        | _ B =>
          intro hxy
          have hAB : Nonempty (P ≅ t A B) := Quotient.exact hxy
          rcases hP.2 A B hAB with hA | hB
          · exact Or.inl ((unit_iff A).mpr hA)
          · exact Or.inr ((unit_iff B).mpr hB)
  · intro P
    constructor
    · intro hP
      refine ⟨fun h => hP.1 ((unit_iff P).mpr h), ?_⟩
      intro A B hAB
      have hd : cl P ∣ cl A * cl B := by
        change cl P ∣ cl (t A B)
        exact (factor_iff P (t A B)).mpr hAB
      rcases hP.2 (cl A) (cl B) hd with hA | hB
      · exact Or.inl ((factor_iff P A).mp hA)
      · exact Or.inr ((factor_iff P B).mp hB)
    · intro hP
      refine ⟨fun h => hP.1 ((unit_iff P).mp h), ?_⟩
      intro x y hxy
      revert hxy
      induction x using Quotient.inductionOn with
      | _ A =>
        induction y using Quotient.inductionOn with
        | _ B =>
          intro hxy
          have hd : cl P ∣ cl (t A B) := by
            change cl P ∣ cl A * cl B at hxy
            exact hxy
          rcases hP.2 A B ((factor_iff P (t A B)).mp hd) with hA | hB
          · exact Or.inl ((factor_iff P A).mpr hA)
          · exact Or.inr ((factor_iff P B).mpr hB)
