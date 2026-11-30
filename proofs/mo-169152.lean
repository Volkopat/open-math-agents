import OMAStatements.S_mo_169152
import Mathlib


open CategoryTheory
open CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_169152.main := by
  intro C _ A B Cobj X P f g xA xB pA pB hX hP σ χ hσA hσB hχA hχB
  have h1 : σ ≫ χ = 𝟙 X := by
    apply hX.hom_ext
    · simp only [Category.assoc, hχA, hσA, Category.id_comp]
    · simp only [Category.assoc, hχB, hσB, Category.id_comp]
  have h2 : χ ≫ σ = 𝟙 P := by
    apply hP.hom_ext
    · simp only [Category.assoc, hσA, hχA, Category.id_comp]
    · simp only [Category.assoc, hσB, hχB, Category.id_comp]
  exact ⟨Iso.mk σ χ h1 h2, rfl, rfl⟩
