import OMAStatements.S_mo_327931
import Mathlib

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_327931.main := by
  constructor
  · intro J _ _
    infer_instance
  · intro h
    let M := ModuleCat.of ℚ ℚ
    have hM : IsZero M := h
    have hid : (𝟙 M : M ⟶ M) = 0 := hM.eq_zero_of_src _
    have h1 := congrArg (fun f : M ⟶ M => f (1 : ℚ)) hid
    simp [M] at h1
