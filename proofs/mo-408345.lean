import OMAStatements.S_mo_408345
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_408345.main := by
  intro C D _ _ F U adj
  constructor
  · intro A A' B B' i r j s
    constructor
    · intro h
      have h' := congrArg (adj.homEquiv A B').symm h
      simpa only [adj.homEquiv_naturality_right_symm,
        adj.homEquiv_naturality_left_symm] using h'
    · intro h
      have h' := congrArg (adj.homEquiv A B') h
      rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_left] at h'
      simpa only [Equiv.apply_symm_apply] using h'
  · constructor
    · intro h X
      constructor
      intro Z a b hab
      apply h a b
      apply (adj.homEquiv Z (F.obj X)).injective
      calc
        adj.homEquiv Z (F.obj X) (F.map a) = a ≫ adj.unit.app X := by
          rw [adj.homEquiv_unit]
          simp
        _ = b ≫ adj.unit.app X := hab
        _ = adj.homEquiv Z (F.obj X) (F.map b) := by
          rw [adj.homEquiv_unit]
          simp
    · intro h X Y f g hfg
      apply (h Y).right_cancellation
      calc
        f ≫ adj.unit.app Y = adj.unit.app X ≫ U.map (F.map f) := by
          simp
        _ = adj.unit.app X ≫ U.map (F.map g) := by rw [hfg]
        _ = g ≫ adj.unit.app Y := by
          simp
