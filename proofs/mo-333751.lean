import OMAStatements.S_mo_333751

open OMA.S_mo_333751

theorem OMA.solution : type_of% @OMA.S_mo_333751.main := by
  intro k _ G _ _ V _ _ _ _
  refine ⟨?_, ?_⟩
  · let e : (V →ₗ⁅k,G⁆ G) ≃ Lift k G V :=
      { toFun := fun f =>
          ⟨f.toLinearMap.comp (LinearMap.snd k G V), by
            constructor
            · intro x
              change f (0 : V) = 0
              exact map_zero f
            · intro x y m n
              change f (⁅x, n⁆ - ⁅y, m⁆) = ⁅x, f n⁆ - ⁅y, f m⁆
              rw [map_sub, LieModuleHom.map_lie, LieModuleHom.map_lie]⟩
        invFun := fun d =>
          { toLinearMap :=
              { toFun := fun m => d.val (0, m)
                map_add' := by
                  intro m n
                  simpa using d.val.map_add (0, m) (0, n)
                map_smul' := by
                  intro c m
                  simpa using d.val.map_smul c (0, m) }
            map_lie' := by
              intro x m
              have h := d.property.2 x 0 0 m
              simpa [d.property.1] using h }
        left_inv := by
          intro f
          ext m
          rfl
        right_inv := by
          intro d
          apply Subtype.ext
          apply LinearMap.ext
          rintro ⟨x, m⟩
          change d.val (0, m) = d.val (x, m)
          calc
            d.val (0, m) = d.val (x, 0) + d.val (0, m) := by
              simp [d.property.1]
            _ = d.val ((x, 0) + (0, m)) :=
              (d.val.map_add (x, 0) (0, m)).symm
            _ = d.val (x, m) := by simp }
    refine ⟨e, ?_⟩
    intro f x m
    rfl
  · intro x y z
    exact leibniz_lie x y z
