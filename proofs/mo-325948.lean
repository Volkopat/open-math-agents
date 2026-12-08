import OMAStatements.S_mo_325948

open OMA.S_mo_325948

theorem OMA.solution : type_of% @OMA.S_mo_325948.main := by
  intro S V instS instV g C δ br D E hgsymm hC hDt hEt hDg hEg
  dsimp only
  set A : V →+ V →+ V := E - D with hA
  have hA_symm (x y : V) : A x y = A y x := by
    rw [hA]
    change E x y - D x y = E y x - D y x
    calc
      E x y - D x y =
          (E x y - E y x) - (D x y - D y x) + (E y x - D y x) := by
            abel
      _ = br x y - br x y + (E y x - D y x) := by
            rw [hEt x y, hDt x y]
      _ = E y x - D y x := by
            abel
  have hcompat (x y z : V) :
      g (E x y) (C z) + g y (C (E x z)) =
        g (D x y) (C z) + g y (D x (C z)) := by
    calc
      g (E x y) (C z) + g y (C (E x z)) = δ x (g y (C z)) :=
        (hEg x y z).symm
      _ = g (D x y) (C z) + g y (D x (C z)) := hDg x y (C z)
  have hdiff (x y z : V) :
      g (A x y) (C z) + g y (C (A x z) - endDeriv D C x z) = 0 := by
    have hc := hcompat x y z
    simp only [hA, endDeriv, AddMonoidHom.sub_apply, map_sub]
    linear_combination hc
  have hkey (x y z : V) :
      g (C (A x y)) z + g (C (A x z)) y = g (endDeriv D C x y) z := by
    have h := hdiff x z y
    simp only [map_sub] at h
    rw [← hC (A x z) y, hgsymm z (C (A x y)),
      hgsymm z (endDeriv D C x y)] at h
    linear_combination h
  constructor
  · intro x y z
    have k1 := hkey x y z
    have k2 := hkey y x z
    have k3 := hkey z x y
    rw [hA_symm y x] at k2
    rw [hA_symm z x, hA_symm z y] at k3
    linear_combination k1 + k2 - k3
  · intro x y z w
    have hR :
        curvature E br x y z =
          curvature D br x y z +
            (D x (A y z) - A y (D x z) - A (D x y) z -
              (D y (A x z) - A x (D y z) - A (D y x) z) +
              (A x (A y z) - A y (A x z))) := by
      simp only [curvature, hA, AddMonoidHom.sub_apply, map_sub]
      rw [← hDt x y]
      simp only [map_sub, AddMonoidHom.sub_apply]
      abel
    rw [hR]
    simp only [map_add, map_sub, AddMonoidHom.add_apply,
      AddMonoidHom.sub_apply]
    abel
