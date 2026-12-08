import OMAStatements.S_mo_338595

open OMA.S_mo_338595
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_338595.main := by
  intro X instX G instG P Q o connected p q holonomy
  classical
  let c : (y : X) → (o ⟶ y) := fun y => Classical.choice (connected y)
  let PE : (y : X) → G ≃ P.F y := fun y =>
    Equiv.ofBijective (P.act (P.move (c y) p)) (P.principal _)
  let QE : (y : X) → G ≃ Q.F y := fun y =>
    Equiv.ofBijective (Q.act (Q.move (c y) q)) (Q.principal _)
  let e : (y : X) → P.F y ≃ Q.F y := fun y =>
    (PE y).symm.trans (QE y)
  have he (y : X) (g : G) :
      e y (P.act (P.move (c y) p) g) =
        Q.act (Q.move (c y) q) g := by
    simp [e, PE, QE]
  have key (y : X) (a : o ⟶ y) (g : G) :
      e y (P.act (P.move a p) g) = Q.act (Q.move a q) g := by
    obtain ⟨k, hk⟩ :=
      (P.principal (P.move (c y) p)).2 (P.move a p)
    have hP : P.move a p = P.act (P.move (c y) p) k := hk.symm
    have hPo :
        P.move (a ≫ CategoryTheory.inv (c y)) p = P.act p k := by
      calc
        P.move (a ≫ CategoryTheory.inv (c y)) p =
            P.move (CategoryTheory.inv (c y)) (P.move a p) :=
          P.comp a (CategoryTheory.inv (c y)) p
        _ = P.move (CategoryTheory.inv (c y))
            (P.act (P.move (c y) p) k) := by rw [hP]
        _ = P.act
            (P.move (CategoryTheory.inv (c y)) (P.move (c y) p)) k :=
          P.equivariant _ _ _
        _ = P.act p k := by
          rw [← P.comp]
          simp [P.ident]
    have hQo :
        Q.move (a ≫ CategoryTheory.inv (c y)) q = Q.act q k :=
      (holonomy (a ≫ CategoryTheory.inv (c y)) k).mp hPo
    have hQ : Q.move a q = Q.act (Q.move (c y) q) k := by
      calc
        Q.move a q =
            Q.move (c y) (Q.move (a ≫ CategoryTheory.inv (c y)) q) := by
          rw [← Q.comp]
          simp
        _ = Q.move (c y) (Q.act q k) := by rw [hQo]
        _ = Q.act (Q.move (c y) q) k := Q.equivariant _ _ _
    calc
      e y (P.act (P.move a p) g) =
          e y (P.act (P.act (P.move (c y) p) k) g) := by rw [hP]
      _ = e y (P.act (P.move (c y) p) (k * g)) := by rw [P.assoc]
      _ = Q.act (Q.move (c y) q) (k * g) := he y (k * g)
      _ = Q.act (Q.act (Q.move (c y) q) k) g :=
        (Q.assoc _ k g).symm
      _ = Q.act (Q.move a q) g := by rw [← hQ]
  have hbase : e o p = q := by
    simpa [P.ident, P.unit, Q.ident, Q.unit] using
      key o (𝟙 o) (1 : G)
  have hequiv : ∀ y (a : P.F y) g,
      e y (P.act a g) = Q.act (e y a) g := by
    intro y b g
    obtain ⟨k, rfl⟩ := (P.principal (P.move (c y) p)).2 b
    calc
      e y (P.act (P.act (P.move (c y) p) k) g) =
          e y (P.act (P.move (c y) p) (k * g)) := by rw [P.assoc]
      _ = Q.act (Q.move (c y) q) (k * g) := he y (k * g)
      _ = Q.act (Q.act (Q.move (c y) q) k) g :=
        (Q.assoc _ k g).symm
      _ = Q.act (e y (P.act (P.move (c y) p) k)) g := by rw [he y k]
  have htrans : ∀ x y (a : x ⟶ y) b,
      e y (P.move a b) = Q.move a (e x b) := by
    intro x y a b
    obtain ⟨k, rfl⟩ := (P.principal (P.move (c x) p)).2 b
    calc
      e y (P.move a (P.act (P.move (c x) p) k)) =
          e y (P.act (P.move a (P.move (c x) p)) k) := by
        rw [P.equivariant]
      _ = e y (P.act (P.move (c x ≫ a) p) k) := by rw [← P.comp]
      _ = Q.act (Q.move (c x ≫ a) q) k := key y (c x ≫ a) k
      _ = Q.act (Q.move a (Q.move (c x) q)) k := by rw [Q.comp]
      _ = Q.move a (Q.act (Q.move (c x) q) k) :=
        (Q.equivariant a (Q.move (c x) q) k).symm
      _ = Q.move a (e x (P.act (P.move (c x) p) k)) := by rw [he x k]
  refine ⟨e, ⟨hbase, hequiv, htrans⟩, ?_⟩
  intro d hd
  rcases hd with ⟨hd0, hde, hdt⟩
  funext y
  apply Equiv.ext
  intro b
  obtain ⟨k, rfl⟩ := (P.principal (P.move (c y) p)).2 b
  have hdy : d y (P.move (c y) p) = Q.move (c y) q := by
    calc
      d y (P.move (c y) p) = Q.move (c y) (d o p) :=
        hdt o y (c y) p
      _ = Q.move (c y) q := by rw [hd0]
  calc
    d y (P.act (P.move (c y) p) k) =
        Q.act (d y (P.move (c y) p)) k := hde y _ k
    _ = Q.act (Q.move (c y) q) k := by rw [hdy]
    _ = e y (P.act (P.move (c y) p) k) := (he y k).symm
