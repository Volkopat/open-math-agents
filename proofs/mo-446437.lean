import OMAStatements.S_mo_446437

open Polynomial

theorem mo446437_solv_perm_fin3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
  have : Group.IsSolvable (alternatingGroup (Fin 3)) :=
    Group.isSolvable_of_comm (by decide)
  exact Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype
    (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) (by
      intro g hg
      exact ⟨⟨g, hg⟩, rfl⟩)

theorem mo446437_solv_perm_fin (n : ℕ) (hn : n ≤ 3) : Group.IsSolvable (Equiv.Perm (Fin n)) := by
  interval_cases n
  · exact inferInstance
  · exact inferInstance
  · exact Group.isSolvable_of_comm (by decide)
  · exact mo446437_solv_perm_fin3

theorem mo446437_solv_perm (X : Type) [Fintype X] (h : Fintype.card X ≤ 3) :
    Group.IsSolvable (Equiv.Perm X) := by
  have := mo446437_solv_perm_fin _ h
  exact Group.isSolvable_of_isSolvable_injective
    (f := (Fintype.equivFin X).permCongrHom.toMonoidHom)
    (Fintype.equivFin X).permCongrHom.injective

theorem mo446437_gal_le3 (p : ℚ[X]) (hp : p.natDegree ≤ 3) : Group.IsSolvable p.Gal := by
  classical
  have : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) := ⟨SplittingField.splits p⟩
  have hinj := Gal.galActionHom_injective p p.SplittingField
  have hcard : Fintype.card (p.rootSet p.SplittingField) ≤ 3 := by
    have h1 := Polynomial.ncard_rootSet_le p p.SplittingField
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h1
    omega
  have := mo446437_solv_perm _ hcard
  exact Group.isSolvable_of_isSolvable_injective hinj

theorem mo446437_split (q r : ℚ[X]) (hq : q.natDegree ≤ 3) (hr : r.natDegree ≤ 3) :
    Group.IsSolvable (q * r).Gal :=
  gal_mul_isSolvable (mo446437_gal_le3 q hq) (mo446437_gal_le3 r hr)

theorem mo446437_deg2 (a b : ℚ) : (X ^ 2 + C a * X + C b : ℚ[X]).natDegree ≤ 3 := by
  compute_degree
  all_goals norm_num

theorem mo446437_deg3 (a b c : ℚ) : (X ^ 3 + C a * X ^ 2 + C b * X + C c : ℚ[X]).natDegree ≤ 3 := by
  compute_degree

theorem OMA.solution : type_of% @OMA.S_mo_446437.main := by
  refine ⟨?_, ?_, ?_⟩
  · have e : ((X ^ 2 + 20) ^ 2 * (X - 5) - (-(640320 ^ 3) - 1728) : ℚ[X]) =
        (X ^ 2 + C 1881 * X + C 9280874) *
          (X ^ 3 + C (-1886) * X ^ 2 + C (-5733268) * X + C 28288005272) := by
      simp only [map_neg, map_ofNat]
      ring
    rw [e]
    exact mo446437_split _ _ (mo446437_deg2 _ _) (mo446437_deg3 _ _ _)
  · have e : (X * (X - 5) ^ 4 - 396 ^ 4 : ℚ[X]) =
        (X ^ 2 + C (-82) * X + C 14641) *
          (X ^ 3 + C 62 * X ^ 2 + C (-9407) * X + C (-1679616)) := by
      simp only [map_neg, map_ofNat]
      ring
    rw [e]
    exact mo446437_split _ _ (mo446437_deg2 _ _) (mo446437_deg3 _ _ _)
  · have e : (X ^ 3 * (X - 5) ^ 2 - (-(300 ^ 3)) : ℚ[X]) =
        (X ^ 2 + C 15 * X + C 900) *
          (X ^ 3 + C (-25) * X ^ 2 + C (-500) * X + C 30000) := by
      simp only [map_neg, map_ofNat]
      ring
    rw [e]
    exact mo446437_split _ _ (mo446437_deg2 _ _) (mo446437_deg3 _ _ _)
