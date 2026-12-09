import OMAStatements.S_mo_30176

open OMA.S_mo_30176

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_30176.main) := by
  intro h
  let _ : LieRing ℚ := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra
  have hb : ∀ x y : ℚ, ⁅x, y⁆ = (0 : ℚ) := fun x y => by
    rw [Ring.lie_def]; ring
  obtain ⟨U, hR, hA, hF, i, hi, hu⟩ := h ℚ (LinearMap.mul ℚ ℚ)
    (fun x y => by simp [mul_comm])
    (fun x hx => by simpa using hx 1)
    (fun x y z => by simp [hb])
  set d := Module.finrank ℚ U with hd
  let a : Fin (d + 1) → ℚ := fun j => (j : ℕ)
  let f : ℚ →ₗ[ℚ] (Fin (d + 1) → ℚ) := LinearMap.toSpanSingleton ℚ _ a
  obtain ⟨g, hg, -⟩ := hu (Fin (d + 1) → ℚ) f (fun x y => by
    rw [hb]
    simp [mul_comm])
  obtain ⟨u, hu1⟩ : ∃ u : U, u = i 1 := ⟨_, rfl⟩
  have hint : IsIntegral ℚ u := Algebra.IsIntegral.isIntegral _
  have hmin := minpoly.aeval ℚ u
  have h1 : g u = a := by
    rw [hu1, hg]; simp [f]
  have h2 : Polynomial.aeval a (minpoly ℚ u) = 0 := by
    rw [← h1, Polynomial.aeval_algHom_apply, hmin, map_zero]
  have hdeg : (minpoly ℚ u).natDegree ≤ d := minpoly.natDegree_le _
  have hz : minpoly ℚ u = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (minpoly ℚ u)
      (f := fun j : Fin (d + 1) => ((j : ℕ) : ℚ)) ?_ ?_ ?_
    · intro j k hjk
      exact Fin.ext (by simpa using hjk)
    · intro j
      have := congrFun h2 j
      simpa [a, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
    · simpa using Nat.lt_succ_of_le hdeg
  exact minpoly.ne_zero hint hz
