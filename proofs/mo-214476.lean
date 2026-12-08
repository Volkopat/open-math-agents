import OMAStatements.S_mo_214476

open OMA.S_mo_214476

theorem OMA.solution : type_of% @OMA.S_mo_214476.main := by
  intro n i j χ V _ _ D K L H E C B R hDK hDH hE hDL hR
  classical
  have hpair :
      (∑ k : Fin n, (if i = k then (1 : ℂ) else 0) *
        (if k = j then (1 : ℂ) else 0)) =
        if i = j then (1 : ℂ) else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, Finset.sum_eq_single i]
      · simp
      · intro k hk hki
        simp [hki, Ne.symm hki]
      · simp
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hik : i = k
      · subst k
        simp [hij]
      · simp [hik]
  have htrace : (∑ k, R k k) =
      ((n : ℂ) + 1) * (if i = j then 1 else 0) -
        ∑ k, ∑ m, C k m * B k m := by
    calc
      (∑ k, R k k) =
          ∑ k, ((if i = j then (1 : ℂ) else 0) +
            (if i = k then 1 else 0) * (if k = j then 1 else 0) -
              ∑ m, C k m * B k m) := by
        apply Finset.sum_congr rfl
        intro k hk
        simpa using hR k k
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hpair]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
  have hDE : D E =
      ((3 : ℂ) + n - χ / 12) * (if i = j then 1 else 0) -
        (((n : ℂ) + 1) * (if i = j then 1 else 0) -
          ∑ k, ∑ m, C k m * B k m) := by
    rw [hE]
    simp only [map_add, map_sub, map_smul, hDK, hDH, hDL, htrace,
      smul_eq_mul, add_zero]
  rw [map_smul, hDE]
  simp only [smul_eq_mul]
  ring
