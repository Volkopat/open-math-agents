import OMAStatements.S_mo_149397

open OMA.S_mo_149397

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t ht
  by_contra h
  push Not at h
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsum : (∑ i, X i) < ∑ _i : Fin n, t :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : t * (n : ℝ) ≤ ∑ i, X i := (le_div_iff₀ hnR).mp ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hlt : (∑ i, X i) < t * (n : ℝ) := by
    simpa [mul_comm] using hsum
  exact (not_lt_of_ge hle) hlt
