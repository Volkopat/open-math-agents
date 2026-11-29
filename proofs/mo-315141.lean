import OMAStatements.S_mo_315141



open OMA.S_mo_315141

theorem OMA.solution : type_of% @OMA.S_mo_315141.main := by
  have hsum : ∀ t : ℕ, (∑' y : ℕ, ‖e t y‖) = 1 := by
    intro t
    calc
      (∑' y : ℕ, ‖e t y‖) = ‖e t t‖ := tsum_eq_single t (by
        intro y hy
        have hty : t ≠ y := Ne.symm hy
        simp [e, hty])
      _ = 1 := by simp [e]
  have hsumSwap : ∀ y : ℕ, (∑' t : ℕ, ‖e t y‖) = 1 := by
    intro y
    calc
      (∑' t : ℕ, ‖e t y‖) = ‖e y y‖ := tsum_eq_single y (by
        intro t ht
        simp [e, ht])
      _ = 1 := by simp [e]
  have hnot : ¬ Summable (fun _ : ℕ => (1:ℝ)) := by
    intro h
    rw [summable_const_iff] at h
    exact one_ne_zero h
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    intro t
    simpa [Real.norm_eq_abs] using le_of_eq (hsum t)
  · refine ⟨1, ?_⟩
    intro y
    simpa [Real.norm_eq_abs] using le_of_eq (hsumSwap y)
  · intro p q _ hq h
    have hinner : ∀ t : ℕ, (∑' y : ℕ, Real.rpow ‖e t y‖ q) = 1 := by
      intro t
      have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
      calc
        (∑' y : ℕ, Real.rpow ‖e t y‖ q) = Real.rpow ‖e t t‖ q := tsum_eq_single t (by
          intro y hy
          have hty : t ≠ y := Ne.symm hy
          have h0 : Real.rpow 0 q = 0 := by
            simpa using Real.zero_rpow (ne_of_gt hqpos)
          simpa [e, hty] using h0)
        _ = 1 := by simp [e, Real.one_rpow]
    have hconst : (fun t : ℕ => Real.rpow (∑' y : ℕ, Real.rpow ‖e t y‖ q) (p / q)) = fun _ => (1:ℝ) := by
      funext t
      rw [hinner t]
      simp [Real.one_rpow]
    unfold MemLpLqFinite at h
    rw [hconst] at h
    exact hnot h
  · intro p _ h
    have hsSup : ∀ t : ℕ, sSup (Set.range (fun y : ℕ => ‖e t y‖)) = 1 := by
      intro t
      have hmem : (1:ℝ) ∈ Set.range (fun y : ℕ => ‖e t y‖) := by
        refine ⟨t, ?_⟩
        simp [e]
      have hle : ∀ x ∈ Set.range (fun y : ℕ => ‖e t y‖), x ≤ 1 := by
        rintro x ⟨y, rfl⟩
        by_cases h : t = y
        · simp [e, h]
        · simp [e, h]
      have hBdd : BddAbove (Set.range (fun y : ℕ => ‖e t y‖)) := ⟨1, hle⟩
      have hnon : (Set.range (fun y : ℕ => ‖e t y‖)).Nonempty := ⟨1, hmem⟩
      have h1 : sSup (Set.range (fun y : ℕ => ‖e t y‖)) ≤ 1 := csSup_le hnon hle
      have h2 : 1 ≤ sSup (Set.range (fun y : ℕ => ‖e t y‖)) := le_csSup hBdd hmem
      exact le_antisymm h1 h2
    have hconst : (fun t : ℕ => Real.rpow (sSup (Set.range (fun y : ℕ => ‖e t y‖))) p) = fun _ => (1:ℝ) := by
      funext t
      rw [hsSup t]
      simp [Real.one_rpow]
    unfold MemLpLInf at h
    rw [hconst] at h
    exact hnot h
