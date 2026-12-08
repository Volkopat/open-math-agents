import OMAStatements.S_mo_142829

open OMA.S_mo_142829

theorem OMA.solution : type_of% @OMA.S_mo_142829.main := by
  intro n hn b
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases hs with rfl | rfl
    · funext v
      rcases v with (⟨a, t⟩ | ⟨i, t⟩)
      · cases a <;> cases t <;>
          norm_num [A, u, Pi.smul_apply, smul_eq_mul]
      · simp [A, u, Pi.smul_apply, smul_eq_mul]
    · funext v
      rcases v with (⟨a, t⟩ | ⟨i, t⟩)
      · cases a <;> cases t <;>
          norm_num [A, u, Pi.smul_apply, smul_eq_mul]
      · simp [A, u, Pi.smul_apply, smul_eq_mul]
  · intro r x hr hx hAx
    have hr0 : r ≠ 0 := by
      intro hr0
      subst r
      norm_num at hr
    have hr2 : (1 : ℝ) < r ^ 2 := by
      have h_abs : (0 : ℝ) ≤ |r| := abs_nonneg r
      nlinarith [sq_abs r]
    have hzero : ∀ (i : Fin n) (t : Bool), x (.inr (i, t)) = 0 := by
      cases b with
      | false =>
          intro i t
          have h := congrFun hAx (.inr (i, t))
          change 0 = r * x (.inr (i, t)) at h
          exact (mul_eq_zero.mp h.symm).resolve_left hr0
      | true =>
          intro i t
          have h0 := congrFun hAx (.inr (i, t))
          have h1 := congrFun hAx (.inr (i, !t))
          simp [A, Pi.smul_apply, smul_eq_mul] at h0 h1
          have hfac : (r ^ 2 - 1) * x (.inr (i, t)) = 0 := by
            calc
              (r ^ 2 - 1) * x (.inr (i, t)) =
                  r * (r * x (.inr (i, t))) - x (.inr (i, t)) := by ring
              _ = r * x (.inr (i, !t)) - x (.inr (i, t)) := by rw [← h0]
              _ = x (.inr (i, t)) - x (.inr (i, t)) := by rw [← h1]
              _ = 0 := by ring
          have hcoef : r ^ 2 - 1 ≠ 0 := by nlinarith
          exact (mul_eq_zero.mp hfac).resolve_left hcoef
    have h00 := congrFun hAx (.inl (false, false))
    have h01 := congrFun hAx (.inl (false, true))
    have h10 := congrFun hAx (.inl (true, false))
    have h11 := congrFun hAx (.inl (true, true))
    simp [A, Pi.smul_apply, smul_eq_mul] at h00 h01 h10 h11
    have hff : x (.inl (false, false)) = x (.inl (false, true)) := by
      exact mul_left_cancel₀ hr0 (h00.symm.trans h01)
    have hgg : x (.inl (true, false)) = x (.inl (true, true)) := by
      exact mul_left_cancel₀ hr0 (h10.symm.trans h11)
    have hR1 : 2 * x (.inl (true, false)) = r * x (.inl (false, false)) := by
      rw [← h00, ← hgg]
      ring
    have hR2 : 2 * x (.inl (false, false)) = r * x (.inl (true, false)) := by
      rw [← h10, ← hff]
      ring
    have hf : x (.inl (false, false)) ≠ 0 := by
      intro hf
      have hg : x (.inl (true, false)) = 0 := by
        have h := hR1
        rw [hf] at h
        simp at h
        linarith
      apply hx
      funext v
      rcases v with (⟨a, t⟩ | ⟨i, t⟩)
      · cases a <;> cases t
        · exact hf
        · rw [← hff]
          exact hf
        · exact hg
        · rw [← hgg]
          exact hg
      · exact hzero i t
    have hfac : (r ^ 2 - 4) * x (.inl (false, false)) = 0 := by
      calc
        (r ^ 2 - 4) * x (.inl (false, false)) =
            r * (r * x (.inl (false, false))) - 4 * x (.inl (false, false)) := by
              ring
        _ = r * (2 * x (.inl (true, false))) - 4 * x (.inl (false, false)) := by
              rw [← hR1]
        _ = 2 * (r * x (.inl (true, false))) - 4 * x (.inl (false, false)) := by
              ring
        _ = 2 * (2 * x (.inl (false, false))) - 4 * x (.inl (false, false)) := by
              rw [← hR2]
        _ = 0 := by ring
    have hrsq : r ^ 2 = 4 := by
      have hcoef : r ^ 2 - 4 = 0 := (mul_eq_zero.mp hfac).resolve_right hf
      nlinarith
    have hr_cases : r = 2 ∨ r = -2 := by
      have hfactor : (r - 2) * (r + 2) = 0 := by
        nlinarith [hrsq]
      rcases mul_eq_zero.mp hfactor with h | h
      · left
        linarith
      · right
        linarith
    rcases hr_cases with hrval | hrval
    · have hgf : x (.inl (true, false)) = x (.inl (false, false)) := by
        rw [hrval] at hR1
        nlinarith
      refine ⟨1, Or.inl rfl, ?_, x (.inl (false, false)), ?_⟩
      · norm_num [hrval]
      · funext v
        rcases v with (⟨a, t⟩ | ⟨i, t⟩)
        · cases a <;> cases t
          · simp [u, Pi.smul_apply, smul_eq_mul]
          · simp [u, hff, Pi.smul_apply, smul_eq_mul]
          · simpa [u, Pi.smul_apply, smul_eq_mul] using hgf
          · simpa [u, Pi.smul_apply, smul_eq_mul] using hgg.symm.trans hgf
        · simp [u, hzero, Pi.smul_apply, smul_eq_mul]
    · have hgf : x (.inl (true, false)) = -x (.inl (false, false)) := by
        rw [hrval] at hR1
        nlinarith
      refine ⟨-1, Or.inr rfl, ?_, x (.inl (false, false)), ?_⟩
      · norm_num [hrval]
      · funext v
        rcases v with (⟨a, t⟩ | ⟨i, t⟩)
        · cases a <;> cases t
          · simp [u, Pi.smul_apply, smul_eq_mul]
          · simp [u, hff, Pi.smul_apply, smul_eq_mul]
          · simpa [u, Pi.smul_apply, smul_eq_mul] using hgf
          · simpa [u, Pi.smul_apply, smul_eq_mul] using hgg.symm.trans hgf
        · simp [u, hzero, Pi.smul_apply, smul_eq_mul]
  · let i : Fin n := ⟨0, hn⟩
    let v0 : V n := .inr (i, false)
    let v1 : V n := .inr (i, true)
    let x : V n → ℝ := Pi.single v0 1
    refine ⟨x, ?_, ?_⟩
    · rw [Finset.sum_eq_single v0]
      · simp [x]
      · intro w _hw hne
        simp [x, hne]
      · simp
    · have hdev (v : V n) :
          (A n b x v - (A n false x v + A n true x v) / 2) ^ 2 =
            match v with
            | .inl _ => 0
            | .inr (j, t) => (x (.inr (j, !t))) ^ 2 / 4 := by
        cases b <;> rcases v with (⟨a, t⟩ | ⟨j, t⟩) <;>
          simp [A] <;> ring
      rw [Finset.sum_eq_single v1]
      · rw [hdev]
        simp [x, v0, v1]
      · intro w _hw hne
        rw [hdev]
        cases w with
        | inl p => rfl
        | inr p =>
            rcases p with ⟨j, t⟩
            cases t
            · simp [x, v0]
            · have hji : j ≠ i := by
                intro hji
                apply hne
                simp [v1, hji]
              simp [x, v0, hji]
      · simp
