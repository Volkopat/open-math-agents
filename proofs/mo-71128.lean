import OMAStatements.S_mo_71128

open OMA.S_mo_71128

theorem run_append {S O : Type} (step : S → O → S) (s : S) (σ τ : List O) :
    run step s (σ ++ τ) = run step (run step s σ) τ := by
  induction σ generalizing s with
  | nil => rfl
  | cons o l ih => exact ih (step s o)

theorem tot_append {S O : Type} (step : S → O → S) (g : S → O → ℝ) (s : S) (σ τ : List O) :
    tot step g s (σ ++ τ) = tot step g s σ + tot step g (run step s σ) τ := by
  induction σ generalizing s with
  | nil => simp [tot, run]
  | cons o l ih =>
    simp only [List.cons_append, tot, run]
    rw [ih (step s o)]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_71128.main := by
  intro S O step cost b s0 _ h
  classical
  let T : S → Set ℝ := fun s => {x | ∃ τ : List O, x = tot step cost s τ - tot step b s τ}
  have hbdd : ∀ s, (∃ l : List O, run step s0 l = s) → BddAbove (T s) := by
    rintro s ⟨σ, hσ⟩
    refine ⟨tot step b s0 σ - tot step cost s0 σ, ?_⟩
    rintro x ⟨τ, rfl⟩
    have h1 := h (σ ++ τ)
    rw [tot_append, tot_append, hσ] at h1
    linarith
  refine ⟨fun s => if (∃ l : List O, run step s0 l = s) then sSup (T s) else 0, ?_, ?_, ?_⟩
  · intro s
    by_cases hs : ∃ l : List O, run step s0 l = s
    · simp only [hs, if_true]
      apply le_csSup (hbdd s hs)
      exact ⟨[], by simp [tot]⟩
    · simp [hs]
  · have hr : ∃ l : List O, run step s0 l = s0 := ⟨[], rfl⟩
    simp only [hr, if_true]
    apply le_antisymm
    · apply csSup_le (show (T s0).Nonempty from ⟨0, [], by simp [tot]⟩)
      rintro x ⟨τ, rfl⟩
      have := h τ
      linarith
    · apply le_csSup (hbdd s0 hr)
      exact ⟨[], by simp [tot]⟩
  · intro s hs o
    have hs' : ∃ l : List O, run step s0 l = step s o := by
      obtain ⟨l, hl⟩ := hs
      refine ⟨l ++ [o], ?_⟩
      rw [run_append, hl]
      rfl
    simp only [hs, hs', if_true]
    have : sSup (T (step s o)) ≤ b s o + sSup (T s) - cost s o := by
      apply csSup_le (show (T (step s o)).Nonempty from ⟨0, [], by simp [tot]⟩)
      rintro x ⟨τ, rfl⟩
      have hle : tot step cost s (o :: τ) - tot step b s (o :: τ) ≤ sSup (T s) :=
        le_csSup (hbdd s hs) ⟨o :: τ, rfl⟩
      simp only [tot] at hle
      linarith
    linarith
