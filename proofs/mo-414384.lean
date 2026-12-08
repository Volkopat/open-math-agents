import OMAStatements.S_mo_414384

open OMA.S_mo_414384

def ev (v : ℕ → Prop) : Form → Prop
  | Form.var n => v n
  | Form.top => True
  | Form.bot => False
  | Form.neg A => ¬ ev v A
  | Form.disj A B => ev v A ∨ ev v B
  | Form.conj A B => ev v A ∧ ev v B

def Sat (v : ℕ → Prop) (Γ Δ : List Form) : Prop :=
  (∀ A ∈ Γ, ev v A) → ∃ B ∈ Δ, ev v B

theorem sound {Γ Δ : List Form} (h : Deriv Γ Δ) (v : ℕ → Prop) : Sat v Γ Δ := by
  induction h with
  | ax_bot =>
    intro hg
    exact absurd (hg Form.bot (by simp)) (by simp [ev])
  | ax_top => intro _; exact ⟨Form.top, by simp, by simp [ev]⟩
  | ax_atom n => intro hg; exact ⟨Form.var n, by simp, hg _ (by simp)⟩
  | wl A _ ih =>
    intro hg
    exact ih (fun B hB => hg B (List.mem_cons_of_mem _ hB))
  | wr A _ ih =>
    intro hg
    obtain ⟨B, hB, hb⟩ := ih hg
    exact ⟨B, by simp [hB], hb⟩
  | xl A B _ ih =>
    intro hg
    apply ih
    intro C hC
    apply hg
    simp only [List.mem_append, List.mem_cons] at hC ⊢
    tauto
  | xr A B _ ih =>
    intro hg
    obtain ⟨C, hC, hc⟩ := ih hg
    refine ⟨C, ?_, hc⟩
    simp only [List.mem_append, List.mem_cons] at hC ⊢
    tauto
  | cl A _ ih =>
    intro hg
    apply ih
    intro C hC
    apply hg
    simp only [List.mem_cons] at hC ⊢
    tauto
  | cr A _ ih =>
    intro hg
    obtain ⟨C, hC, hc⟩ := ih hg
    refine ⟨C, ?_, hc⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC ⊢
    tauto
  | negl A _ ih =>
    intro hg
    obtain ⟨C, hC, hc⟩ := ih (fun B hB => hg B (List.mem_cons_of_mem _ hB))
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · exact ⟨C, hC, hc⟩
    · exact absurd (hg (Form.neg C) (by simp)) (by simpa [ev] using hc)
  | negr A _ ih =>
    intro hg
    by_cases hA : ev v A
    · obtain ⟨C, hC, hc⟩ := ih (by
        intro B hB
        simp only [List.mem_cons] at hB
        rcases hB with rfl | hB
        · exact hA
        · exact hg B hB)
      exact ⟨C, by simp [hC], hc⟩
    · exact ⟨Form.neg A, by simp, hA⟩
  | conjl A B _ ih =>
    intro hg
    have h1 : ev v A ∧ ev v B := hg (Form.conj A B) (by simp)
    apply ih
    intro C hC
    simp only [List.mem_cons] at hC
    rcases hC with rfl | rfl | hC
    · exact h1.1
    · exact h1.2
    · exact hg C (List.mem_cons_of_mem _ hC)
  | conjr A B _ _ ih1 ih2 =>
    intro hg
    obtain ⟨C, hC, hc⟩ := ih1 hg
    obtain ⟨D, hD, hd⟩ := ih2 hg
    simp only [List.mem_append, List.mem_singleton] at hC hD
    rcases hC with hC | rfl
    · exact ⟨C, by simp [hC], hc⟩
    · rcases hD with hD | rfl
      · exact ⟨D, by simp [hD], hd⟩
      · exact ⟨Form.conj C D, by simp, hc, hd⟩
  | @disjl G D A B _ _ ih1 ih2 =>
    intro hg
    have h1 : ev v A ∨ ev v B := hg (Form.disj A B) (by simp)
    have hr : ∀ C ∈ G, ev v C := fun C hC => hg C (List.mem_cons_of_mem _ hC)
    rcases h1 with h1 | h1
    · apply ih1
      intro C hC
      simp only [List.mem_cons] at hC
      rcases hC with rfl | hC
      · exact h1
      · exact hr C hC
    · apply ih2
      intro C hC
      simp only [List.mem_cons] at hC
      rcases hC with rfl | hC
      · exact h1
      · exact hr C hC
  | disjr A B _ ih =>
    intro hg
    obtain ⟨C, hC, hc⟩ := ih hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with hC | rfl | rfl
    · exact ⟨C, by simp [hC], hc⟩
    · exact ⟨Form.disj C B, by simp, Or.inl hc⟩
    · exact ⟨Form.disj A C, by simp, Or.inr hc⟩
  | cut A _ _ ih1 ih2 =>
    intro hg
    obtain ⟨C, hC, hc⟩ := ih1 hg
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with hC | rfl
    · exact ⟨C, hC, hc⟩
    · apply ih2
      intro B hB
      simp only [List.mem_cons] at hB
      rcases hB with rfl | hB
      · exact hc
      · exact hg B hB

theorem OMA.solution : type_of% @OMA.S_mo_414384.main := by
  intro h
  obtain ⟨B, hB, _⟩ := sound h (fun _ => True) (by simp)
  simp at hB
