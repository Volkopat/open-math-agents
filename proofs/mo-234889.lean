import OMAStatements.S_mo_234889

open OMA.S_mo_234889

lemma ex_entries (r c : Fin 3 → ℝ) (a b c' d e f g h i : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc' : 0 ≤ c') (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i)
    (hr0 : a + b + c' = r 0) (hr1 : d + e + f = r 1) (hr2 : g + h + i = r 2)
    (hc0 : a + d + g = c 0) (hc1 : b + e + h = c 1) (hc2 : c' + f + i = c 2) :
    ∃ P : Fin 3 → Fin 3 → ℝ, (∀ k l, 0 ≤ P k l) ∧ (∀ k, ∑ l, P k l = r k) ∧
      (∀ l, ∑ k, P k l = c l) ∧ Delta P = d + g + h - b - c' - f := by
  refine ⟨![![a, b, c'], ![d, e, f], ![g, h, i]], ?_, ?_, ?_, ?_⟩
  · intro k l
    fin_cases k <;> fin_cases l <;> simpa
  · intro k
    fin_cases k <;> simp [Fin.sum_univ_three] <;> linarith
  · intro l
    fin_cases l <;> simp [Fin.sum_univ_three] <;> linarith
  · simp [Delta, Fin.sum_univ_three, Finset.sum_filter]
    ring

lemma delta_eq (P : Fin 3 → Fin 3 → ℝ) :
    Delta P = P 1 0 + P 2 0 + P 2 1 - P 0 1 - P 0 2 - P 1 2 := by
  simp [Delta, Fin.sum_univ_three, Finset.sum_filter]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_234889.main := by
  intro r c hr hc hsr hsc
  have hsr' : r 0 + r 1 + r 2 = 1 := by simpa [Fin.sum_univ_three] using hsr
  have hsc' : c 0 + c 1 + c 2 = 1 := by simpa [Fin.sum_univ_three] using hsc
  have hr0 := hr 0
  have hr1 := hr 1
  have hr2 := hr 2
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  have hU1 : min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) ≤
      c 0 - r 0 + r 2 :=
    le_trans (min_le_left _ _) (by have := min_le_left (r 2) (c 1); linarith)
  have hU2 : min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) ≤
      r 2 - c 2 + r 1 :=
    le_trans (min_le_right _ _) (by have := min_le_left (r 1) (c 0); linarith)
  have hU4 : min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) ≤
      r 2 - c 2 + c 0 :=
    le_trans (min_le_right _ _) (by have := min_le_right (r 1) (c 0); linarith)
  have key : ∃ P : Fin 3 → Fin 3 → ℝ, (∀ k l, 0 ≤ P k l) ∧ (∀ k, ∑ l, P k l = r k) ∧
      (∀ l, ∑ k, P k l = c l) ∧
      min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) ≤ Delta P := by
    rcases le_or_gt (r 0 + r 1) (c 0) with h1 | h1
    · obtain ⟨P, p1, p2, p3, p4⟩ := ex_entries r c (r 0) 0 0 (r 1) 0 0 (c 0 - r 0 - r 1) (c 1) (c 2)
        hr0 le_rfl le_rfl hr1 le_rfl le_rfl (by linarith) hc1 hc2
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      exact ⟨P, p1, p2, p3, by rw [p4]; linarith⟩
    rcases le_or_gt (c 0 + c 1) (r 1) with h2 | h2
    · obtain ⟨P, p1, p2, p3, p4⟩ := ex_entries r c 0 0 (r 0) (c 0) (c 1) (r 1 - c 0 - c 1) 0 0 (r 2)
        le_rfl le_rfl hr0 hc0 hc1 (by linarith) le_rfl le_rfl hr2
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      exact ⟨P, p1, p2, p3, by rw [p4]; linarith⟩
    rcases le_or_gt (r 1 + r 2) (c 1) with h3 | h3
    · obtain ⟨P, p1, p2, p3, p4⟩ := ex_entries r c (c 0) (c 1 - r 1 - r 2) (c 2) 0 (r 1) 0 0 (r 2) 0
        hc0 (by linarith) hc2 le_rfl hr1 le_rfl le_rfl hr2 le_rfl
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      exact ⟨P, p1, p2, p3, by rw [p4]; linarith⟩
    rcases le_or_gt (r 1) (c 0) with h4 | h4
    · rcases le_or_gt (c 1) (r 2) with h5 | h5
      · obtain ⟨P, p1, p2, p3, p4⟩ := ex_entries r c (c 0 - r 1) 0 (r 0 + r 1 - c 0) (r 1) 0 0 0
          (c 1) (r 2 - c 1)
          (by linarith) le_rfl (by linarith) hr1 le_rfl le_rfl le_rfl hc1 (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        exact ⟨P, p1, p2, p3, by rw [p4]; linarith⟩
      · obtain ⟨P, p1, p2, p3, p4⟩ := ex_entries r c (c 0 + c 1 - r 1 - r 2) 0 (c 2)
          (r 1 + r 2 - c 1) (c 1 - r 2) 0 0 (r 2) 0
          (by linarith) le_rfl hc2 (by linarith) (by linarith) le_rfl le_rfl hr2 le_rfl
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        exact ⟨P, p1, p2, p3, by rw [p4]; linarith⟩
    · rcases le_or_gt (r 1 + r 2) (c 0 + c 1) with h6 | h6
      · obtain ⟨P, p1, p2, p3, p4⟩ := ex_entries r c (c 0 + c 1 - r 1 - r 2) 0 (c 2)
          (r 1 + r 2 - c 1) (c 1 - r 2) 0 0 (r 2) 0
          (by linarith) le_rfl hc2 (by linarith) (by linarith) le_rfl le_rfl hr2 le_rfl
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        exact ⟨P, p1, p2, p3, by rw [p4]; linarith⟩
      · obtain ⟨P, p1, p2, p3, p4⟩ := ex_entries r c 0 0 (r 0) (c 0) (r 1 - c 0) 0 0
          (c 0 + c 1 - r 1) (r 1 + r 2 - c 0 - c 1)
          le_rfl le_rfl hr0 hc0 (by linarith) le_rfl le_rfl (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        exact ⟨P, p1, p2, p3, by rw [p4]; linarith⟩
  obtain ⟨P, p1, p2, p3, p4⟩ := key
  have hup : ∀ Q : Fin 3 → Fin 3 → ℝ, (∀ k l, 0 ≤ Q k l) → (∀ k, ∑ l, Q k l = r k) →
      (∀ l, ∑ k, Q k l = c l) →
      Delta Q ≤ min (c 0 - r 0 + min (r 2) (c 1)) (r 2 - c 2 + min (r 1) (c 0)) := by
    intro Q q1 q2 q3
    rw [delta_eq]
    have e0 := q2 0
    have e1 := q2 1
    have e2 := q2 2
    have f0 := q3 0
    have f1 := q3 1
    have f2 := q3 2
    simp only [Fin.sum_univ_three] at e0 e1 e2 f0 f1 f2
    have n := q1
    refine le_min ?_ ?_
    · have : Q 2 1 ≤ min (r 2) (c 1) := le_min (by linarith [n 2 0, n 2 2]) (by linarith [n 0 1, n 1 1])
      linarith [n 1 2]
    · have : Q 1 0 ≤ min (r 1) (c 0) := le_min (by linarith [n 1 1, n 1 2]) (by linarith [n 0 0, n 2 0])
      linarith [n 0 1]
  refine ⟨⟨P, p1, p2, p3, le_antisymm p4 (hup P p1 p2 p3)⟩, ?_⟩
  rintro x ⟨Q, q1, q2, q3, rfl⟩
  exact hup Q q1 q2 q3
