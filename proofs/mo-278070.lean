import OMAStatements.S_mo_278070

open Filter Topology ENNReal

namespace OMA.Sol278070

open Classical in
noncomputable def ph (A : Set ℕ) : ℝ≥0∞ := if A.Nonempty then 1 else 0

lemma ph_empty : ph ∅ = 0 := by simp [ph]

lemma ph_mono : Monotone ph := by
  intro A B h
  unfold ph
  by_cases hA : A.Nonempty
  · have hB : B.Nonempty := hA.mono h
    simp [hA, hB]
  · simp [hA]

lemma ph_sub (A B : Set ℕ) : ph (A ∪ B) ≤ ph A + ph B := by
  unfold ph
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · simp only [hA, hB, if_true, Set.union_nonempty, true_or]
      exact le_self_add
    · simp [hA]
  · by_cases hB : B.Nonempty
    · simp [hA, hB]
    · simp [hA, hB]

lemma ph_tend (A : Set ℕ) : Tendsto (fun n : ℕ => ph (A ∩ Set.Iic n)) atTop (𝓝 (ph A)) := by
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop a] with n hn
    have : (A ∩ Set.Iic n).Nonempty := ⟨a, ha, hn⟩
    simp [ph, this, Set.nonempty_of_mem ha]
  · have : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    subst this
    simp [ph]

lemma tail_inf (B : Set ℕ) (h : B.Infinite) : OMA.S_mo_278070.tail ph B = 1 := by
  unfold OMA.S_mo_278070.tail
  apply le_antisymm
  · refine (iInf_le _ 0).trans ?_
    unfold ph
    split_ifs <;> simp
  · refine le_iInf fun n => ?_
    have : (B \ Set.Iic n).Nonempty := (h.diff (Set.finite_Iic n)).nonempty
    simp [ph, this]

lemma tail_fin (B : Set ℕ) (h : B.Finite) : OMA.S_mo_278070.tail ph B = 0 := by
  unfold OMA.S_mo_278070.tail
  obtain ⟨m, hm⟩ := h.bddAbove
  refine le_antisymm ((iInf_le _ m).trans ?_) bot_le
  have : B \ Set.Iic m = ∅ := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact fun hx => hm hx
  simp [this, ph_empty]

end OMA.Sol278070

open OMA.Sol278070 in
theorem OMA.solution : type_of% @OMA.S_mo_278070.main := by
  refine ⟨ph, ph_empty, ph_mono, ph_sub, ph_tend, Set.univ, ?_, ?_, ?_, ?_⟩
  · rw [tail_inf _ Set.infinite_univ]; exact one_pos
  · rw [tail_inf _ Set.infinite_univ]
    simp [ph]
  · simp [ph]
  · intro B _ ⟨h1, h2⟩
    rw [tail_inf _ Set.infinite_univ] at h2
    by_cases hB : B.Finite
    · rw [tail_fin B hB] at h1; exact lt_irrefl _ h1
    · rw [tail_inf B hB] at h2; exact lt_irrefl _ h2
