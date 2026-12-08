import OMAStatements.S_mo_413523

open OMA.S_mo_413523

def idxF (n : ℕ) (i j : Fin (n + 1)) (k : Fin (j.val - i.val - 1)) : Fin (n + 1) :=
  ⟨i.val + 1 + k.val, by have := k.2; have := j.2; omega⟩

lemma idxF_inj (n : ℕ) (i j : Fin (n + 1)) (k l : Fin (j.val - i.val - 1))
    (h : idxF n i j k = idxF n i j l) : k = l := by
  have := congrArg Fin.val h
  simp only [idxF] at this
  exact Fin.ext (by omega)

def toF (n : ℕ) (i j : Fin (n + 1)) (I : P n i j) : Fin (j.val - i.val - 1) → Bool :=
  fun k => decide (idxF n i j k ∈ I.1)

def ofF (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) (f : Fin (j.val - i.val - 1) → Bool) :
    P n i j :=
  ⟨Finset.univ.filter (fun x => x = i ∨ x = j ∨ ∃ k, f k = true ∧ idxF n i j k = x), by
    classical
    refine ⟨by simp, by simp, ?_⟩
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨k, _, rfl⟩
    · exact ⟨le_refl _, hij⟩
    · exact ⟨hij, le_refl _⟩
    · have := k.2
      simp only [idxF, Fin.le_def]
      omega⟩

lemma mem_ofF (n : ℕ) (i j : Fin (n + 1)) (hij : i ≤ j) (f : Fin (j.val - i.val - 1) → Bool)
    (x : Fin (n + 1)) :
    x ∈ (ofF n i j hij f).1 ↔ x = i ∨ x = j ∨ ∃ k, f k = true ∧ idxF n i j k = x := by
  simp [ofF]

theorem OMA.solution : type_of% @OMA.S_mo_413523.main := by
  intro n i j hij
  refine ⟨
    { toFun := toF n i j
      invFun := ofF n i j hij
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }⟩
  · rintro ⟨I, hi, hj, hI⟩
    apply Subtype.ext
    ext x
    rw [mem_ofF]
    constructor
    · rintro (rfl | rfl | ⟨k, hk, rfl⟩)
      · exact hi
      · exact hj
      · simpa [toF] using hk
    · intro hx
      obtain ⟨h1, h2⟩ := hI x hx
      by_cases e1 : x = i
      · exact Or.inl e1
      by_cases e2 : x = j
      · exact Or.inr (Or.inl e2)
      right; right
      have h1' : i.val < x.val := lt_of_le_of_ne h1 (fun h => e1 (Fin.ext h.symm))
      have h2' : x.val < j.val := lt_of_le_of_ne h2 (fun h => e2 (Fin.ext h))
      refine ⟨⟨x.val - i.val - 1, by omega⟩, ?_, ?_⟩
      · have : idxF n i j ⟨x.val - i.val - 1, by omega⟩ = x := Fin.ext (by simp [idxF]; omega)
        simp [toF, this, hx]
      · exact Fin.ext (by simp [idxF]; omega)
  · intro f
    funext k
    simp only [toF]
    have key := mem_ofF n i j hij f (idxF n i j k)
    cases hf : f k
    · have hn : idxF n i j k ∉ (ofF n i j hij f).1 := by
        rw [key]
        simp only [not_or, not_exists, not_and]
        refine ⟨?_, ?_, ?_⟩
        · intro h
          have := congrArg Fin.val h
          simp [idxF] at this
          omega
        · intro h
          have h3 := congrArg Fin.val h
          have := k.2
          simp [idxF] at h3
          omega
        · intro l hl h
          rw [idxF_inj n i j l k h] at hl
          rw [hf] at hl
          exact absurd hl (by simp)
      simp [hn]
    · have hy : idxF n i j k ∈ (ofF n i j hij f).1 := key.2 (Or.inr (Or.inr ⟨k, hf, rfl⟩))
      simp [hy]
  · intro I J
    show toF n i j I ≤ toF n i j J ↔ I ≤ J
    constructor
    · intro h x hx
      obtain ⟨h1, h2⟩ := I.2.2.2 x hx
      by_cases e1 : x = i
      · subst e1; exact J.2.1
      by_cases e2 : x = j
      · subst e2; exact J.2.2.1
      have h1' : i.val < x.val := lt_of_le_of_ne h1 (fun h => e1 (Fin.ext h.symm))
      have h2' : x.val < j.val := lt_of_le_of_ne h2 (fun h => e2 (Fin.ext h))
      have hk : idxF n i j ⟨x.val - i.val - 1, by omega⟩ = x := Fin.ext (by simp [idxF]; omega)
      have := h ⟨x.val - i.val - 1, by omega⟩
      simp only [toF, hk, hx, decide_true] at this
      by_contra hn
      have h' : decide (x ∈ J.1) = false := by simp [hn]
      rw [h'] at this
      simp [Bool.le_iff_imp] at this
    · intro h k
      simp only [toF]
      by_cases hk : idxF n i j k ∈ I.1
      · simp [hk, h hk]
      · simp [hk]
