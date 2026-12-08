import OMAStatements.S_mo_26294

open OMA.S_mo_26294

lemma zmod2_add_eq_zero (a b : ZMod 2) (h : a + b = 0) : a = b := by
  revert a b; decide

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

lemma zmod2_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert a; decide

lemma sum_ne_zero_of_indep {n r : ℕ} (f : Fin n → (Fin r → ZMod 2)) (S : Finset (Fin n))
    (h : LinearIndependent (ZMod 2) (fun i : S => f i)) (T : Finset (Fin n)) (hT : T ⊆ S)
    (hne : T.Nonempty) : ∑ i ∈ T, f i ≠ 0 := by
  intro h0
  rw [Fintype.linearIndependent_iff] at h
  have key := h (fun i => if (i : Fin n) ∈ T then 1 else 0) ?_
  · obtain ⟨a, ha⟩ := hne
    have := key ⟨a, hT ha⟩
    simp [ha] at this
  · simp_rw [ite_smul, one_smul, zero_smul]
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun a => if a ∈ T then f a else 0),
      Finset.sum_ite_mem, Finset.inter_eq_right.2 hT]
    exact h0

lemma indep_of_first {n s : ℕ} (f : Fin n → (Fin (s + 1) → ZMod 2)) (h0 : ∀ i, f i 0 = 1)
    (hinj : Function.Injective f) (S : Finset (Fin n)) (hS : S.card ≤ 3) :
    LinearIndependent (ZMod 2) (fun i : S => f i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  by_contra hi
  set T : Finset S := Finset.univ.filter (fun j => g j ≠ 0) with hTdef
  have hsum : ∑ j ∈ T, f j = 0 := by
    calc ∑ j ∈ T, f j = ∑ j ∈ T, g j • f j := by
          apply Finset.sum_congr rfl
          intro j hj
          have : g j = 1 := zmod2_ne_zero _ (by simpa [hTdef] using hj)
          simp [this]
      _ = ∑ j, g j • f j := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have : g j = 0 := by simpa [hTdef] using hj
          simp [this]
      _ = 0 := hg
  have hc := congrFun hsum 0
  rw [Finset.sum_apply] at hc
  simp only [h0, Finset.sum_const, nsmul_eq_mul, mul_one, Pi.zero_apply] at hc
  have hdvd : 2 ∣ T.card := (ZMod.natCast_eq_zero_iff _ 2).1 hc
  have hle : T.card ≤ 3 := by
    calc T.card ≤ Fintype.card S := Finset.card_le_univ _
      _ = S.card := by simp
      _ ≤ 3 := hS
  have hpos : 0 < T.card := Finset.card_pos.2 ⟨i, by simpa [hTdef] using hi⟩
  have h2 : T.card = 2 := by omega
  obtain ⟨x, y, hxy, hT⟩ := Finset.card_eq_two.1 h2
  rw [hT, Finset.sum_pair hxy] at hsum
  have : f x = f y := by
    funext k
    exact zmod2_add_eq_zero _ _ (congrFun hsum k)
  exact hxy (Subtype.ext (hinj this))

lemma exists_third {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) : ∃ k, k ≠ i ∧ k ≠ j := by
  have h1 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin n))) (a := i)
  have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin n)).erase i) (a := j)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have hpos : 0 < (((Finset.univ : Finset (Fin n)).erase i).erase j).card := by omega
  obtain ⟨k, hk⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_erase] at hk
  exact ⟨k, hk.2.1, hk.1⟩

lemma triple_card {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ({i, j, k} : Finset (Fin n)).card = 3 := by
  rw [Finset.card_eq_three]
  exact ⟨i, j, k, hij, hik, hjk, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_26294.main := by
  intro n r hn
  constructor
  · rintro ⟨f, hf⟩
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      obtain ⟨k, hki, hkj⟩ := exists_third hn i j
      have := sum_ne_zero_of_indep f _ (hf _ (triple_card hne (Ne.symm hki) (Ne.symm hkj)))
        {i, j} (by intro x hx; simp at hx ⊢; tauto) ⟨i, by simp⟩
      rw [Finset.sum_pair hne, hij] at this
      apply this
      funext c
      simpa using zmod2_add_self (f j c)
    have hne0 : ∀ i : Fin n, f i ≠ 0 := by
      intro i hi
      obtain ⟨j, hji, _⟩ := exists_third hn i i
      obtain ⟨k, hki, hkj⟩ := exists_third hn i j
      have := sum_ne_zero_of_indep f _ (hf _ (triple_card (Ne.symm hji) (Ne.symm hki) (Ne.symm hkj)))
        {i} (by intro x hx; simp at hx ⊢; tauto) ⟨i, by simp⟩
      exact this (by simpa using hi)
    have htr : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → f i + f j ≠ f k := by
      intro i j k hij hik hjk h
      have := sum_ne_zero_of_indep f _ (hf _ (triple_card hij hik hjk)) {i, j, k}
        (Finset.Subset.refl _) ⟨i, by simp⟩
      rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, ← add_assoc, h] at this
      apply this
      funext c
      simpa using zmod2_add_self (f k c)
    have hpt : ∀ a b : Fin r → ZMod 2, a = a + b → b = 0 := fun a b h => by simpa using h
    have hz : ∀ a b : Fin r → ZMod 2, a + b = 0 → a = b := by
      intro a b h
      funext c
      exact zmod2_add_eq_zero _ _ (congrFun h c)
    set i0 : Fin n := ⟨0, by omega⟩ with hi0
    set s := f i0 with hs
    set A : Finset (Fin r → ZMod 2) := Finset.univ.image f with hA
    set C : Finset (Fin r → ZMod 2) :=
      insert 0 ((Finset.univ.erase i0).image (fun i => f i + s)) with hC
    have hAc : A.card = n := by
      rw [hA, Finset.card_image_of_injective _ hinj]; simp
    have hCc : C.card = n := by
      rw [hC, Finset.card_insert_of_notMem, Finset.card_image_of_injective,
        Finset.card_erase_of_mem (Finset.mem_univ _)]
      · simp; omega
      · intro a b hab
        exact hinj (add_right_cancel hab)
      · simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists,
          not_and]
        intro i hi h
        exact hi (hinj (hz _ _ h))
    have hdisj : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro x hxA hxC
      simp only [hA, Finset.mem_image, Finset.mem_univ, true_and] at hxA
      obtain ⟨j, rfl⟩ := hxA
      simp only [hC, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
        and_true] at hxC
      rcases hxC with h | ⟨i, hi, h⟩
      · exact hne0 j h
      · by_cases hji : j = i
        · subst hji
          exact hne0 i0 (hpt _ _ h.symm)
        · by_cases hj0 : j = i0
          · subst hj0
            apply hne0 i
            have h' : f i + s = s := h
            exact hpt s (f i) (by rw [add_comm]; exact h'.symm)
          · exact htr i i0 j hi (Ne.symm hji) (Ne.symm hj0) h
    have := Finset.card_le_univ (A ∪ C)
    rw [Finset.card_union_of_disjoint hdisj, hAc, hCc] at this
    simp at this
    omega
  · intro h
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := by
      rcases r with _ | s
      · rw [pow_zero] at h; omega
      · exact ⟨s, rfl⟩
    have hn' : n ≤ 2 ^ s := by rw [pow_succ] at h; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin n) (β := Fin s → ZMod 2) (by simpa using hn')
    refine ⟨fun i => (Fin.cons (1 : ZMod 2) (e i) : Fin (s + 1) → ZMod 2), ?_⟩
    intro S hS
    apply indep_of_first (fun i => (Fin.cons (1 : ZMod 2) (e i) : Fin (s + 1) → ZMod 2))
    · intro i; simp
    · intro i j hij
      have := congrArg Fin.tail hij
      simp only [Fin.tail_cons] at this
      exact e.injective this
    · omega
