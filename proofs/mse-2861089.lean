import OMAStatements.S_mse_2861089

open OMA.S_mse_2861089

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V inst colour hsym
  have hRamsey : ∀ a b : ℕ, ∀ s : Finset V, (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ monochromatic colour true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ monochromatic colour false t) := by
    intro a
    induction a with
    | zero =>
        intro b s hs
        have hs1 : 1 ≤ s.card := by simpa using hs
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
        refine Or.inl ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, ?_⟩
        simp [monochromatic]
    | succ a iha =>
        intro b
        induction b with
        | zero =>
            intro s hs
            have hs1 : 1 ≤ s.card := by simpa using hs
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
            refine Or.inr ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, ?_⟩
            simp [monochromatic]
        | succ b ihb =>
            intro s hs
            have hchoose : 0 < ((a + 1) + (b + 1)).choose (a + 1) :=
              Nat.choose_pos (by omega)
            have hspos : 0 < s.card := lt_of_lt_of_le hchoose hs
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hspos
            let r := (s.erase x).filter (fun y => colour x y = true)
            let q := (s.erase x).filter (fun y => ¬ colour x y = true)
            have hrs : r ⊆ s := by
              intro y hy
              exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
            have hqs : q ⊆ s := by
              intro y hy
              exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
            have hparts : r.card + q.card = (s.erase x).card := by
              simpa [r, q] using
                (Finset.card_filter_add_card_filter_not
                  (s := s.erase x) (p := fun y => colour x y = true))
            have herase : (s.erase x).card + 1 = s.card :=
              Finset.card_erase_add_one hx
            have hsum : ((a + 1) + (b + 1)).choose (a + 1) =
                (a + (b + 1)).choose a + ((a + 1) + b).choose (a + 1) := by
              have he : (a + 1) + (b + 1) = (a + (b + 1)) + 1 := by omega
              have hn : a + (b + 1) = (a + 1) + b := by omega
              rw [he, Nat.choose_succ_succ, hn]
            by_cases hr : (a + (b + 1)).choose a ≤ r.card
            · rcases iha (b + 1) r hr with hred | hblue
              · rcases hred with ⟨t, htr, htc, htm⟩
                have hxnot : x ∉ t := by
                  intro hxt
                  exact (Finset.mem_erase.mp
                    (Finset.mem_filter.mp (htr hxt)).1).1 rfl
                have hedge : ∀ y ∈ t, colour x y = true := by
                  intro y hy
                  exact (Finset.mem_filter.mp (htr hy)).2
                refine Or.inl ⟨insert x t, Finset.insert_subset hx (htr.trans hrs), ?_, ?_⟩
                · rw [Finset.card_insert_of_notMem hxnot]
                  omega
                · intro u hu v hv huv
                  simp only [Finset.mem_insert] at hu hv
                  rcases hu with rfl | hu
                  · rcases hv with rfl | hv
                    · exact (huv rfl).elim
                    · exact hedge v hv
                  · rcases hv with rfl | hv
                    · rw [hsym u v]
                      exact hedge u hu
                    · exact htm u hu v hv huv
              · rcases hblue with ⟨t, htr, htc, htm⟩
                exact Or.inr ⟨t, htr.trans hrs, htc, htm⟩
            · have hq : ((a + 1) + b).choose (a + 1) ≤ q.card := by
                rw [hsum] at hs
                have hrlt : r.card < (a + (b + 1)).choose a := Nat.lt_of_not_ge hr
                omega
              rcases ihb q hq with hred | hblue
              · rcases hred with ⟨t, htq, htc, htm⟩
                exact Or.inl ⟨t, htq.trans hqs, htc, htm⟩
              · rcases hblue with ⟨t, htq, htc, htm⟩
                have hxnot : x ∉ t := by
                  intro hxt
                  exact (Finset.mem_erase.mp
                    (Finset.mem_filter.mp (htq hxt)).1).1 rfl
                have hedge : ∀ y ∈ t, colour x y = false := by
                  intro y hy
                  have hy' := (Finset.mem_filter.mp (htq hy)).2
                  cases h : colour x y with
                  | false => rfl
                  | true => exact (hy' h).elim
                refine Or.inr ⟨insert x t, Finset.insert_subset hx (htq.trans hqs), ?_, ?_⟩
                · rw [Finset.card_insert_of_notMem hxnot]
                  omega
                · intro u hu v hv huv
                  simp only [Finset.mem_insert] at hu hv
                  rcases hu with rfl | hu
                  · rcases hv with rfl | hv
                    · exact (huv rfl).elim
                    · exact hedge v hv
                  · rcases hv with rfl | hv
                    · rw [hsym u v]
                      exact hedge u hu
                    · exact htm u hu v hv huv
  refine ⟨hRamsey, ?_⟩
  intro n s hs
  have hchoose : (n + n).choose n ≤ 4 ^ n := by
    calc
      (n + n).choose n ≤ 2 ^ (n + n) := Nat.choose_le_two_pow _ _
      _ = 2 ^ n * 2 ^ n := pow_add 2 n n
      _ = (2 * 2) ^ n := (mul_pow 2 2 n).symm
      _ = 4 ^ n := by norm_num
  rcases hRamsey n n s (hchoose.trans hs) with hred | hblue
  · rcases hred with ⟨t, hts, htc, htm⟩
    exact ⟨true, t, hts, htc, htm⟩
  · rcases hblue with ⟨t, hts, htc, htm⟩
    exact ⟨false, t, hts, htc, htm⟩
