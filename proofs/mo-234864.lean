import OMAStatements.S_mo_234864

open OMA.S_mo_234864

lemma sum_rpow_pos {m : ℕ} (α : ℝ) (p : Fin m → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    0 < ∑ i, p i ^ α := by
  have hne : ∃ i, 0 < p i := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, p i = 0 := Finset.sum_eq_zero (fun i _ => le_antisymm (hcon i) (h0 i))
    rw [this] at h1
    exact zero_ne_one h1
  obtain ⟨i, hi⟩ := hne
  exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (h0 j) α) ⟨i, Finset.mem_univ i, Real.rpow_pos_of_pos hi α⟩

lemma renyi_prod (α : ℝ) (m n : ℕ) (p : Fin m → ℝ) (q : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) :
    renyi α (fun x : Fin m × Fin n => p x.1 * q x.2) = renyi α p + renyi α q := by
  unfold renyi
  have hs : ∑ x : Fin m × Fin n, (p x.1 * q x.2) ^ α = (∑ i, p i ^ α) * ∑ j, q j ^ α := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    exact Real.mul_rpow (hp0 i) (hq0 j)
  rw [hs, Real.log_mul (sum_rpow_pos α p hp0 hp1).ne' (sum_rpow_pos α q hq0 hq1).ne']
  ring

theorem OMA.solution : type_of% @OMA.S_mo_234864.main := by
  refine ⟨?_, ?_⟩
  · intro α _ _ m n p q hp0 hp1 hq0 hq1
    exact renyi_prod α m n p q hp0 hp1 hq0 hq1
  · refine ⟨fun x => ![![(1/2 : ℝ), 1/4], ![1/4, 0]] x.1 x.2, ?_, ?_, ?_⟩
    · intro x
      fin_cases x <;> simp
    · simp [Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
    · have h2 : ∀ y : ℝ, y ^ (2 : ℝ) = y * y := fun y => by
        rw [Real.rpow_two]; ring
      unfold renyi
      simp only [h2, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num
      have hlt : Real.log (3 / 8) < Real.log (25 / 64) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      have e : Real.log (25 / 64) = 2 * Real.log (5 / 8) := by
        rw [show (25 / 64 : ℝ) = (5 / 8) ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
