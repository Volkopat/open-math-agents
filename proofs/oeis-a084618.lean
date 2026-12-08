import OMAStatements.S_oeis_a084618

open OMA.S_oeis_a084618

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a084618.main) := by
  classical
  intro hmain
  have htwo : a 2 = 1 := by
    have h := hmain 2 (by norm_num) (by norm_num)
    norm_num [vals] at h
    exact h
  have hr : 0 < radius := by
    rw [radius]
    exact div_pos zero_lt_one (Real.sqrt_pos.2 Real.pi_pos)
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) radius
  have he : ‖e‖ = radius := by
    simp [e, abs_of_pos hr]
  have hπ : Real.sqrt 2 ≤ Real.sqrt Real.pi :=
    Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hbound : 2 * radius ≤ Real.sqrt 2 := by
    rw [radius]
    have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 :=
      Real.mul_self_sqrt (by norm_num)
    rw [mul_one_div, div_le_iff₀ hp]
    calc
      2 = Real.sqrt 2 * Real.sqrt 2 := hs.symm
      _ ≤ Real.sqrt 2 * Real.sqrt Real.pi :=
        mul_le_mul_of_nonneg_left hπ (Real.sqrt_nonneg 2)
  have hee : dist e (-e) = 2 * radius := by
    rw [dist_eq_norm]
    have hsub : e - -e = (2 : ℝ) • e := by
      simp [two_smul]
    rw [hsub, norm_smul, he]
    norm_num
  have hee' : dist (-e) e = 2 * radius := by
    rw [dist_comm]
    exact hee
  have hpack : Packable 2 2 := by
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e, -e]
    refine ⟨c, ?_, ?_⟩
    · intro i
      have hi : ‖c i‖ = radius := by
        fin_cases i <;> simp [c, he]
      rw [hi]
      simpa [two_mul] using hbound
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [c] using hee.ge
      · simpa [c] using hee'.ge
      · exact (hij rfl).elim
  have hb : BddAbove {k : ℕ | Packable 2 k} := by
    by_contra hnb
    have hz : a 2 = 0 := Nat.sSup_of_not_bddAbove hnb
    omega
  have hle : 2 ≤ a 2 := le_csSup hb hpack
  omega
