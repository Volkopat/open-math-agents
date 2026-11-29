import OMAStatements.S_mo_425238

open OMA.S_mo_425238

theorem OMA.solution : type_of% @OMA.S_mo_425238.main := by
  intro G _ _ _ Q detQ hQ_left hQ_right hQ_nondeg hdet h h'
  have hQ_zero (y : G) : Q 0 y = 0 := by
    have hzero := hQ_left 0 0 y
    simp only [zero_add] at hzero
    linarith
  have hpair_zero (y : G) : pairingExp Q 0 y = 1 := by
    simp [pairingExp, hQ_zero]
  have hpair_add (x y z : G) :
      pairingExp Q x (y + z) = pairingExp Q x y * pairingExp Q x z := by
    simp only [pairingExp, hQ_right, Rat.cast_add, mul_add, Complex.exp_add]
  have hsum_shift (x y : G) :
      ∑ z : G, pairingExp Q x (z + y) = ∑ z : G, pairingExp Q x z := by
    refine Fintype.sum_equiv (Equiv.addRight y) _ _ ?_
    intro z
    rfl
  by_cases hh : h = h'
  · subst h'
    simp only [sub_self]
    have hsum : ∑ z : G, pairingExp Q 0 z = (Fintype.card G : ℂ) := by
      simp [hpair_zero]
    rw [hsum, hdet]
    have hcard_nat : Fintype.card G ≠ 0 :=
      Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨0⟩)
    have hcard : (Fintype.card G : ℂ) ≠ 0 := by
      exact_mod_cast hcard_nat
    simp
  · have hx : h - h' ≠ 0 := sub_ne_zero.mpr hh
    obtain ⟨y, hy⟩ := hQ_nondeg (h - h') hx
    let S : ℂ := ∑ z : G, pairingExp Q (h - h') z
    have hS : pairingExp Q (h - h') y * S = S := by
      calc
        pairingExp Q (h - h') y * S =
            ∑ z : G, pairingExp Q (h - h') y * pairingExp Q (h - h') z := by
              simp only [S, Finset.mul_sum]
        _ = ∑ z : G, pairingExp Q (h - h') (z + y) := by
              apply Finset.sum_congr rfl
              intro z _
              calc
                pairingExp Q (h - h') y * pairingExp Q (h - h') z =
                    pairingExp Q (h - h') z * pairingExp Q (h - h') y :=
                  mul_comm _ _
                _ = pairingExp Q (h - h') (z + y) :=
                  (hpair_add (h - h') z y).symm
        _ = S := by
              simpa [S] using hsum_shift (h - h') y
    have hfactor : (pairingExp Q (h - h') y - 1) * S = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact hS
    have hSzero : S = 0 := by
      rcases mul_eq_zero.mp hfactor with hfac | hzero
      · exfalso
        apply hy
        exact sub_eq_zero.mp hfac
      · exact hzero
    change (Complex.ofReal (|detQ|))⁻¹ * S = if h = h' then 1 else 0
    rw [hSzero, mul_zero, if_neg hh]
