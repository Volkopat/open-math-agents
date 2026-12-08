import OMAStatements.S_mo_324153

open OMA.S_mo_324153

theorem OMA.solution : type_of% @OMA.S_mo_324153.main := by
  intro p f m d hp hf hd P Q hprim hscale
  haveI : Fact p.Prime := ⟨hp⟩
  let q : ℝ := (p : ℝ) ^ f
  have hpR : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast hp.pos
  have hqpos : 0 < q := by
    dsimp [q]
    exact pow_pos hpR f
  have hq0 : 0 ≤ q := hqpos.le
  have hzero (i : ℕ) : P.coeff i = 0 ↔ Q.coeff i = 0 := by
    have hi := hscale i
    change q ^ ((P.natDegree : ℝ) / 2) * (P.coeff i : ℝ) =
      q ^ ((m : ℝ) / d) * q ^ i * (Q.coeff i : ℝ) at hi
    constructor
    · intro hPi
      simp only [hPi, Int.cast_zero, mul_zero] at hi
      have hz : (q ^ ((m : ℝ) / d) * q ^ i) * (Q.coeff i : ℝ) = 0 := hi.symm
      have hqc : (Q.coeff i : ℝ) = 0 :=
        (mul_eq_zero.mp hz).resolve_left
          (mul_ne_zero (ne_of_gt (Real.rpow_pos_of_pos hqpos _))
            (pow_ne_zero i (ne_of_gt hqpos)))
      exact_mod_cast hqc
    · intro hQi
      simp only [hQi, Int.cast_zero, mul_zero] at hi
      have hpc : (P.coeff i : ℝ) = 0 :=
        (mul_eq_zero.mp hi).resolve_left (ne_of_gt (Real.rpow_pos_of_pos hqpos _))
      exact_mod_cast hpc
  have hpow_rpow (r : ℝ) :
      (q ^ r) ^ (2 * d) = q ^ (r * (2 * d : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]
  have hnatpow (i : ℕ) :
      (q ^ i) ^ (2 * d) = q ^ ((i : ℝ) * (2 * d : ℕ)) := by
    calc
      (q ^ i) ^ (2 * d) = q ^ (i * (2 * d)) := by rw [← pow_mul]
      _ = q ^ ((i * (2 * d) : ℕ) : ℝ) := (Real.rpow_natCast q _).symm
      _ = q ^ ((i : ℝ) * (2 * d : ℕ)) := by
        congr 2
        push_cast
        ring
  have hA : (P.natDegree : ℝ) / 2 * (2 * d : ℕ) =
      ((P.natDegree * d : ℕ) : ℝ) := by
    push_cast
    ring
  have hM : (m : ℝ) / d * (2 * d : ℕ) = ((2 * m : ℕ) : ℝ) := by
    have hdR : (d : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hd)
    push_cast
    field_simp [hdR] <;> ring
  have hI (i : ℕ) : (i : ℝ) * (2 * d : ℕ) = ((2 * d * i : ℕ) : ℝ) := by
    push_cast
    ring
  have hqpow_nat (N : ℕ) : q ^ (N : ℝ) = (p : ℝ) ^ (f * N) := by
    rw [Real.rpow_natCast]
    dsimp [q]
    rw [pow_mul]
  have hreal (i : ℕ) :
      (p : ℝ) ^ (f * (P.natDegree * d)) * |(P.coeff i : ℝ)| ^ (2 * d) =
        (p : ℝ) ^ (f * (2 * m + 2 * d * i)) * |(Q.coeff i : ℝ)| ^ (2 * d) := by
    have hi := hscale i
    change q ^ ((P.natDegree : ℝ) / 2) * (P.coeff i : ℝ) =
      q ^ ((m : ℝ) / d) * q ^ i * (Q.coeff i : ℝ) at hi
    have hpow := congrArg (fun x : ℝ => |x| ^ (2 * d)) hi
    simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg hq0 _),
      abs_of_nonneg (pow_nonneg hq0 i), mul_pow] at hpow
    calc
      (p : ℝ) ^ (f * (P.natDegree * d)) * |(P.coeff i : ℝ)| ^ (2 * d) =
          (q ^ ((P.natDegree : ℝ) / 2)) ^ (2 * d) *
            |(P.coeff i : ℝ)| ^ (2 * d) := by
        rw [hpow_rpow, hA, hqpow_nat]
      _ = (q ^ ((m : ℝ) / d)) ^ (2 * d) * (q ^ i) ^ (2 * d) *
            |(Q.coeff i : ℝ)| ^ (2 * d) := hpow
      _ = q ^ ((2 * m + 2 * d * i : ℕ) : ℝ) *
            |(Q.coeff i : ℝ)| ^ (2 * d) := by
        rw [hpow_rpow, hnatpow, hM, hI]
        simp only [Real.rpow_natCast, pow_add]
      _ = (p : ℝ) ^ (f * (2 * m + 2 * d * i)) *
            |(Q.coeff i : ℝ)| ^ (2 * d) := by
        rw [hqpow_nat]
  have h_abs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
    cases z with
    | ofNat n =>
        simp
    | negSucc n =>
        simp
        rw [show (-1 : ℝ) + -(n : ℝ) = -((n : ℝ) + 1) by ring]
        rw [abs_neg, abs_of_nonneg (by positivity)]
  have hnat (i : ℕ) :
      p ^ (f * (P.natDegree * d)) * (P.coeff i).natAbs ^ (2 * d) =
        p ^ (f * (2 * m + 2 * d * i)) * (Q.coeff i).natAbs ^ (2 * d) := by
    have h := hreal i
    rw [h_abs, h_abs] at h
    exact_mod_cast h
  have hval (i : ℕ) (hPi : P.coeff i ≠ 0) :
      f * (P.natDegree * d) + (2 * d) * padicValInt p (P.coeff i) =
        f * (2 * m + 2 * d * i) + (2 * d) * padicValInt p (Q.coeff i) := by
    have hQi : Q.coeff i ≠ 0 := by
      intro h
      exact hPi ((hzero i).mpr h)
    have hPabs : (P.coeff i).natAbs ≠ 0 := by
      simpa using hPi
    have hQabs : (Q.coeff i).natAbs ≠ 0 := by
      simpa using hQi
    have hv := congrArg (padicValNat p) (hnat i)
    rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hPabs),
      padicValNat.mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hQabs)] at hv
    simp only [padicValNat.prime_pow, padicValNat.pow] at hv
    simpa only [padicValInt] using hv
  have hrel (i : ℕ) (hPi : P.coeff i ≠ 0) :
      (P.natDegree : ℚ) / 2 - i + (padicValInt p (P.coeff i) : ℚ) / f =
        (m : ℚ) / d + (padicValInt p (Q.coeff i) : ℚ) / f := by
    have hv := hval i hPi
    have hfQ : (f : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hf)
    have hdQ : (d : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt hd)
    have hvQ0 :
        (f : ℚ) * ((P.natDegree * d : ℕ) : ℚ) +
            2 * (d : ℚ) * (padicValInt p (P.coeff i) : ℚ) =
          (f : ℚ) * ((2 * m + 2 * d * i : ℕ) : ℚ) +
            2 * (d : ℚ) * (padicValInt p (Q.coeff i) : ℚ) := by
      exact_mod_cast hv
    have hvQ :
        (f : ℚ) * (P.natDegree : ℚ) * (d : ℚ) +
            2 * (d : ℚ) * (padicValInt p (P.coeff i) : ℚ) =
          (f : ℚ) * (2 * (m : ℚ) + 2 * (d : ℚ) * (i : ℚ)) +
            2 * (d : ℚ) * (padicValInt p (Q.coeff i) : ℚ) := by
      convert hvQ0 using 1 <;> push_cast <;> ring
    field_simp [hfQ, hdQ]
    nlinarith [hvQ]
  obtain ⟨j, hj⟩ := hprim
  have hQj : Q.coeff j ≠ 0 := by
    intro h
    apply hj
    simp [h]
  have hPj : P.coeff j ≠ 0 := by
    intro h
    exact hQj ((hzero j).mp h)
  have hQval : padicValInt p (Q.coeff j) = 0 :=
    padicValInt.eq_zero_of_not_dvd hj
  have heq := hrel j hPj
  rw [hQval] at heq
  refine ⟨?_, ?_⟩
  · exact ⟨j, hPj, by simpa using heq.symm⟩
  · rintro y ⟨i, hPi, rfl⟩
    rw [hrel i hPi]
    exact le_add_of_nonneg_right (by positivity)
