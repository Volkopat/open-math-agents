import OMAStatements.S_mo_352518

open OMA.S_mo_352518

private lemma natDegree_pos_of_nonzero_not_isUnit {K : Type*} [Field K]
    {a : Polynomial K} (ha0 : a ≠ 0) (ha : ¬ IsUnit a) : 0 < a.natDegree := by
  by_contra h
  have hzero : a.natDegree = 0 := Nat.eq_zero_of_not_pos h
  apply ha
  have haC : a = Polynomial.C (a.coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hzero
  rw [haC]
  apply Polynomial.isUnit_C.mpr
  apply isUnit_iff_ne_zero.mpr
  intro hcoeff
  apply ha0
  rw [haC, hcoeff, map_zero]

private lemma irreducible_quadratic_of_eval_ne_zero {K : Type*} [Field K]
    {p : Polynomial K} (hp : p.natDegree = 2)
    (hroot : ∀ x : K, p.eval x ≠ 0) : Irreducible p := by
  have hp0 : p ≠ 0 := by
    intro hpzero
    rw [hpzero] at hp
    simp at hp
  have hpunit : ¬ IsUnit p := by
    intro hu
    have hzero := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hpunit, ?_⟩
  intro a b hab
  by_cases ha : IsUnit a
  · exact Or.inl ha
  by_cases hb : IsUnit b
  · exact Or.inr hb
  exfalso
  have ha0 : a ≠ 0 := by
    intro ha0
    apply hp0
    rw [hab, ha0, zero_mul]
  have hb0 : b ≠ 0 := by
    intro hb0
    apply hp0
    rw [hab, hb0, mul_zero]
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab]
    exact hp
  have hapos := natDegree_pos_of_nonzero_not_isUnit ha0 ha
  have hbpos := natDegree_pos_of_nonzero_not_isUnit hb0 hb
  have ha1 : a.natDegree = 1 := by omega
  have hacoeff : a.coeff 1 ≠ 0 := by
    have hne := Polynomial.leadingCoeff_ne_zero.mpr ha0
    rwa [Polynomial.leadingCoeff, ha1] at hne
  have heval (x : K) : a.eval x = a.coeff 0 + a.coeff 1 * x := by
    rw [Polynomial.eval_eq_sum_range, ha1]
    simp [Finset.sum_range_succ]
  have haroot : ∃ x : K, a.eval x = 0 := by
    refine ⟨-a.coeff 0 / a.coeff 1, ?_⟩
    rw [heval]
    field_simp [hacoeff]
    ring
  obtain ⟨x, hx⟩ := haroot
  apply hroot x
  rw [hab, Polynomial.eval_mul, hx, zero_mul]

private lemma linear_add_C_irreducible {K : Type*} [Field K] (c : K) :
    Irreducible (Polynomial.X + Polynomial.C c : Polynomial K) := by
  simpa [sub_eq_add_neg, map_neg] using
    (Polynomial.irreducible_X_sub_C (-c))

private lemma not_irreducible_X_sq_add_C_of_sq_eq_neg {K : Type*} [Field K]
    (c a : K) (ha : a ^ 2 = -c) :
    ¬ Irreducible (Polynomial.X ^ 2 + Polynomial.C c : Polynomial K) := by
  have hca : (Polynomial.C a : Polynomial K) ^ 2 = -Polynomial.C c := by
    rw [← map_pow, ha, map_neg]
  have hfactor :
      (Polynomial.X ^ 2 + Polynomial.C c : Polynomial K) =
        (Polynomial.X + Polynomial.C a) * (Polynomial.X - Polynomial.C a) := by
    calc
      Polynomial.X ^ 2 + Polynomial.C c =
          Polynomial.X ^ 2 - (Polynomial.C a : Polynomial K) ^ 2 := by
        rw [hca]
        ring
      _ = (Polynomial.X + Polynomial.C a) * (Polynomial.X - Polynomial.C a) := by
        ring
  have hu (d : K) : ¬ IsUnit (Polynomial.X + Polynomial.C d : Polynomial K) := by
    intro hunit
    have hzero := Polynomial.natDegree_eq_zero_of_isUnit hunit
    have hdeg : (Polynomial.X + Polynomial.C d : Polynomial K).natDegree = 1 := by
      compute_degree <;> norm_num
    omega
  intro hirr
  rcases hirr.2 hfactor with hunit | hunit
  · exact hu a hunit
  · apply hu (-a)
    simpa [sub_eq_add_neg, map_neg] using hunit

theorem OMA.solution : type_of% @OMA.S_mo_352518.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    exact linear_add_C_irreducible c
  · intro c
    constructor
    · intro hirr
      by_contra hc
      have hc0 : c ≤ 0 := le_of_not_gt hc
      have ha : Real.sqrt (-c) ^ 2 = -c :=
        Real.sq_sqrt (neg_nonneg.mpr hc0)
      exact not_irreducible_X_sq_add_C_of_sq_eq_neg c (Real.sqrt (-c)) ha hirr
    · intro hc
      have hpdeg : (Polynomial.X ^ 2 + Polynomial.C c : Polynomial ℝ).natDegree = 2 := by
        compute_degree <;> norm_num
      apply irreducible_quadratic_of_eval_ne_zero hpdeg
      intro x hx
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hx
      nlinarith [sq_nonneg x]
  · intro c
    exact linear_add_C_irreducible c
  · intro c
    by_cases hc : c = 0
    · subst c
      exact not_irreducible_X_sq_add_C_of_sq_eq_neg 0 0 (by simp)
    · let a : ℂ := Complex.exp (Complex.log (-c) / 2)
      have hneg : -c ≠ 0 := neg_ne_zero.mpr hc
      have ha : a ^ 2 = -c := by
        dsimp [a]
        rw [pow_two, ← Complex.exp_add]
        have hsum :
            Complex.log (-c) / 2 + Complex.log (-c) / 2 = Complex.log (-c) := by
          ring
        rw [hsum, Complex.exp_log hneg]
      exact not_irreducible_X_sq_add_C_of_sq_eq_neg c a ha
