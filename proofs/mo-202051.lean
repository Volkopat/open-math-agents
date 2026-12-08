import OMAStatements.S_mo_202051

open OMA.S_mo_202051

lemma push_pow_eq_coeff_aux
    {Z P : Type*} [CommRing Z] [CommRing P] [Algebra ℚ Z] [Algebra ℚ P]
    (k : ℕ) (hk : 0 < k) (p : Z →ₐ[ℚ] P) (push : P →ₗ[ℚ] Z)
    (u : P) (C : Fin k → Z)
    (hproj : ∀ z w, push (p z * w) = z * push w)
    (hbase : ∀ a < k, push (u ^ a) = if a + 1 = k then 1 else 0)
    (hrel : u ^ k = -∑ i : Fin k, p (C i) * u ^ i.val) :
    ∀ a, push (u ^ a) = coeff k C a := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases ha : a < k
    · rw [coeff, dif_pos ha]
      exact hbase a ha
    · rw [coeff, dif_neg ha]
      calc
        push (u ^ a) = push (u ^ k * u ^ (a - k)) := by
          have hpow : u ^ a = u ^ k * u ^ (a - k) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hpow]
        _ = push ((-∑ i : Fin k, p (C i) * u ^ i.val) * u ^ (a - k)) := by
          rw [hrel]
        _ = -∑ i : Fin k, C i * coeff k C (a - k + i.val) := by
          rw [neg_mul, Finset.sum_mul, map_neg, map_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_assoc, ← pow_add, hproj]
          have he : i.val + (a - k) = a - k + i.val := Nat.add_comm _ _
          rw [he]
          rw [ih (a - k + i.val) (by
            have hi := i.isLt
            omega)]

theorem OMA.solution : type_of% @OMA.S_mo_202051.main := by
  intro X Y Z P _ _ _ _ _ _ _ _ n k hk _hkn piPull inc j p dx dy dz push E u C
    hdeg hcomm hE hintegral hproj hbase hrel D q
  have push_pow (a : ℕ) : push (u ^ a) = coeff k C a :=
    push_pow_eq_coeff_aux k hk p push u C hproj hbase hrel a
  have hneg (a : ℕ) : (-u) ^ a = ((-1 : ℚ) ^ a) • u ^ a := by
    rw [neg_pow, Algebra.smul_def, map_pow, map_neg, map_one]
  have hkey (r a : ℕ) :
      dy ((piPull D) ^ r * (q • E) ^ a * E) =
        q ^ a * (-1 : ℚ) ^ a * dz ((inc D) ^ r * coeff k C a) := by
    have hje : j ((piPull D) ^ r * E ^ a) =
        p ((inc D) ^ r) * ((-1 : ℚ) ^ a • u ^ a) := by
      simp only [map_mul, map_pow, hcomm, hE]
      rw [hneg]
    have hfactor :
        (piPull D) ^ r * (q • E) ^ a * E =
          q ^ a • ((piPull D) ^ r * E ^ a * E) := by
      simp only [smul_pow, mul_smul_comm, smul_mul_assoc]
    rw [hfactor, map_smul, hintegral, hje, mul_smul_comm, map_smul, hproj,
      push_pow, map_smul]
    simp only [smul_eq_mul]
    ring
  have hexpand (A B : Y) (m : ℕ) :
      (A + B) ^ m = A ^ m + ∑ a ∈ Finset.range m,
        B ^ (a + 1) * A ^ (m - (a + 1)) * (m.choose (a + 1) : Y) := by
    rw [add_comm A B, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right,
      Nat.cast_one, mul_one]
    ac_rfl
  rw [hexpand, map_add, map_sum, ← map_pow, hdeg]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have hfactor :
      (q • E) ^ (a + 1) * (piPull D) ^ (n - (a + 1)) *
          (n.choose (a + 1) : Y) =
        ((n.choose (a + 1) : ℚ) * q) •
          ((piPull D) ^ (n - (a + 1)) * (q • E) ^ a * E) := by
    simp only [pow_succ, Algebra.smul_def, map_mul, map_natCast]
    ring
  rw [hfactor, map_smul, hkey]
  simp only [smul_eq_mul]
  rw [pow_succ]
  ring
