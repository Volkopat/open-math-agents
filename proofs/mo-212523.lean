import OMAStatements.S_mo_212523

open OMA.S_mo_212523

lemma split_sum (f : ℤ → ℂ) (k : ℕ) :
    ∑ m ∈ Finset.Icc (-(k : ℤ)) k, f m
      = f 0 + ∑ m ∈ Finset.Icc (1 : ℤ) k, (f m + f (-m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)
        = insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) k)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have h2 : Finset.Icc (1 : ℤ) ((k + 1 : ℕ) : ℤ)
        = insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have n1 : (-((k + 1 : ℕ) : ℤ)) ∉ insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) k) := by
      simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have n2 : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) k := by
      simp only [Finset.mem_Icc]; push_cast; omega
    have n3 : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (1 : ℤ) k := by
      simp only [Finset.mem_Icc]; push_cast; omega
    rw [h1, Finset.sum_insert n1, Finset.sum_insert n2, ih, h2, Finset.sum_insert n3]
    ring

lemma exp_real (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem OMA.solution : type_of% @OMA.S_mo_212523.main := by
  intro nmax U P a b hP hconj hU hU0 φ
  have key : ∀ n : ℕ, ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        U n m * (P n m : ℂ) * Complex.exp (((m : ℝ) * φ : ℝ) * Complex.I)
      = (((a n 0 * P n 0 : ℝ) + ∑ m ∈ Finset.Icc (1 : ℤ) n,
            (a n m * Real.cos ((m : ℝ) * φ) + b n m * Real.sin ((m : ℝ) * φ)) * P n m : ℝ) : ℂ) := by
    intro n
    rw [split_sum]
    push_cast
    congr 1
    · simp [hU0]
    · apply Finset.sum_congr rfl
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have e1 := hU n m hm1
      have e2 := hconj n m
      have e3 := hP n m
      rw [e2, e3, e1, Complex.exp_mul_I, Complex.exp_mul_I]
      rw [neg_mul, Complex.cos_neg, Complex.sin_neg]
      have hc : (starRingEnd ℂ) (((a n m : ℂ) - Complex.I * (b n m : ℂ)) / 2)
          = ((a n m : ℂ) + Complex.I * (b n m : ℂ)) / 2 := by
        simp [map_sub, map_div₀, map_ofNat]
      have h5 : (m : ℂ) * (φ : ℂ) = (((m : ℝ) * φ : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, h5, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      linear_combination (-(P n m : ℂ) * (b n m : ℂ) * (Real.sin ((m : ℝ) * φ) : ℂ)) * Complex.I_sq
  rw [Finset.sum_congr rfl (fun n _ => key n)]
  push_cast
  rfl
