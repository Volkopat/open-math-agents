import OMAStatements.S_mo_100223

open OMA.S_mo_100223

lemma sinIter (a c : ℝ) (j : ℕ) :
    iteratedDeriv j (fun x : ℝ => Real.sin (a * x + c)) =
      fun x => a ^ j * Real.sin (a * x + c + j * (Real.pi / 2)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h1 : HasDerivAt (fun x : ℝ => a ^ j * Real.sin (a * x + c + j * (Real.pi / 2)))
        (a ^ j * (Real.cos (a * x + c + j * (Real.pi / 2)) * a)) x := by
      have h2 : HasDerivAt (fun x : ℝ => a * x + c + j * (Real.pi / 2)) a x := by
        simpa using ((hasDerivAt_id x).const_mul a).add_const (c + j * (Real.pi / 2)) |>.congr_deriv
          (by simp)
      exact (h2.sin).const_mul (a ^ j)
    rw [h1.deriv]
    have : Real.sin (a * x + c + ((j + 1 : ℕ) : ℝ) * (Real.pi / 2)) =
        Real.cos (a * x + c + j * (Real.pi / 2)) := by
      rw [← Real.cos_sub_pi_div_two]
      congr 1
      push_cast
      ring
    rw [this]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_100223.main := by
  rintro ⟨q, ⟨K, C, hC⟩, hk⟩
  obtain ⟨C', hC'⟩ := hk (K + 1)
  obtain ⟨n, hn⟩ := exists_nat_gt (|C' * C| + 1)
  have hn1 : (1 : ℝ) ≤ n := by
    have := abs_nonneg (C' * C)
    linarith
  set a : ℝ := 2 * Real.pi * n with ha
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have ha1 : 1 ≤ a := by
    rw [ha]; nlinarith
  have hapos : 0 < a := by linarith
  have hmem : (fun x : ℝ => Real.sin (a * x + 0)) ∈ V := by
    refine ⟨?_, ?_⟩
    · exact (contDiff_const.mul contDiff_id |>.add contDiff_const).sin
    · intro x
      simp only [add_zero]
      have : a * (x + 1) = a * x + n * (2 * Real.pi) := by rw [ha]; ring
      rw [this]
      exact Real.sin_add_nat_mul_two_pi _ _
  set f : V := ⟨_, hmem⟩ with hf
  have hfv : (f : ℝ → ℝ) = fun x : ℝ => Real.sin (a * x + 0) := rfl
  have hder : ∀ j t, iteratedDeriv j (f : ℝ → ℝ) t =
      a ^ j * Real.sin (a * t + 0 + j * (Real.pi / 2)) := by
    intro j t
    rw [hfv, sinIter]
  have h1 := hC f (a ^ K) (by
    intro j hj t
    rw [hder, abs_mul, abs_of_pos (pow_pos hapos j)]
    calc a ^ j * |Real.sin (a * t + 0 + j * (Real.pi / 2))| ≤ a ^ j * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (pow_nonneg hapos.le _)
      _ = a ^ j := mul_one _
      _ ≤ a ^ K := pow_le_pow_right₀ ha1 hj)
  set t0 : ℝ := (1 - ((K + 1 : ℕ) : ℝ)) * Real.pi / (2 * a) with ht0
  have hsin : Real.sin (a * t0 + 0 + ((K + 1 : ℕ) : ℝ) * (Real.pi / 2)) = 1 := by
    have : a * t0 + 0 + ((K + 1 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi / 2 := by
      rw [ht0]
      field_simp
      ring
    rw [this]
    exact Real.sin_pi_div_two
  have h2 := hC' f t0
  rw [hder, hsin, mul_one, abs_of_pos (pow_pos hapos _)] at h2
  have hq : 0 ≤ q f := apply_nonneg q f
  have hCp : 0 ≤ C' := by
    by_contra hneg
    push Not at hneg
    have : C' * q f ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le hq
    have := pow_pos hapos (K + 1)
    linarith
  have h3 : a ^ (K + 1) ≤ C' * (C * a ^ K) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 hCp)
  have hK : 0 < a ^ K := pow_pos hapos K
  have h4 : a ≤ C' * C := by
    have : a ^ K * a ≤ a ^ K * (C' * C) := by
      calc a ^ K * a = a ^ (K + 1) := by ring
        _ ≤ C' * (C * a ^ K) := h3
        _ = a ^ K * (C' * C) := by ring
    exact le_of_mul_le_mul_left this hK
  have h5 : (n : ℝ) ≤ a := by
    rw [ha]; nlinarith
  have := le_abs_self (C' * C)
  linarith
