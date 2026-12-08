import OMAStatements.S_mo_439218

open OMA.S_mo_439218

lemma exp_int_integral (l : ℤ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((l : ℂ) * Complex.I * (θ : ℂ)) =
      if l = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hl : l = 0
  · subst hl
    simp
  · have hc : ((l : ℂ) * Complex.I) ≠ 0 := by
      simp [hl, Complex.I_ne_zero]
    rw [if_neg hl]
    have := integral_exp_mul_complex (a := 0) (b := 2 * Real.pi) hc
    rw [this]
    have h2 : Complex.exp ((l : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I l
      rw [← this]
      congr 1
      push_cast
      ring
    rw [h2]
    simp

lemma cos_pow_key (m n : ℕ) (θ : ℝ) :
    ((Real.cos θ : ℝ) : ℂ) ^ m * Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) / 2 ^ m) *
        Complex.exp ((((2 * (j : ℤ) + n - m : ℤ)) : ℂ) * Complex.I * (θ : ℂ)) := by
  have h2 : ((Real.cos θ : ℝ) : ℂ) = (Complex.exp ((θ : ℂ) * Complex.I) +
      Complex.exp (-(θ : ℂ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  rw [h2, div_pow, add_pow, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
  have e : Complex.exp ((θ : ℂ) * Complex.I) ^ j * Complex.exp (-(θ : ℂ) * Complex.I) ^ (m - j) *
      Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((((2 * (j : ℤ) + n - m : ℤ)) : ℂ) * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast [Nat.cast_sub hj']
    ring
  calc _ = (Complex.exp ((θ : ℂ) * Complex.I) ^ j * Complex.exp (-(θ : ℂ) * Complex.I) ^ (m - j) *
      Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I)) * ((m.choose j : ℂ) / 2 ^ m) := by ring
    _ = _ := by rw [e]; ring

lemma cos_pow_integral (m n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ m * Real.cos (n * θ) =
      if n ≤ m ∧ Even (m - n) then 2 * Real.pi * (m.choose ((m - n) / 2) : ℝ) / 2 ^ m else 0 := by
  set G : ℝ → ℂ := fun θ => ((Real.cos θ : ℝ) : ℂ) ^ m *
    Complex.exp (((n * θ : ℝ) : ℂ) * Complex.I) with hGdef
  have hG : Continuous G := by
    rw [hGdef]
    fun_prop
  have hre : ∀ θ, (G θ).re = Real.cos θ ^ m * Real.cos (n * θ) := by
    intro θ
    simp only [hGdef]
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hint : ∫ θ in (0 : ℝ)..2 * Real.pi, G θ =
      ((if n ≤ m ∧ Even (m - n) then 2 * Real.pi * (m.choose ((m - n) / 2) : ℝ) / 2 ^ m
        else 0 : ℝ) : ℂ) := by
    have hfun : G = fun θ : ℝ => ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℂ) / 2 ^ m) *
        Complex.exp ((((2 * (j : ℤ) + n - m : ℤ)) : ℂ) * Complex.I * (θ : ℂ)) := by
      funext θ
      exact cos_pow_key m n θ
    rw [hfun, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul, exp_int_integral]
      split_ifs with hc
      · obtain ⟨hnm, k, hk⟩ := hc
        rw [Finset.sum_eq_single k]
        · have h0 : (2 * (k : ℤ) + n - m : ℤ) = 0 := by omega
          have hdiv : (m - n) / 2 = k := by omega
          rw [if_pos h0, hdiv]
          push_cast
          ring
        · intro j _ hjk
          have : ¬ ((2 * (j : ℤ) + n - m : ℤ) = 0) := by omega
          rw [if_neg this, mul_zero]
        · intro hk'
          exfalso
          apply hk'
          rw [Finset.mem_range]
          omega
      · apply Finset.sum_eq_zero
        intro j _
        have : ¬ ((2 * (j : ℤ) + n - m : ℤ) = 0) := by
          intro h0
          apply hc
          refine ⟨by omega, j, by omega⟩
        rw [if_neg this, mul_zero]
    · intro j _
      apply Continuous.intervalIntegrable
      fun_prop
  have h3 : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ m * Real.cos (n * θ) =
      (∫ θ in (0 : ℝ)..2 * Real.pi, G θ).re := by
    have := Complex.reCLM.intervalIntegral_comp_comm (a := 0) (b := 2 * Real.pi)
      (μ := MeasureTheory.volume) (f := G) (hG.intervalIntegrable _ _)
    simp only [Complex.reCLM_apply] at this
    rw [← this]
    exact intervalIntegral.integral_congr (fun θ _ => (hre θ).symm)
  rw [h3, hint, Complex.ofReal_re]

theorem OMA.solution : type_of% @OMA.S_mo_439218.main := by
  intro f p hf a n
  -- coefficients
  have hcoef : ∀ m : ℕ, iteratedDeriv m f 0 = (m.factorial : ℝ) * p.coeff m := by
    intro m
    have h1 := hf.factorial_smul (y := (1 : ℝ)) m
    rw [iteratedDeriv_eq_iteratedFDeriv, ← h1, p.apply_eq_pow_smul_coeff]
    simp
  have hnorm : ∀ m : ℕ, ‖p.coeff m‖ ≤ ‖p m‖ := by
    intro m
    calc ‖p.coeff m‖ = ‖p m (fun _ => (1 : ℝ))‖ := rfl
      _ ≤ ‖p m‖ * ∏ i : Fin m, ‖(1 : ℝ)‖ := (p m).le_opNorm _
      _ = ‖p m‖ := by simp
  have hsum : ∀ x : ℝ, HasSum (fun m : ℕ => p.coeff m * x ^ m) (f x) := by
    intro x
    have h := hf.hasSum (y := x) (by simp)
    rw [zero_add] at h
    have e : ∀ k : ℕ, p k (fun _ => x) = p.coeff k * x ^ k := fun k => by
      rw [p.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
    simpa only [e] using h
  have hsumabs : Summable (fun m : ℕ => ‖p.coeff m‖ * |a| ^ m) := by
    obtain ⟨r, hrdef⟩ : ∃ r : NNReal, (r : ℝ) = |a| := ⟨⟨|a|, abs_nonneg a⟩, rfl⟩
    have hr : (r : ENNReal) < p.radius :=
      lt_of_lt_of_le ENNReal.coe_lt_top hf.r_le
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      (by simpa only [hrdef] using p.summable_norm_mul_pow hr)
    exact mul_le_mul_of_nonneg_right (hnorm m) (by positivity)
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := 2 * Real.pi) (μ := MeasureTheory.volume)
    (F := fun (m : ℕ) (θ : ℝ) => p.coeff m * (a * Real.cos θ) ^ m * Real.cos (n * θ))
    (f := fun θ => f (a * Real.cos θ) * Real.cos (n * θ))
    (fun m _ => ‖p.coeff m‖ * |a| ^ m) ?_ ?_ ?_ ?_ ?_
  · have hterm : ∀ m : ℕ, ∫ θ in (0 : ℝ)..2 * Real.pi,
        p.coeff m * (a * Real.cos θ) ^ m * Real.cos (n * θ) =
        p.coeff m * a ^ m * (if n ≤ m ∧ Even (m - n)
          then 2 * Real.pi * (m.choose ((m - n) / 2) : ℝ) / 2 ^ m else 0) := by
      intro m
      rw [← cos_pow_integral m n, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      simp only [mul_pow]
      ring
    simp_rw [hterm] at hdom
    have hinj : Function.Injective (fun k : ℕ => n + 2 * k) := by
      intro x y h
      simp only at h
      omega
    have hzero : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ => n + 2 * k) →
        p.coeff m * a ^ m * (if n ≤ m ∧ Even (m - n)
          then 2 * Real.pi * (m.choose ((m - n) / 2) : ℝ) / 2 ^ m else 0) = 0 := by
      intro m hm
      rw [if_neg, mul_zero]
      rintro ⟨hnm, k, hk⟩
      exact hm ⟨k, by simp only; omega⟩
    have h := (hinj.hasSum_iff hzero).mpr hdom
    convert h using 1
    funext k
    simp only [Function.comp]
    have hc1 : (n + 2 * k - n) = 2 * k := by omega
    have hcond : n ≤ n + 2 * k ∧ Even (n + 2 * k - n) := by
      refine ⟨by omega, k, by omega⟩
    rw [if_pos hcond, hc1, show 2 * k / 2 = k by omega, hcoef]
    have hch : ((n + 2 * k).choose k : ℝ) * ((n + k).factorial : ℝ) * (k.factorial : ℝ) =
        ((n + 2 * k).factorial : ℝ) := by
      have := Nat.add_choose_mul_factorial_mul_factorial (n + k) k
      have e : n + k + k = n + 2 * k := by omega
      rw [e] at this
      exact_mod_cast this
    have hk1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk2 : ((n + k).factorial : ℝ) ≠ 0 := by positivity
    rw [← hch, div_pow]
    field_simp
  · intro m
    exact (by fun_prop : Continuous fun θ : ℝ =>
      p.coeff m * (a * Real.cos θ) ^ m * Real.cos (n * θ)).aestronglyMeasurable
  · intro m
    refine Filter.Eventually.of_forall (fun θ _ => ?_)
    simp only [norm_mul, norm_pow, Real.norm_eq_abs]
    have h1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
    have h2 : |Real.cos (n * θ)| ≤ 1 := Real.abs_cos_le_one _
    have h3 : (|a| * |Real.cos θ|) ^ m ≤ |a| ^ m := by
      calc (|a| * |Real.cos θ|) ^ m ≤ (|a| * 1) ^ m :=
            pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg a]) m
        _ = |a| ^ m := by rw [mul_one]
    calc |p.coeff m| * (|a| * |Real.cos θ|) ^ m * |Real.cos (n * θ)|
        ≤ |p.coeff m| * |a| ^ m * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) h2 (abs_nonneg _)
            (by positivity)
      _ = _ := mul_one _
  · exact Filter.Eventually.of_forall (fun θ _ => hsumabs)
  · exact intervalIntegrable_const
  · refine Filter.Eventually.of_forall (fun θ _ => ?_)
    exact (hsum (a * Real.cos θ)).mul_right (Real.cos (n * θ))
