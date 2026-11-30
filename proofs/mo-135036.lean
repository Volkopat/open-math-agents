import OMAStatements.S_mo_135036

theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  let u : ℝ × ℝ → ℝ := fun p => 10 + (1 - p.2) * Real.arctan p.1
  let f : ℝ × ℝ → ℝ := fun p => -Real.arctan p.1
  let c : ℝ × ℝ → ℝ := fun p =>
    (-2 * Real.arctan p.1 + 2 * p.1 * (1 - p.2) / (1 + p.1 ^ 2) ^ 2) /
      (10 + (1 - p.2) * Real.arctan p.1)
  change (∀ x t, 0 < t → t < 3 →
      deriv (deriv (fun y => u (y, t))) x + c (x, t) * u (x, t)
        - deriv (fun s => u (x, s)) t = f (x, t)) ∧
    Monotone (fun x => u (x, 0)) ∧
    (∀ t, 0 < t → t < 3 → Antitone (fun x => f (x, t))) ∧
    ¬ Monotone (fun x => u (x, 2))
  have hPDE : ∀ x t, 0 < t → t < 3 →
      deriv (deriv (fun y => u (y, t))) x + c (x, t) * u (x, t)
        - deriv (fun s => u (x, s)) t = f (x, t) := by
    intro x t ht0 ht3
    have hD : 0 < 10 + (1 - t) * Real.arctan x := by
      have hLower : -(Real.pi / 2) < Real.arctan x :=
        Real.neg_pi_div_two_lt_arctan x
      have hUpper : Real.arctan x < Real.pi / 2 := Real.arctan_lt_pi_div_two x
      have htLower : -2 < 1 - t := by linarith
      have htUpper : 1 - t < 1 := by linarith
      have hpi : Real.pi < 10 := by linarith [Real.pi_lt_four]
      have hpi0 : 0 < Real.pi := Real.pi_pos
      have hprod : -Real.pi < (1 - t) * Real.arctan x := by
        by_cases ha : 0 ≤ Real.arctan x
        · have hge : (-2) * Real.arctan x ≤ (1 - t) * Real.arctan x :=
            mul_le_mul_of_nonneg_right (by linarith : -2 ≤ 1 - t) ha
          have hgt : -Real.pi < (-2) * Real.arctan x := by
            nlinarith
          linarith
        · have ha' : Real.arctan x < 0 := lt_of_not_ge ha
          have hgt : 1 * Real.arctan x < (1 - t) * Real.arctan x :=
            mul_lt_mul_of_neg_right htUpper ha'
          have hgt' : -Real.pi < 1 * Real.arctan x := by
            nlinarith
          linarith
      linarith
    have hD' : 10 + (1 - t) * Real.arctan x ≠ 0 := ne_of_gt hD
    have hu1 (y : ℝ) :
        HasDerivAt (fun z => u (z, t)) ((1 - t) * (1 + y ^ 2)⁻¹) y := by
      simpa [u, div_eq_mul_inv] using
        ((Real.hasDerivAt_arctan y).const_mul (1 - t)).const_add 10
    have hderiv1 : deriv (fun y => u (y, t)) =
        fun y => (1 - t) * (1 + y ^ 2)⁻¹ := by
      funext y
      exact (hu1 y).deriv
    have hden (y : ℝ) : HasDerivAt (fun z : ℝ => 1 + z ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_id y).pow 2).const_add 1
    have hinv (y : ℝ) :
        HasDerivAt (fun z : ℝ => (1 + z ^ 2)⁻¹)
          (-(2 * y) / (1 + y ^ 2) ^ 2) y := by
      exact (hden y).inv (by positivity)
    have hu2 (y : ℝ) :
        HasDerivAt (fun z => (1 - t) * (1 + z ^ 2)⁻¹)
          ((1 - t) * (-(2 * y) / (1 + y ^ 2) ^ 2)) y := by
      exact (hinv y).const_mul (1 - t)
    have hderiv2 : deriv (deriv (fun y => u (y, t))) x =
        (1 - t) * (-(2 * x) / (1 + x ^ 2) ^ 2) := by
      rw [hderiv1]
      exact (hu2 x).deriv
    have htime : HasDerivAt (fun s => u (x, s)) (-Real.arctan x) t := by
      simpa [u] using
        (((hasDerivAt_id t).const_sub 1).mul_const (Real.arctan x)).const_add 10
    have hderivTime : deriv (fun s => u (x, s)) t = -Real.arctan x := htime.deriv
    rw [hderiv2, hderivTime]
    simp only [c, f, u]
    have hx : 1 + x ^ 2 ≠ 0 := by positivity
    have hx2 : (1 + x ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hx
    field_simp [hD', hx2] <;> ring
  have hmono : Monotone (fun x => u (x, 0)) := by
    intro x y hxy
    simpa [u] using add_le_add_left (Real.monotone_arctan hxy) 10
  have hanti : ∀ t, 0 < t → t < 3 → Antitone (fun x => f (x, t)) := by
    intro t _ _ x y hxy
    simpa [f] using neg_le_neg (Real.monotone_arctan hxy)
  have hnotmono : ¬ Monotone (fun x => u (x, 2)) := by
    intro h
    have hle : u (0, 2) ≤ u (1, 2) :=
      h (show (0 : ℝ) ≤ 1 by norm_num)
    have hpos : 0 < Real.arctan 1 := by
      rw [Real.arctan_one]
      positivity
    change 10 + (1 - (2 : ℝ)) * Real.arctan 0 ≤
      10 + (1 - (2 : ℝ)) * Real.arctan 1 at hle
    rw [Real.arctan_zero] at hle
    norm_num at hle
    linarith
  exact ⟨hPDE, hmono, hanti, hnotmono⟩
