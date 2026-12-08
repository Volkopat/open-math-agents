import OMAStatements.S_mo_474279

open OMA.S_mo_474279 NormedSpace

section general

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

lemma exp_invol (J : A) (hJ : J * J = 1) (z : ℂ) :
    exp (z • J) = Complex.cosh z • (1 : A) + Complex.sinh z • J := by
  set F : ℂ → A := fun w => Complex.cosh w • (1 : A) + Complex.sinh w • J with hF
  have hFd : ∀ w, HasDerivAt F (J * F w) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℂ => Complex.cosh w • (1 : A)) (Complex.sinh w • (1 : A)) w :=
      (Complex.hasDerivAt_cosh w).smul_const (1 : A)
    have h2 : HasDerivAt (fun w : ℂ => Complex.sinh w • J) (Complex.cosh w • J) w :=
      (Complex.hasDerivAt_sinh w).smul_const J
    have h3 := h1.add h2
    have e : J * F w = Complex.sinh w • (1 : A) + Complex.cosh w • J := by
      simp only [hF, mul_add, mul_smul_comm, mul_one, hJ]
      abel
    rw [e]
    exact h3
  set G : ℂ → A := fun w => exp (w • (-J)) * F w with hG
  have hGd : ∀ w, HasDerivAt G 0 w := by
    intro w
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) (-J) w
    have h3 := h1.mul (hFd w)
    have e0 : exp (w • -J) * -J * F w + exp (w • -J) * (J * F w) = 0 := by
      rw [mul_neg, neg_mul, mul_assoc]
      exact neg_add_cancel _
    exact h3.congr_deriv e0
  have hconst : ∀ w, G w = G 0 := by
    intro w
    exact is_const_of_deriv_eq_zero (fun x => (hGd x).differentiableAt)
      (fun x => (hGd x).deriv) w 0
  have hG0 : G 0 = 1 := by
    simp [hG, hF]
  have h4 : exp (z • J) * exp (z • (-J)) = 1 := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    rw [← exp_add_of_commute]
    · simp
    · exact ((Commute.refl J).neg_right).smul_left z |>.smul_right z
  have h5 : G z = 1 := by rw [hconst z, hG0]
  have h5' : exp (z • -J) * F z = 1 := h5
  calc exp (z • J) = exp (z • J) * (exp (z • (-J)) * F z) := by rw [h5', mul_one]
    _ = (exp (z • J) * exp (z • (-J))) * F z := by rw [mul_assoc]
    _ = F z := by rw [h4, one_mul]

lemma exp_rot (J : A) (hJ : J * J = 1) (θ : ℝ) (hθ : Real.sin θ = 0) :
    exp ((((-θ : ℝ) : ℂ) * Complex.I) • J) = (Real.cos θ : ℂ) • (1 : A) := by
  rw [exp_invol J hJ, Complex.cosh_mul_I, Complex.sinh_mul_I]
  have hs : Complex.sin ((-θ : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sin, Real.sin_neg, hθ]
    simp
  have hc : Complex.cos ((-θ : ℝ) : ℂ) = (Real.cos θ : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_neg]
  rw [hs, hc]
  simp

end general

section hilbert

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma U_eq (A : H →L[ℂ] H) (t : ℝ) : U A t = exp ((t : ℂ) • (-(Complex.I • A))) := by
  unfold U
  congr 1
  rw [smul_neg, smul_smul, ← neg_smul]
  congr 1
  ring

lemma U_zero (A : H →L[ℂ] H) : U A 0 = 1 := by
  rw [U_eq]
  simp

lemma norm_U_le [Nontrivial H] (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) :
    ‖U A t‖ ≤ 1 := by
  have hc : IsSelfAdjoint (((-t : ℝ) : ℂ)) := by
    simp [IsSelfAdjoint]
  let a : selfAdjoint (H →L[ℂ] H) := ⟨((-t : ℝ) : ℂ) • A, hc.smul hA⟩
  have h1 : U A t = (selfAdjoint.expUnitary a : H →L[ℂ] H) := by
    rw [selfAdjoint.expUnitary_coe]
    unfold U
    congr 1
    simp only [a, smul_smul]
    congr 1
    push_cast
    ring
  rw [h1]
  exact (CStarRing.norm_of_mem_unitary (selfAdjoint.expUnitary a).2).le

lemma hasDerivAt_U (A : H →L[ℂ] H) (r : ℝ) :
    HasDerivAt (fun s : ℝ => U A s) ((-(Complex.I • A)) * U A r) r := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-(Complex.I • A)) (r : ℂ)
  have hh : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  have h2 := h.scomp r hh
  have e : (fun s : ℝ => U A s) =
      (fun u : ℂ => exp (u • (-(Complex.I • A)))) ∘ (fun s : ℝ => (s : ℂ)) :=
    funext (U_eq A)
  rw [e]
  refine h2.congr_deriv ?_
  rw [U_eq]
  simp

lemma hasDerivAt_U' (A : H →L[ℂ] H) (t s : ℝ) :
    HasDerivAt (fun s : ℝ => U A (t - s)) (U A (t - s) * (Complex.I • A)) s := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) (-(Complex.I • A)) ((t : ℂ) - s)
  have hh : HasDerivAt (fun s : ℝ => (t : ℂ) - (s : ℂ)) (-1) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_sub (t : ℂ)
  have h2 := h.scomp s hh
  have e : (fun s : ℝ => U A (t - s)) =
      (fun u : ℂ => exp (u • (-(Complex.I • A)))) ∘ (fun s : ℝ => (t : ℂ) - (s : ℂ)) := by
    funext s
    simp only [Function.comp, U_eq]
    push_cast
    rfl
  rw [e]
  refine h2.congr_deriv ?_
  rw [U_eq]
  push_cast
  simp

lemma T1_eq (H0 H1 W : H →L[ℂ] H) (hW : H1 - H0 = H0 * W - W * H0) (t : ℝ) :
    T₁ H0 H1 t = (-Complex.I) • (W * U H0 t - U H0 t * W) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => U H0 (t - s) * W * U H0 s)
      (Complex.I • (U H0 (t - s) * (H1 - H0) * U H0 s)) s := by
    intro s
    have h := ((hasDerivAt_U' H0 t s).mul_const W).mul (hasDerivAt_U H0 s)
    refine h.congr_deriv ?_
    rw [hW]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc,
      mul_neg, neg_mul]
    abel
  have hcont : Continuous (fun s : ℝ => U H0 s) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_U H0 s).continuousAt
  have hcont' : Continuous (fun s : ℝ => U H0 (t - s)) :=
    hcont.comp (continuous_const.sub continuous_id)
  have hint : IntervalIntegrable (fun s : ℝ => Complex.I • (U H0 (t - s) * (H1 - H0) * U H0 s))
      MeasureTheory.volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have e : T₁ H0 H1 t = ∫ s in (0 : ℝ)..t, (-Complex.I) •
      (Complex.I • (U H0 (t - s) * (H1 - H0) * U H0 s)) := by
    unfold T₁
    congr 1
    funext s
    rw [smul_smul]
    simp
  rw [e, intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hint]
  simp [U_zero]

lemma norm_le_one_of_invol [Nontrivial H] (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z)
    (hZZ : Z * Z = 1) : ‖Z‖ ≤ 1 := by
  have h : Z ∈ unitary (H →L[ℂ] H) := by
    rw [Unitary.mem_iff]
    have h1 : star Z = Z := hZ
    rw [h1]
    exact ⟨hZZ, hZZ⟩
  exact (CStarRing.norm_of_mem_unitary h).le

lemma key [Nontrivial H] (Z X : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) (hX : IsSelfAdjoint X)
    (hZZ : Z * Z = 1) (hXX : X * X = 1) (hZX : Z * X = -(X * Z)) (C : ℝ)
    (hC : ∀ (H0 H1 : H →L[ℂ] H), IsSelfAdjoint H0 → IsSelfAdjoint H1 →
      ∀ M : ℝ, (∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖T₁ H0 H1 t‖ ≤ M) →
        ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖U H0 t - U H1 t‖ ≤ C * M) : False := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C ^ 2 + 1)
  have hk1 : (1 : ℝ) < k := by nlinarith [sq_nonneg C]
  have hkpos : (0 : ℝ) < k := by linarith
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 4 * Real.pi * k := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hm]; positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Real.sqrt (4 * Real.pi * (m + Real.pi)) := ⟨_, rfl⟩
  have ha2 : a ^ 2 = 4 * Real.pi * (m + Real.pi) := by
    rw [ha]; exact Real.sq_sqrt (by positivity)
  have hapos : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 (by positivity)
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℝ, Ω = m + 2 * Real.pi := ⟨_, rfl⟩
  have hΩpos : 0 < Ω := by rw [hΩ]; positivity
  have hΩ2 : Ω ^ 2 = m ^ 2 + a ^ 2 := by rw [ha2, hΩ]; ring
  have hΩc : (Ω : ℂ) ^ 2 = (m : ℂ) ^ 2 + (a : ℂ) ^ 2 := by exact_mod_cast hΩ2
  have hreal : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => by simp [IsSelfAdjoint]
  have hXZ : X * Z = -(Z * X) := by rw [hZX]; simp
  obtain ⟨H0, hH0def⟩ : ∃ H0 : H →L[ℂ] H, H0 = (m : ℂ) • Z := ⟨_, rfl⟩
  obtain ⟨H1, hH1def⟩ : ∃ H1 : H →L[ℂ] H, H1 = H0 + (a : ℂ) • X := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : H →L[ℂ] H, W = ((a / (2 * m) : ℝ) : ℂ) • (Z * X) := ⟨_, rfl⟩
  have hH0 : IsSelfAdjoint H0 := by rw [hH0def]; exact (hreal m).smul hZ
  have hH1 : IsSelfAdjoint H1 := by rw [hH1def]; exact hH0.add ((hreal a).smul hX)
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hmpos.ne'
  have e1 : H0 * W = ((a : ℂ) / 2) • X := by
    rw [hH0def, hWdef, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, hZZ, one_mul]
    congr 1
    push_cast
    field_simp
  have e2 : W * H0 = -(((a : ℂ) / 2) • X) := by
    rw [hH0def, hWdef, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, hXZ, mul_neg,
      ← mul_assoc, hZZ, one_mul]
    rw [smul_neg]
    congr 2
    push_cast
    field_simp
  have hW : H1 - H0 = H0 * W - W * H0 := by
    rw [e1, e2, hH1def, sub_neg_eq_add, ← add_smul]
    simp only [add_sub_cancel_left]
    congr 1
    ring
  have hZn := norm_le_one_of_invol Z hZ hZZ
  have hXn := norm_le_one_of_invol X hX hXX
  have hWn : ‖W‖ ≤ a / (2 * m) := by
    rw [hWdef, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : ‖Z * X‖ ≤ 1 := by
      calc ‖Z * X‖ ≤ ‖Z‖ * ‖X‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul hZn hXn (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc a / (2 * m) * ‖Z * X‖ ≤ a / (2 * m) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = a / (2 * m) := mul_one _
  have hT : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ‖T₁ H0 H1 t‖ ≤ a / m := by
    intro t _
    rw [T1_eq H0 H1 W hW t, norm_smul, norm_neg, Complex.norm_I, one_mul]
    have hu := norm_U_le H0 hH0 t
    have h1 : ‖W * U H0 t‖ ≤ a / (2 * m) * 1 := norm_mul_le_of_le hWn hu
    have h2 : ‖U H0 t * W‖ ≤ 1 * (a / (2 * m)) := norm_mul_le_of_le hu hWn
    have h3 : a / (2 * m) * 1 + 1 * (a / (2 * m)) = a / m := by
      field_simp
      ring
    calc ‖W * U H0 t - U H0 t * W‖ ≤ ‖W * U H0 t‖ + ‖U H0 t * W‖ := norm_sub_le _ _
      _ ≤ a / m := by linarith
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := hC H0 H1 hH0 hH1 (a / m) hT (1 / 2) hmem
  -- the two unitaries at time 1/2
  have hU0 : U H0 (1 / 2) = 1 := by
    have e : (-(Complex.I * (((1 / 2 : ℝ)) : ℂ))) • H0
        = ((((-(2 * k * Real.pi) : ℝ)) : ℂ) * Complex.I) • Z := by
      rw [hH0def, smul_smul]
      congr 1
      rw [hm]
      push_cast
      ring
    unfold U
    rw [e, exp_rot Z hZZ (2 * k * Real.pi)]
    · have : Real.cos (2 * k * Real.pi) = 1 := by
        rw [show 2 * (k : ℝ) * Real.pi = k * (2 * Real.pi) by ring]
        exact Real.cos_nat_mul_two_pi k
      rw [this]
      simp
    · rw [show 2 * (k : ℝ) * Real.pi = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi _
  have hH11 : H1 * H1 = ((m : ℂ) ^ 2 + (a : ℂ) ^ 2) • (1 : H →L[ℂ] H) := by
    rw [hH1def, hH0def]
    simp only [add_mul, mul_add, smul_mul_smul_comm, hZZ, hXX, hXZ]
    module
  obtain ⟨J, hJdef⟩ : ∃ J : H →L[ℂ] H, J = ((Ω : ℂ)⁻¹) • H1 := ⟨_, rfl⟩
  have hΩne : (Ω : ℂ) ≠ 0 := by exact_mod_cast hΩpos.ne'
  have hJJ : J * J = 1 := by
    rw [hJdef, smul_mul_smul_comm, hH11, smul_smul, ← hΩc]
    rw [← pow_two, ← mul_pow, inv_mul_cancel₀ hΩne]
    simp
  have hH1J : H1 = (Ω : ℂ) • J := by
    rw [hJdef, smul_smul, mul_inv_cancel₀ hΩne, one_smul]
  have hU1 : U H1 (1 / 2) = -1 := by
    have e : (-(Complex.I * (((1 / 2 : ℝ)) : ℂ))) • H1
        = ((((-((2 * k + 1) * Real.pi) : ℝ)) : ℂ) * Complex.I) • J := by
      rw [hH1J, smul_smul]
      congr 1
      rw [hΩ, hm]
      push_cast
      ring
    unfold U
    rw [e, exp_rot J hJJ ((2 * k + 1) * Real.pi)]
    · have : Real.cos ((2 * k + 1) * Real.pi) = -1 := by
        rw [show (2 * (k : ℝ) + 1) * Real.pi = k * (2 * Real.pi) + Real.pi by ring]
        exact Real.cos_nat_mul_two_pi_add_pi k
      rw [this]
      simp
    · rw [show (2 * (k : ℝ) + 1) * Real.pi = ((2 * k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi _
  rw [hU0, hU1] at h
  have h2 : ‖(1 : H →L[ℂ] H) - -1‖ = 2 := by
    have : (1 : H →L[ℂ] H) - -1 = (2 : ℂ) • (1 : H →L[ℂ] H) := by
      rw [sub_neg_eq_add]
      exact (two_smul ℂ (1 : H →L[ℂ] H)).symm
    rw [this, norm_smul, norm_one]
    simp
  rw [h2] at h
  -- contradiction
  have hpos : 0 < a / m := by positivity
  by_cases hC0 : C ≤ 0
  · nlinarith
  · push Not at hC0
    have h3 : 2 * m ≤ C * a := by
      have h' : 2 ≤ C * a / m := by rwa [mul_div_assoc]
      exact (le_div_iff₀ hmpos).1 h'
    have h4 : (2 * m) ^ 2 ≤ (C * a) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have e3 : (2 * m) ^ 2 = (4 * Real.pi ^ 2) * (16 * (k : ℝ) ^ 2) := by rw [hm]; ring
    have e4 : (C * a) ^ 2 = (4 * Real.pi ^ 2) * (C ^ 2 * (4 * (k : ℝ) + 1)) := by
      rw [mul_pow, ha2, hm]; ring
    rw [e3, e4] at h4
    have h5 : 16 * (k : ℝ) ^ 2 ≤ C ^ 2 * (4 * (k : ℝ) + 1) :=
      le_of_mul_le_mul_left h4 (by positivity)
    have h6 : C ^ 2 * (4 * (k : ℝ) + 1) ≤ ((k : ℝ) - 1) * (4 * (k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith

end hilbert

lemma pauli : ∃ Z X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
    IsSelfAdjoint Z ∧ IsSelfAdjoint X ∧ Z * Z = 1 ∧ X * X = 1 ∧ Z * X = -(X * Z) := by
  let e := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
  have hZs : IsSelfAdjoint (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hXs : IsSelfAdjoint (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨e !![1, 0; 0, -1], e !![0, 1; 1, 0], ?_, ?_, ?_, ?_, ?_⟩
  · show star (e !![1, 0; 0, -1]) = e !![1, 0; 0, -1]
    rw [← map_star]
    exact congrArg e hZs
  · show star (e !![0, 1; 1, 0]) = e !![0, 1; 1, 0]
    rw [← map_star]
    exact congrArg e hXs
  · rw [← map_mul]
    have : (!![1, 0; 0, -1] * !![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]
    exact map_one e
  · rw [← map_mul]
    have : (!![0, 1; 1, 0] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]
    exact map_one e
  · have h : (!![1, 0; 0, -1] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
        = -(!![0, 1; 1, 0] * !![1, 0; 0, -1]) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [← map_mul, h, map_neg, map_mul]

theorem OMA.solution : type_of% @OMA.S_mo_474279.main := by
  rintro ⟨C, hC⟩
  obtain ⟨Z, X, hZ, hX, hZZ, hXX, hZX⟩ := pauli
  exact key Z X hZ hX hZZ hXX hZX C (fun H0 H1 h0 h1 M hM t ht => hC _ H0 H1 h0 h1 M hM t ht)
