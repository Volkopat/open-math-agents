import OMAStatements.S_mo_237077

open OMA.S_mo_237077

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ

lemma hH00 (g : SL2) (t : ℝ) : ((g * expH t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = g 0 0 * Real.exp t := by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [expH, Matrix.mul_apply, Fin.sum_univ_two]
lemma hH01 (g : SL2) (t : ℝ) : ((g * expH t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = g 0 1 * Real.exp (-t) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [expH, Matrix.mul_apply, Fin.sum_univ_two]
lemma hE00 (g : SL2) (t : ℝ) : ((g * expE t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = g 0 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [expE, Matrix.mul_apply, Fin.sum_univ_two]
lemma hE01 (g : SL2) (t : ℝ) : ((g * expE t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = g 0 0 * t + g 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [expE, Matrix.mul_apply, Fin.sum_univ_two]
lemma hF00 (g : SL2) (t : ℝ) : ((g * expF t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = g 0 0 + g 0 1 * t := by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [expF, Matrix.mul_apply, Fin.sum_univ_two]
lemma hF01 (g : SL2) (t : ℝ) : ((g * expF t : SL2) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = g 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]; simp [expF, Matrix.mul_apply, Fin.sum_univ_two]

lemma Dpos (g : SL2) : 0 < g 0 0 ^ 2 + g 0 1 ^ 2 := by
  by_contra h
  have h0 : g 0 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]
  have h1 : g 0 1 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 0 1)]
  have := g.2
  rw [Matrix.det_fin_two, h0, h1] at this
  simp at this

noncomputable def f1 (g : SL2) : ℝ := 1 / ((g 0 0) ^ 2 + (g 0 1) ^ 2)

lemma dsum {A B : ℝ → ℝ} {a' b' : ℝ} (hA : HasDerivAt A a' 0) (hB : HasDerivAt B b' 0) :
    HasDerivAt (fun t => A t ^ 2 + B t ^ 2) (2 * A 0 * a' + 2 * B 0 * b') 0 := by
  have h := (hA.pow 2).add (hB.pow 2)
  exact h.congr_deriv (by simp)

lemma dQ {A B : ℝ → ℝ} {a' b' : ℝ} (hA : HasDerivAt A a' 0) (hB : HasDerivAt B b' 0)
    (hD : A 0 ^ 2 + B 0 ^ 2 ≠ 0) :
    HasDerivAt (fun t => 1 / (A t ^ 2 + B t ^ 2))
      (-(2 * A 0 * a' + 2 * B 0 * b') / (A 0 ^ 2 + B 0 ^ 2) ^ 2) 0 := by
  have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div (dsum hA hB) hD
  refine this.congr_deriv ?_
  ring

lemma dR1 {A B : ℝ → ℝ} {a' b' : ℝ} (hA : HasDerivAt A a' 0) (hB : HasDerivAt B b' 0)
    (hD : A 0 ^ 2 + B 0 ^ 2 ≠ 0) :
    HasDerivAt (fun t => -(2 * A t ^ 2 - 2 * B t ^ 2) / (A t ^ 2 + B t ^ 2) ^ 2)
      (((-(2 * (2 * A 0 * a') - 2 * (2 * B 0 * b'))) * (A 0 ^ 2 + B 0 ^ 2) ^ 2
        - (-(2 * A 0 ^ 2 - 2 * B 0 ^ 2)) * (2 * (A 0 ^ 2 + B 0 ^ 2) * (2 * A 0 * a' + 2 * B 0 * b')))
        / ((A 0 ^ 2 + B 0 ^ 2) ^ 2) ^ 2) 0 := by
  have hn : HasDerivAt (fun t => -(2 * A t ^ 2 - 2 * B t ^ 2))
      (-(2 * (2 * A 0 * a') - 2 * (2 * B 0 * b'))) 0 := by
    have h := (((hA.pow 2).const_mul 2).sub ((hB.pow 2).const_mul 2)).neg
    exact h.congr_deriv (by simp)
  have hd := (dsum hA hB).pow 2
  have := hn.fun_div hd (pow_ne_zero 2 hD)
  refine this.congr_deriv ?_
  simp

lemma dR2 {A B : ℝ → ℝ} {a' b' : ℝ} (hA : HasDerivAt A a' 0) (hB : HasDerivAt B b' 0)
    (hD : A 0 ^ 2 + B 0 ^ 2 ≠ 0) :
    HasDerivAt (fun t => -(2 * A t * B t) / (A t ^ 2 + B t ^ 2) ^ 2)
      (((-(2 * (a' * B 0 + A 0 * b'))) * (A 0 ^ 2 + B 0 ^ 2) ^ 2
        - (-(2 * A 0 * B 0)) * (2 * (A 0 ^ 2 + B 0 ^ 2) * (2 * A 0 * a' + 2 * B 0 * b')))
        / ((A 0 ^ 2 + B 0 ^ 2) ^ 2) ^ 2) 0 := by
  have hn : HasDerivAt (fun t => -(2 * A t * B t)) (-(2 * (a' * B 0 + A 0 * b'))) 0 := by
    have h := (((hA.const_mul 2).mul hB)).neg
    exact h.congr_deriv (by simp; ring)
  have hd := (dsum hA hB).pow 2
  have := hn.fun_div hd (pow_ne_zero 2 hD)
  refine this.congr_deriv ?_
  simp


lemma cHA (g : SL2) : HasDerivAt (fun t : ℝ => g 0 0 * Real.exp t) (g 0 0) 0 := by
  have h := (Real.hasDerivAt_exp 0).const_mul (g 0 0)
  exact h.congr_deriv (by simp)

lemma cHB (g : SL2) : HasDerivAt (fun t : ℝ => g 0 1 * Real.exp (-t)) (-g 0 1) 0 := by
  have h := (hasDerivAt_neg (0 : ℝ)).exp.const_mul (g 0 1)
  exact h.congr_deriv (by simp)

lemma cEB (g : SL2) : HasDerivAt (fun t : ℝ => g 0 0 * t + g 0 1) (g 0 0) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (g 0 0)).add_const (g 0 1)
  exact h.congr_deriv (by simp)

lemma cFA (g : SL2) : HasDerivAt (fun t : ℝ => g 0 0 + g 0 1 * t) (g 0 1) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (g 0 1)).const_add (g 0 0)
  exact h.congr_deriv (by simp)

lemma lH1 : lie expH f1 = fun g => -(2 * g 0 0 ^ 2 - 2 * g 0 1 ^ 2) / (g 0 0 ^ 2 + g 0 1 ^ 2) ^ 2 := by
  funext g
  have hD := (Dpos g).ne'
  unfold lie f1
  simp only [hH00, hH01]
  rw [(dQ (cHA g) (cHB g) (by simpa using hD)).deriv]
  simp
  field_simp
  ring

lemma lE1 : lie expE f1 = fun g => -(2 * g 0 0 * g 0 1) / (g 0 0 ^ 2 + g 0 1 ^ 2) ^ 2 := by
  funext g
  have hD := (Dpos g).ne'
  unfold lie f1
  simp only [hE00, hE01]
  rw [(dQ (hasDerivAt_const (0 : ℝ) (g 0 0)) (cEB g) (by simpa using hD)).deriv]
  simp
  field_simp

lemma lF1 : lie expF f1 = fun g => -(2 * g 0 0 * g 0 1) / (g 0 0 ^ 2 + g 0 1 ^ 2) ^ 2 := by
  funext g
  have hD := (Dpos g).ne'
  unfold lie f1
  simp only [hF00, hF01]
  rw [(dQ (cFA g) (hasDerivAt_const (0 : ℝ) (g 0 1)) (by simpa using hD)).deriv]
  simp

lemma lHH1 (g : SL2) : lie expH (lie expH f1) g =
    4 * (g 0 0 ^ 4 - 6 * g 0 0 ^ 2 * g 0 1 ^ 2 + g 0 1 ^ 4) / (g 0 0 ^ 2 + g 0 1 ^ 2) ^ 3 := by
  have hD := (Dpos g).ne'
  have e : lie expH (lie expH f1) g = deriv (fun t => lie expH f1 (g * expH t)) 0 := rfl
  rw [e]
  simp only [lH1, hH00, hH01]
  rw [(dR1 (cHA g) (cHB g) (by simpa using hD)).deriv]
  simp
  field_simp
  ring

lemma lEE1 (g : SL2) : lie expE (lie expE f1) g =
    -2 * g 0 0 ^ 2 * (g 0 0 ^ 2 - 3 * g 0 1 ^ 2) / (g 0 0 ^ 2 + g 0 1 ^ 2) ^ 3 := by
  have hD := (Dpos g).ne'
  have e : lie expE (lie expE f1) g = deriv (fun t => lie expE f1 (g * expE t)) 0 := rfl
  rw [e]
  simp only [lE1, hE00, hE01]
  rw [(dR2 (hasDerivAt_const (0 : ℝ) (g 0 0)) (cEB g) (by simpa using hD)).deriv]
  simp
  field_simp
  ring

lemma lFF1 (g : SL2) : lie expF (lie expF f1) g =
    2 * g 0 1 ^ 2 * (3 * g 0 0 ^ 2 - g 0 1 ^ 2) / (g 0 0 ^ 2 + g 0 1 ^ 2) ^ 3 := by
  have hD := (Dpos g).ne'
  have e : lie expF (lie expF f1) g = deriv (fun t => lie expF f1 (g * expF t)) 0 := rfl
  rw [e]
  simp only [lF1, hF00, hF01]
  rw [(dR2 (cFA g) (hasDerivAt_const (0 : ℝ) (g 0 1)) (by simpa using hD)).deriv]
  simp
  field_simp
  ring

lemma lEF1 (g : SL2) : lie expE (lie expF f1) g =
    -2 * g 0 0 ^ 2 * (g 0 0 ^ 2 - 3 * g 0 1 ^ 2) / (g 0 0 ^ 2 + g 0 1 ^ 2) ^ 3 := by
  have hD := (Dpos g).ne'
  have e : lie expE (lie expF f1) g = deriv (fun t => lie expF f1 (g * expE t)) 0 := rfl
  rw [e]
  simp only [lF1, hE00, hE01]
  rw [(dR2 (hasDerivAt_const (0 : ℝ) (g 0 0)) (cEB g) (by simpa using hD)).deriv]
  simp
  field_simp
  ring

lemma lFE1 (g : SL2) : lie expF (lie expE f1) g =
    2 * g 0 1 ^ 2 * (3 * g 0 0 ^ 2 - g 0 1 ^ 2) / (g 0 0 ^ 2 + g 0 1 ^ 2) ^ 3 := by
  have hD := (Dpos g).ne'
  have e : lie expF (lie expE f1) g = deriv (fun t => lie expE f1 (g * expF t)) 0 := rfl
  rw [e]
  simp only [lE1, hF00, hF01]
  rw [(dR2 (cFA g) (hasDerivAt_const (0 : ℝ) (g 0 1)) (by simpa using hD)).deriv]
  simp
  field_simp
  ring

noncomputable def f2 (g : SL2) : ℝ := g 0 0 * g 0 1

lemma lH2 : lie expH f2 = fun _ => 0 := by
  funext g
  unfold lie f2
  simp only [hH00, hH01]
  have h : (fun t : ℝ => g 0 0 * Real.exp t * (g 0 1 * Real.exp (-t))) = fun _ => g 0 0 * g 0 1 := by
    funext t
    rw [mul_mul_mul_comm, ← Real.exp_add]
    simp
  rw [h]
  simp

lemma lE2 : lie expE f2 = fun g => g 0 0 ^ 2 := by
  funext g
  unfold lie f2
  simp only [hE00, hE01]
  have h : HasDerivAt (fun t : ℝ => g 0 0 * (g 0 0 * t + g 0 1)) (g 0 0 ^ 2) 0 :=
    ((hasDerivAt_const (0 : ℝ) (g 0 0)).mul (cEB g)).congr_deriv (by simp; ring)
  exact h.deriv

lemma lF2 : lie expF f2 = fun g => g 0 1 ^ 2 := by
  funext g
  unfold lie f2
  simp only [hF00, hF01]
  have h : HasDerivAt (fun t : ℝ => (g 0 0 + g 0 1 * t) * g 0 1) (g 0 1 ^ 2) 0 :=
    ((cFA g).mul (hasDerivAt_const (0 : ℝ) (g 0 1))).congr_deriv (by simp; ring)
  exact h.deriv

lemma lHH2 (g : SL2) : lie expH (lie expH f2) g = 0 := by
  have e : lie expH (lie expH f2) g = deriv (fun t => lie expH f2 (g * expH t)) 0 := rfl
  rw [e, lH2]
  simp

lemma lEE2 (g : SL2) : lie expE (lie expE f2) g = 0 := by
  have e : lie expE (lie expE f2) g = deriv (fun t => lie expE f2 (g * expE t)) 0 := rfl
  rw [e, lE2]
  simp [hE00]

lemma lFF2 (g : SL2) : lie expF (lie expF f2) g = 0 := by
  have e : lie expF (lie expF f2) g = deriv (fun t => lie expF f2 (g * expF t)) 0 := rfl
  rw [e, lF2]
  simp [hF01]

lemma lEF2 (g : SL2) : lie expE (lie expF f2) g = 2 * g 0 0 * g 0 1 := by
  have e : lie expE (lie expF f2) g = deriv (fun t => lie expF f2 (g * expE t)) 0 := rfl
  rw [e, lF2]
  simp only [hE01]
  have h : HasDerivAt (fun t : ℝ => (g 0 0 * t + g 0 1) ^ 2) (2 * g 0 0 * g 0 1) 0 :=
    (cEB g).pow 2 |>.congr_deriv (by simp; ring)
  exact h.deriv

lemma lFE2 (g : SL2) : lie expF (lie expE f2) g = 2 * g 0 0 * g 0 1 := by
  have e : lie expF (lie expE f2) g = deriv (fun t => lie expE f2 (g * expF t)) 0 := rfl
  rw [e, lE2]
  simp only [hF00]
  have h : HasDerivAt (fun t : ℝ => (g 0 0 + g 0 1 * t) ^ 2) (2 * g 0 0 * g 0 1) 0 :=
    (cFA g).pow 2 |>.congr_deriv (by simp)
  exact h.deriv

theorem OMA.solution : type_of% @OMA.S_mo_237077.main := by
  refine ⟨⟨fun m => 1 / (m 0 0 ^ 2 + m 0 1 ^ 2), ?_, ?_, ⟨1, ?_⟩⟩,
    ⟨fun m => m 0 0 * m 0 1, ?_, ?_, ⟨expE 1, ?_⟩⟩⟩
  · apply ContDiffOn.div contDiffOn_const
    · fun_prop
    · intro x hx
      exact hx
  · intro g
    show casimir f1 g = 0
    unfold casimir
    rw [lHH1, lEF1, lFE1]
    have hD := (Dpos g).ne'
    field_simp
    ring
  · show laplacian f1 1 ≠ 0
    unfold laplacian
    rw [lHH1, lEE1, lFF1]
    norm_num
  · fun_prop
  · intro g
    show laplacian f2 g = 0
    unfold laplacian
    rw [lHH2, lEE2, lFF2]
    simp
  · show casimir f2 (expE 1) ≠ 0
    unfold casimir
    rw [lHH2, lEF2, lFE2]
    simp [expE]
