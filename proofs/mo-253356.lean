import OMAStatements.S_mo_253356

open OMA.S_mo_253356

lemma key253356 (a b c d p q r s : ℝ) (h1 : a * a + b * c = -1) (h2 : a * b + b * d = 0)
    (h3 : c * a + d * c = 0) (h5 : p * p + q * r = -1) (h6 : p * q + q * s = 0)
    (h7 : r * p + s * r = 0) (h9 : a * p + b * r + p * a + q * c = 0) : False := by
  have hd : d = -a := by
    by_contra h
    have hne : a + d ≠ 0 := fun h' => h (by linarith)
    have hb : b = 0 := by
      have : b * (a + d) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hne
    have hc : c = 0 := by
      have : c * (a + d) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hne
    subst hb hc
    nlinarith [sq_nonneg a]
  have hs : s = -p := by
    by_contra h
    have hne : p + s ≠ 0 := fun h' => h (by linarith)
    have hq : q = 0 := by
      have : q * (p + s) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hne
    have hr : r = 0 := by
      have : r * (p + s) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hne
    subst hq hr
    nlinarith [sq_nonneg p]
  have hx : b * c ≤ -1 := by nlinarith [sq_nonneg a]
  have hy : q * r ≤ -1 := by nlinarith [sq_nonneg p]
  have e : 4 * (a * a) * (p * p) = (b * r + c * q) ^ 2 := by
    have h2 : 2 * (a * p) = -(b * r + c * q) := by linarith
    calc 4 * (a * a) * (p * p) = (2 * (a * p)) ^ 2 := by ring
      _ = (b * r + c * q) ^ 2 := by rw [h2]; ring
  have e2 : (b * r + c * q) ^ 2 - 4 * ((b * c) * (q * r)) = (b * r - c * q) ^ 2 := by ring
  have h8 : a * a = -1 - b * c := by linarith
  have h10 : p * p = -1 - q * r := by linarith
  rw [h8, h10] at e
  nlinarith [sq_nonneg (b * r - c * q)]

theorem OMA.solution : type_of% @OMA.S_mo_253356.main := by
  refine ⟨Matrix.of ![![Complex.I, 0], ![0, -Complex.I]], Matrix.of ![![0, 1], ![-1, 0]],
    ?_, ?_, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ?_⟩
  · simp [Matrix.det_fin_two]
  · simp [Matrix.det_fin_two]
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.trace_fin_two]
  · intro R hR ⟨g, hA, hB⟩
    set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] with hAdef
    set B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![-1, 0]] with hBdef
    set G : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) with hG
    set H : Matrix (Fin 2) (Fin 2) ℂ := ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) with hH
    have hGH : G * H = 1 := by simp [hG, hH]
    have hHG : H * G = 1 := by simp [hG, hH]
    have hAA : A * A = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hAdef, Matrix.mul_apply, Fin.sum_univ_two]
    have hBB : B * B = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hBdef, Matrix.mul_apply, Fin.sum_univ_two]
    have hAB : A * B + B * A = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hAdef, hBdef]
    set A' := G * A * H with hA'
    set B' := G * B * H with hB'
    have cAA : A' * A' = -1 := by
      calc A' * A' = G * (A * (H * G) * A) * H := by simp only [hA', Matrix.mul_assoc]
        _ = G * (A * A) * H := by rw [hHG]; simp [Matrix.mul_assoc]
        _ = -1 := by
          rw [hAA]
          have : G * (-1 : Matrix (Fin 2) (Fin 2) ℂ) * H = -(G * H) := by simp
          rw [this, hGH]
    have cBB : B' * B' = -1 := by
      calc B' * B' = G * (B * (H * G) * B) * H := by simp only [hB', Matrix.mul_assoc]
        _ = G * (B * B) * H := by rw [hHG]; simp [Matrix.mul_assoc]
        _ = -1 := by
          rw [hBB]
          have : G * (-1 : Matrix (Fin 2) (Fin 2) ℂ) * H = -(G * H) := by simp
          rw [this, hGH]
    have cAB : A' * B' + B' * A' = 0 := by
      have e1 : A' * B' = G * (A * B) * H := by
        calc A' * B' = G * (A * (H * G) * B) * H := by simp only [hA', hB', Matrix.mul_assoc]
          _ = G * (A * B) * H := by rw [hHG]; simp [Matrix.mul_assoc]
      have e2 : B' * A' = G * (B * A) * H := by
        calc B' * A' = G * (B * (H * G) * A) * H := by simp only [hA', hB', Matrix.mul_assoc]
          _ = G * (B * A) * H := by rw [hHG]; simp [Matrix.mul_assoc]
      rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, hAB]; simp
    have rA : ∀ i j, (A' i j).im = 0 := fun i j => hR _ (hA i j)
    have rB : ∀ i j, (B' i j).im = 0 := fun i j => hR _ (hB i j)
    have eqc : ∀ (z : ℂ), z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext (by simp) (by simp [hz])
    obtain ⟨a, ha⟩ : ∃ a : ℝ, A' 0 0 = a := ⟨_, eqc _ (rA 0 0)⟩
    obtain ⟨b, hb⟩ : ∃ a : ℝ, A' 0 1 = a := ⟨_, eqc _ (rA 0 1)⟩
    obtain ⟨c, hc⟩ : ∃ a : ℝ, A' 1 0 = a := ⟨_, eqc _ (rA 1 0)⟩
    obtain ⟨d, hd⟩ : ∃ a : ℝ, A' 1 1 = a := ⟨_, eqc _ (rA 1 1)⟩
    obtain ⟨p, hp⟩ : ∃ a : ℝ, B' 0 0 = a := ⟨_, eqc _ (rB 0 0)⟩
    obtain ⟨q, hq⟩ : ∃ a : ℝ, B' 0 1 = a := ⟨_, eqc _ (rB 0 1)⟩
    obtain ⟨r, hr⟩ : ∃ a : ℝ, B' 1 0 = a := ⟨_, eqc _ (rB 1 0)⟩
    obtain ⟨s, hs⟩ : ∃ a : ℝ, B' 1 1 = a := ⟨_, eqc _ (rB 1 1)⟩
    have eA : ∀ i j, (A' * A') i j = (-1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => by rw [cAA]
    have eB : ∀ i j, (B' * B') i j = (-1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => by rw [cBB]
    have eC : ∀ i j, (A' * B' + B' * A') i j = 0 := fun i j => by rw [cAB]; rfl
    have h00 := eA 0 0
    have h01 := eA 0 1
    have h10 := eA 1 0
    have g00 := eB 0 0
    have g01 := eB 0 1
    have g10 := eB 1 0
    have k00 := eC 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 g00 g01 g10 k00
    simp only [ha, hb, hc, hd, hp, hq, hr, hs] at h00 h01 h10 g00 g01 g10 k00
    refine key253356 a b c d p q r s ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact_mod_cast (by push_cast; linear_combination h00 : ((a * a + b * c : ℝ) : ℂ) = ((-1 : ℝ) : ℂ))
    · exact_mod_cast (by push_cast; linear_combination h01 : ((a * b + b * d : ℝ) : ℂ) = ((0 : ℝ) : ℂ))
    · exact_mod_cast (by push_cast; linear_combination h10 : ((c * a + d * c : ℝ) : ℂ) = ((0 : ℝ) : ℂ))
    · exact_mod_cast (by push_cast; linear_combination g00 : ((p * p + q * r : ℝ) : ℂ) = ((-1 : ℝ) : ℂ))
    · exact_mod_cast (by push_cast; linear_combination g01 : ((p * q + q * s : ℝ) : ℂ) = ((0 : ℝ) : ℂ))
    · exact_mod_cast (by push_cast; linear_combination g10 : ((r * p + s * r : ℝ) : ℂ) = ((0 : ℝ) : ℂ))
    · exact_mod_cast (by push_cast; linear_combination k00 : ((a * p + b * r + p * a + q * c : ℝ) : ℂ) = ((0 : ℝ) : ℂ))
