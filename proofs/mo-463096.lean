import OMAStatements.S_mo_463096

open OMA.S_mo_463096

def Gp (a b c d : ℝ) : Prop :=
  a ^ 4 - (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 4) * a ^ 2 + 2 * (a + b + c + d) * a
    - (a * b * c * d) ^ 2 = 0

lemma pair_eq {a b c d : ℝ} (ha : Gp a b c d) (hb : Gp b a c d) (hab : a ≠ b) :
    2 * (c + d) = (a + b) * (c ^ 2 + d ^ 2 + 2) := by
  unfold Gp at ha hb
  have h : (a - b) * (2 * (c + d) - (a + b) * (c ^ 2 + d ^ 2 + 2)) = 0 := by
    linear_combination ha - hb
  have h2 := (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hab)
  linarith

lemma pair_contra {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (e1 : 2 * (c + d) = (a + b) * (c ^ 2 + d ^ 2 + 2))
    (e2 : 2 * (a + b) = (c + d) * (a ^ 2 + b ^ 2 + 2)) : False := by
  have hu : 0 < a + b := add_pos ha hb
  have hv : 0 < c + d := add_pos hc hd
  have h1 : (a + b) * ((c + d) ^ 2 / 2 + 2) ≤ 2 * (c + d) := by
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ hu.le
    nlinarith [sq_nonneg (c - d)]
  have h2 : (c + d) * ((a + b) ^ 2 / 2 + 2) ≤ 2 * (a + b) := by
    rw [e2]
    apply mul_le_mul_of_nonneg_left _ hv.le
    nlinarith [sq_nonneg (a - b)]
  nlinarith [mul_pos (mul_pos hu hv) (add_pos hu hv)]

lemma three_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (Ga : Gp a a a b) (Gb : Gp b a a a) : False := by
  have Ga' : Gp a b a a := by unfold Gp at *; linear_combination Ga
  have E0 := pair_eq Ga' Gb hab
  have E : (a + b) * (a ^ 2 + 1) = 2 * a := by linear_combination (-1 / 2 : ℝ) * E0
  have hb2 : 6 * a = b * (3 * a ^ 2 + 2 + a ^ 6) := by
    unfold Gp at Gb
    have h : b * (6 * a - b * (3 * a ^ 2 + 2 + a ^ 6)) = 0 := by linear_combination Gb
    have := (mul_eq_zero.1 h).resolve_left hb.ne'
    linarith
  have ha1 : a ^ 2 < 1 := by nlinarith [mul_pos hb (by positivity : (0:ℝ) < a ^ 2 + 1)]
  have hba : b < a := by nlinarith [mul_pos ha ha, sq_nonneg a, pow_pos ha 3]
  have hR : 3 * a ^ 2 + 2 + a ^ 6 < 6 := by
    have h6 : a ^ 6 < 1 := by
      have : a ^ 6 = (a ^ 2) ^ 3 := by ring
      rw [this]
      exact pow_lt_one₀ (by positivity) ha1 (by norm_num)
    linarith
  nlinarith [mul_pos ha (by positivity : (0:ℝ) < 3 * a ^ 2 + 2 + a ^ 6),
    mul_pos (sub_pos.2 hba) (by positivity : (0:ℝ) < 3 * a ^ 2 + 2 + a ^ 6),
    mul_pos ha (sub_pos.2 hR)]

lemma triple {x y z w : ℝ} (hx : 0 < x) (hw : 0 < w)
    (Gx : Gp x y z w) (Gw : Gp w x y z) (h1 : x = y) (h2 : y = z) : w = x := by
  subst h1
  subst h2
  by_contra h
  exact three_one hx hw (Ne.symm h) Gx Gw

lemma all_eq {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (G1 : Gp a b c d) (G2 : Gp b a c d) (G3 : Gp c a b d) (G4 : Gp d a b c) :
    a = b ∧ b = c ∧ c = d := by
  have p1 : a = b ∨ c = d := by
    by_contra h
    push Not at h
    have G3' : Gp c d a b := by unfold Gp at *; linear_combination G3
    have G4' : Gp d c a b := by unfold Gp at *; linear_combination G4
    exact pair_contra ha hb hc hd (pair_eq G1 G2 h.1) (pair_eq G3' G4' h.2)
  have p2 : a = c ∨ b = d := by
    by_contra h
    push Not at h
    have G1' : Gp a c b d := by unfold Gp at *; linear_combination G1
    have G3' : Gp c a b d := G3
    have G2' : Gp b d a c := by unfold Gp at *; linear_combination G2
    have G4' : Gp d b a c := by unfold Gp at *; linear_combination G4
    exact pair_contra ha hc hb hd (pair_eq G1' G3' h.1) (pair_eq G2' G4' h.2)
  have p3 : a = d ∨ b = c := by
    by_contra h
    push Not at h
    have G1' : Gp a d b c := by unfold Gp at *; linear_combination G1
    have G4' : Gp d a b c := G4
    have G2' : Gp b c a d := by unfold Gp at *; linear_combination G2
    have G3' : Gp c b a d := by unfold Gp at *; linear_combination G3
    exact pair_contra ha hd hb hc (pair_eq G1' G4' h.1) (pair_eq G2' G3' h.2)
  rcases p1 with h1 | h1 <;> rcases p2 with h2 | h2 <;> rcases p3 with h3 | h3
  · exact ⟨h1, by linarith, by linarith⟩
  · have := triple ha hd G1 G4 h1 (by linarith)
    exact ⟨h1, by linarith, by linarith⟩
  · have G1' : Gp a b d c := by unfold Gp at *; linear_combination G1
    have := triple (z := d) (w := c) ha hc G1' G3 h1 (by linarith)
    exact ⟨h1, by linarith, by linarith⟩
  · exact ⟨h1, by linarith, by linarith⟩
  · have G1' : Gp a c d b := by unfold Gp at *; linear_combination G1
    have := triple (y := c) (z := d) (w := b) ha hb G1' G2 h2 h1
    exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, h1⟩
  · exact ⟨by linarith, by linarith, h1⟩
  · have G2' : Gp b c d a := by unfold Gp at *; linear_combination G2
    have := triple (y := c) (z := d) (w := a) hb ha G2' G1 h3 h1
    exact ⟨by linarith, h3, h1⟩

lemma sqrt_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (a ^ 2 * b ^ 2) = a * b := by
  rw [← mul_pow, Real.sqrt_sq (by positivity)]

lemma sys_to_G {y1 y2 y3 y4 : ℝ} (h1 : 0 < y1)
    (h : 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 + y2 ^ 2 * y3 ^ 2 * y4 ^ 2
        - 2 * (y2 ^ 2 / (y1 * y2) + y3 ^ 2 / (y1 * y3) + y4 ^ 2 / (y1 * y4)) = 0)
    (_h2 : 0 < y2) (_h3 : 0 < y3) (_h4 : 0 < y4) : Gp y1 y2 y3 y4 := by
  unfold Gp
  have e : y1 ^ 4 - (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 + 4) * y1 ^ 2 + 2 * (y1 + y2 + y3 + y4) * y1
      - (y1 * y2 * y3 * y4) ^ 2 = -(y1 ^ 2 * (2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2 + y2 ^ 2 * y3 ^ 2 * y4 ^ 2
        - 2 * (y2 ^ 2 / (y1 * y2) + y3 ^ 2 / (y1 * y3) + y4 ^ 2 / (y1 * y4)))) := by
    field_simp
    ring
  rw [e, h]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_463096.main := by
  intro x₁ x₂ x₃ x₄
  constructor
  · rintro ⟨p1, p2, p3, p4, e1, e2, e3, e4⟩
    obtain ⟨y1, hy1, rfl⟩ : ∃ y : ℝ, 0 < y ∧ x₁ = y ^ 2 :=
      ⟨Real.sqrt x₁, Real.sqrt_pos.2 p1, (Real.sq_sqrt p1.le).symm⟩
    obtain ⟨y2, hy2, rfl⟩ : ∃ y : ℝ, 0 < y ∧ x₂ = y ^ 2 :=
      ⟨Real.sqrt x₂, Real.sqrt_pos.2 p2, (Real.sq_sqrt p2.le).symm⟩
    obtain ⟨y3, hy3, rfl⟩ : ∃ y : ℝ, 0 < y ∧ x₃ = y ^ 2 :=
      ⟨Real.sqrt x₃, Real.sqrt_pos.2 p3, (Real.sq_sqrt p3.le).symm⟩
    obtain ⟨y4, hy4, rfl⟩ : ∃ y : ℝ, 0 < y ∧ x₄ = y ^ 2 :=
      ⟨Real.sqrt x₄, Real.sqrt_pos.2 p4, (Real.sq_sqrt p4.le).symm⟩
    simp only [sqrt_prod hy1 hy2, sqrt_prod hy1 hy3, sqrt_prod hy1 hy4, sqrt_prod hy2 hy3,
      sqrt_prod hy2 hy4, sqrt_prod hy3 hy4] at e1 e2 e3 e4
    have G1 : Gp y1 y2 y3 y4 := sys_to_G hy1 e1 hy2 hy3 hy4
    have G2 : Gp y2 y1 y3 y4 := sys_to_G hy2 (by linear_combination e2) hy1 hy3 hy4
    have G3 : Gp y3 y1 y2 y4 := sys_to_G hy3 (by linear_combination e3) hy1 hy2 hy4
    have G4 : Gp y4 y1 y2 y3 := sys_to_G hy4 (by linear_combination e4) hy1 hy2 hy3
    obtain ⟨h12, h23, h34⟩ := all_eq hy1 hy2 hy3 hy4 G1 G2 G3 G4
    subst h12
    subst h23
    subst h34
    unfold Gp at G1
    have h : y1 ^ 2 * ((y1 ^ 2 - 1) * (y1 ^ 4 + y1 ^ 2 + 4)) = 0 := by
      linear_combination -G1
    have h0 : y1 ^ 2 ≠ 0 := by positivity
    have h5 := (mul_eq_zero.1 h).resolve_left h0
    have h6 : y1 ^ 4 + y1 ^ 2 + 4 ≠ 0 := by positivity
    have h7 : y1 ^ 2 - 1 = 0 := (mul_eq_zero.1 h5).resolve_right h6
    have h8 : y1 ^ 2 = 1 := by linarith
    exact ⟨h8, h8, h8, h8⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num
