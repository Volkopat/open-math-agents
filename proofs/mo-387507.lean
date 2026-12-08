import OMAStatements.S_mo_387507

open OMA.S_mo_387507

lemma m387507_ell {b x y : ℝ} (hb : 0 < b) (h : x ^ 2 / 1 ^ 2 + y ^ 2 / b ^ 2 = 1) :
    y ^ 2 = b ^ 2 * (1 - x ^ 2) := by
  have h2 : y ^ 2 / b ^ 2 = 1 - x ^ 2 := by linarith
  field_simp at h2
  linarith

lemma m387507_abs_mul {u v M N : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ N) : |u * v| ≤ M * N := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

lemma m387507_xle {b x y : ℝ} (hb : 0 < b) (h : y ^ 2 = b ^ 2 * (1 - x ^ 2)) : |x| ≤ 1 := by
  have h1 : 0 ≤ 1 - x ^ 2 := by
    by_contra hc
    push Not at hc
    have := mul_neg_of_pos_of_neg (pow_pos hb 2) hc
    nlinarith [sq_nonneg y]
  apply abs_le_of_sq_le_sq (by nlinarith) (by norm_num)

lemma m387507_yle {b x y : ℝ} (hb : 0 < b) (h : y ^ 2 = b ^ 2 * (1 - x ^ 2)) : |y| ≤ b := by
  apply abs_le_of_sq_le_sq _ hb.le
  nlinarith [sq_nonneg x, pow_pos hb 2]

lemma m387507_small {x y : ℝ} (h : y ^ 2 = (1 / 10000 : ℝ) ^ 2 * (1 - x ^ 2))
    (hx : x ≤ -1 + 3 * (1 / 10000 : ℝ) ∨ 1 - 3 * (1 / 10000 : ℝ) ≤ x) :
    |y| ≤ (1 / 10000 : ℝ) / 30 := by
  have hx2 : (1 - 3 * (1 / 10000 : ℝ)) ^ 2 ≤ x ^ 2 := by
    rcases hx with hx | hx <;> nlinarith
  apply abs_le_of_sq_le_sq _ (by norm_num)
  nlinarith

lemma m387507_K {xA xB xC yA yB yC : ℝ}
    (hA : yA ^ 2 = (1 / 10000 : ℝ) ^ 2 * (1 - xA ^ 2))
    (hB : yB ^ 2 = (1 / 10000 : ℝ) ^ 2 * (1 - xB ^ 2))
    (hC : yC ^ 2 = (1 / 10000 : ℝ) ^ 2 * (1 - xC ^ 2))
    (hfar : 2 - 3 * (1 / 10000 : ℝ) ≤ xC - xA) :
    |(xB - xA) * (yC - yA) - (xC - xA) * (yB - yA)| ≤ 2.2 * (1 / 10000 : ℝ) := by
  have hb : (0 : ℝ) < 1 / 10000 := by norm_num
  have hxA := m387507_xle hb hA
  have hxB := m387507_xle hb hB
  have hxC := m387507_xle hb hC
  have hyB := m387507_yle hb hB
  rw [abs_le] at hxA hxB hxC
  have hyA := m387507_small hA (Or.inl (by linarith))
  have hyC := m387507_small hC (Or.inr (by linarith))
  have hid : (xB - xA) * (yC - yA) - (xC - xA) * (yB - yA)
      = (xA - xC) * yB + xB * (yC - yA) + xC * yA - xA * yC := by ring
  rw [hid]
  have e1 : |(xA - xC) * yB| ≤ 2 * (1 / 10000 : ℝ) :=
    m387507_abs_mul (by rw [abs_le]; constructor <;> linarith) hyB
  have e2 : |xB * (yC - yA)| ≤ 1 * ((1 / 10000 : ℝ) / 15) := by
    apply m387507_abs_mul (by rw [abs_le]; constructor <;> linarith)
    have := abs_sub (yC) (yA)
    linarith
  have e3 : |xC * yA| ≤ 1 * ((1 / 10000 : ℝ) / 30) :=
    m387507_abs_mul (by rw [abs_le]; constructor <;> linarith) hyA
  have e4 : |xA * yC| ≤ 1 * ((1 / 10000 : ℝ) / 30) :=
    m387507_abs_mul (by rw [abs_le]; constructor <;> linarith) hyC
  have a1 := abs_add_le ((xA - xC) * yB + xB * (yC - yA) + xC * yA) (-(xA * yC))
  have a2 := abs_add_le ((xA - xC) * yB + xB * (yC - yA)) (xC * yA)
  have a3 := abs_add_le ((xA - xC) * yB) (xB * (yC - yA))
  rw [abs_neg] at a1
  have : (xA - xC) * yB + xB * (yC - yA) + xC * yA - xA * yC
      = (xA - xC) * yB + xB * (yC - yA) + xC * yA + -(xA * yC) := by ring
  rw [this]
  norm_num at *
  linarith

lemma m387507_d {u v : ℝ × ℝ} : d u v ≤ |u.1 - v.1| + |u.2 - v.2| := by
  unfold d
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [abs_nonneg (u.1 - v.1), abs_nonneg (u.2 - v.2), sq_abs (u.1 - v.1),
      sq_abs (u.2 - v.2)]

lemma m387507_far {x0 x1 x2 : ℝ} (h : 4 - 6 * (1 / 10000 : ℝ) ≤ |x0 - x1| + |x1 - x2| + |x2 - x0|)
    :
    2 - 3 * (1 / 10000 : ℝ) ≤ x1 - x0 ∨ 2 - 3 * (1 / 10000 : ℝ) ≤ x2 - x0 ∨
    2 - 3 * (1 / 10000 : ℝ) ≤ x2 - x1 ∨ 2 - 3 * (1 / 10000 : ℝ) ≤ x0 - x1 ∨
    2 - 3 * (1 / 10000 : ℝ) ≤ x0 - x2 ∨ 2 - 3 * (1 / 10000 : ℝ) ≤ x1 - x2 := by
  rcases abs_cases (x0 - x1) with ⟨a, _⟩ | ⟨a, _⟩ <;>
  rcases abs_cases (x1 - x2) with ⟨b, _⟩ | ⟨b, _⟩ <;>
  rcases abs_cases (x2 - x0) with ⟨c, _⟩ | ⟨c, _⟩ <;>
  rw [a, b, c] at h <;>
  first
  | (left; linarith)
  | (right; left; linarith)
  | (right; right; left; linarith)
  | (right; right; right; left; linarith)
  | (right; right; right; right; left; linarith)
  | (right; right; right; right; right; linarith)

lemma m387507_area_small (p : Fin 3 → ℝ × ℝ) (hp : p ∈ triples 1 (1 / 10000))
    (hper : 4 ≤ perim p) : area p ≤ 1.1 * (1 / 10000 : ℝ) := by
  have hb : (0 : ℝ) < 1 / 10000 := by norm_num
  have e0 := m387507_ell hb (hp 0)
  have e1 := m387507_ell hb (hp 1)
  have e2 := m387507_ell hb (hp 2)
  have hy0 := m387507_yle hb e0
  have hy1 := m387507_yle hb e1
  have hy2 := m387507_yle hb e2
  have hx0 := m387507_xle hb e0
  have hx1 := m387507_xle hb e1
  have hx2 := m387507_xle hb e2
  have hS : 4 - 6 * (1 / 10000 : ℝ) ≤ |(p 0).1 - (p 1).1| + |(p 1).1 - (p 2).1| + |(p 2).1 - (p 0).1| := by
    have d01 := m387507_d (u := p 0) (v := p 1)
    have d12 := m387507_d (u := p 1) (v := p 2)
    have d20 := m387507_d (u := p 2) (v := p 0)
    have : |(p 0).2 - (p 1).2| ≤ 2 * (1 / 10000 : ℝ) := by
      have := abs_sub (p 0).2 (p 1).2
      rw [abs_le] at hy0 hy1 ⊢; constructor <;> linarith
    have : |(p 1).2 - (p 2).2| ≤ 2 * (1 / 10000 : ℝ) := by
      rw [abs_le] at hy1 hy2 ⊢; constructor <;> linarith
    have : |(p 2).2 - (p 0).2| ≤ 2 * (1 / 10000 : ℝ) := by
      rw [abs_le] at hy2 hy0 ⊢; constructor <;> linarith
    unfold perim at hper
    linarith
  have hfar := m387507_far hS
  unfold area
  have key : |((p 1).1 - (p 0).1) * ((p 2).2 - (p 0).2) - ((p 2).1 - (p 0).1) * ((p 1).2 - (p 0).2)|
      ≤ 2.2 * (1 / 10000 : ℝ) := by
    have fin : ∀ z : ℝ, |z| ≤ 2.2 * (1 / 10000 : ℝ) → -(2.2 * (1 / 10000 : ℝ)) ≤ z ∧ z ≤ 2.2 * (1 / 10000 : ℝ) :=
      fun z hz => abs_le.mp hz
    rw [abs_le]
    rcases hfar with h | h | h | h | h | h
    · have := fin _ (m387507_K e0 e2 e1 h)
      constructor <;> linarith [this.1, this.2]
    · have := fin _ (m387507_K e0 e1 e2 h)
      constructor <;> linarith [this.1, this.2]
    · have := fin _ (m387507_K e1 e0 e2 h)
      constructor <;> linarith [this.1, this.2]
    · have := fin _ (m387507_K e1 e2 e0 h)
      constructor <;> linarith [this.1, this.2]
    · have := fin _ (m387507_K e2 e1 e0 h)
      constructor <;> linarith [this.1, this.2]
    · have := fin _ (m387507_K e2 e0 e1 h)
      constructor <;> linarith [this.1, this.2]
  rw [div_le_iff₀ (by norm_num)]
  linarith

noncomputable def m387507_w : Fin 3 → ℝ × ℝ :=
  ![(1, 0), (-1 / 2, (1 / 10000 : ℝ) * Real.sqrt 3 / 2),
    (-1 / 2, -((1 / 10000 : ℝ) * Real.sqrt 3 / 2))]

noncomputable def m387507_q : Fin 3 → ℝ × ℝ := ![(1, 0), (-1, 0), (0, (1 / 10000 : ℝ))]

lemma m387507_w_mem : m387507_w ∈ triples 1 (1 / 10000) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro i
  fin_cases i <;> simp [m387507_w, onE] <;> nlinarith [h3]

lemma m387507_q_mem : m387507_q ∈ triples 1 (1 / 10000) := by
  intro i
  fin_cases i <;> simp [m387507_q, onE]

lemma m387507_w_area : 1.2 * (1 / 10000 : ℝ) ≤ area m387507_w := by
  have h3 : (1.7 : ℝ) ≤ Real.sqrt 3 := by
    apply Real.le_sqrt_of_sq_le; norm_num
  unfold area m387507_w
  simp
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

lemma m387507_q_perim : 4 ≤ perim m387507_q := by
  have e : perim m387507_q = d (1, 0) (-1, 0) + d (-1, 0) (0, (1 / 10000 : ℝ)) +
      d (0, (1 / 10000 : ℝ)) (1, 0) := rfl
  rw [e]
  have h1 : (2 : ℝ) ≤ d (1, 0) (-1, 0) := by
    unfold d; apply Real.le_sqrt_of_sq_le; norm_num
  have h2 : (1 : ℝ) ≤ d (-1, 0) (0, (1 / 10000 : ℝ)) := by
    unfold d; apply Real.le_sqrt_of_sq_le; norm_num
  have h3 : (1 : ℝ) ≤ d (0, (1 / 10000 : ℝ)) (1, 0) := by
    unfold d; apply Real.le_sqrt_of_sq_le; norm_num
  linarith

lemma m387507_compact : IsCompact (triples 1 (1 / 10000)) := by
  have hb : (0 : ℝ) < 1 / 10000 := by norm_num
  have hE : IsCompact {q : ℝ × ℝ | onE 1 (1 / 10000) q} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (by fun_prop) continuous_const
    · apply (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset
      intro q hq
      have e := m387507_ell hb (show q.1 ^ 2 / 1 ^ 2 + q.2 ^ 2 / (1 / 10000 : ℝ) ^ 2 = 1 from hq)
      have h1 := m387507_xle hb e
      have h2 := m387507_yle hb e
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      apply max_le h1
      linarith
  have : triples 1 (1 / 10000) = Set.pi Set.univ (fun _ : Fin 3 => {q : ℝ × ℝ | onE 1 (1 / 10000) q}) := by
    ext p; simp [triples]
  rw [this]
  exact isCompact_univ_pi (fun _ => hE)

lemma m387507_cont_area : Continuous area := by
  unfold area; fun_prop

lemma m387507_cont_perim : Continuous perim := by
  unfold perim d; fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_387507.main := by
  refine ⟨1, 1 / 10000, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · obtain ⟨p, hp, h⟩ := m387507_compact.exists_isMaxOn ⟨_, m387507_w_mem⟩
      m387507_cont_area.continuousOn
    exact ⟨p, hp, h⟩
  · obtain ⟨p, hp, h⟩ := m387507_compact.exists_isMaxOn ⟨_, m387507_q_mem⟩
      m387507_cont_perim.continuousOn
    exact ⟨p, hp, h⟩
  · intro p hp hA hP
    rw [isMaxOn_iff] at hA hP
    have h1 := hA _ m387507_w_mem
    have h2 := hP _ m387507_q_mem
    have h3 := m387507_area_small p hp (m387507_q_perim.trans h2)
    have h4 := m387507_w_area
    linarith
