import OMAStatements.S_mo_308001

open Matrix

theorem mo308001_c4 {n : ℕ} (x y z w : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (x * (y * (z * w))) = Matrix.trace (y * (z * (w * x))) := by
  rw [Matrix.trace_mul_comm]
  simp only [mul_assoc]

theorem mo308001_tr4 {n : ℕ} (a b c d : Matrix (Fin n) (Fin n) ℂ) :
    -Matrix.trace ((c * d - d * c) * (a * b - b * a)) =
      Matrix.trace ((b * d + d * b) * (a * c + c * a))
        - Matrix.trace ((a * d + d * a) * (b * c + c * b)) := by
  have e1 := mo308001_c4 c d a b
  have e2 := mo308001_c4 d a b c
  have e3 := mo308001_c4 c d b a
  have e4 := mo308001_c4 d b a c
  have e5 := mo308001_c4 b a c d
  have e6 := mo308001_c4 d c a b
  have e7 := mo308001_c4 c a b d
  have e8 := mo308001_c4 d c b a
  have e9 := mo308001_c4 c b a d
  have e10 := mo308001_c4 b a d c
  have e11 := mo308001_c4 b d a c
  have e12 := mo308001_c4 d a c b
  have e13 := mo308001_c4 b d c a
  have e14 := mo308001_c4 d b c a
  have e15 := mo308001_c4 b c a d
  have e16 := mo308001_c4 c a d b
  simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.trace_add, Matrix.trace_sub,
    mul_assoc]
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16]
  ring

theorem mo308001_sum_tr {n : ℕ} {ι : Type*} [Fintype ι] (T : ι → Matrix (Fin n) (Fin n) ℂ)
    (Y : Matrix (Fin n) (Fin n) ℂ) (k : ι → ℂ) :
    ∑ c, k c * Matrix.trace (Y * T c) = Matrix.trace (Y * ∑ c, k c • T c) := by
  rw [Matrix.mul_sum, Matrix.trace_sum]
  simp [Matrix.trace_smul]

theorem mo308001_ortho_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι → ℂ) (e : ι) :
    ∑ c, k c * (if c = e then (1 / 2 : ℂ) else 0) = k e / 2 := by
  simp [div_eq_mul_inv]

theorem OMA.solution : type_of% @OMA.S_mo_308001.main := by
  intro N hN T d f hH h0 ho hd hf
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- extraction of d and f
  have hdx : ∀ a b e, d a b e = 2 * Matrix.trace ((T a * T b + T b * T a) * T e) := by
    intro a b e
    rw [hd a b, add_mul, Matrix.trace_add, Finset.sum_mul, Matrix.trace_sum]
    simp only [smul_mul_assoc, one_mul, Matrix.trace_smul, h0, ho]
    simp
    ring
  have hfx : ∀ a b e, f a b e = -2 * Complex.I * Matrix.trace ((T a * T b - T b * T a) * T e) := by
    intro a b e
    rw [hf a b, Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum]
    simp only [smul_mul_assoc, Matrix.trace_smul, ho]
    simp
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination f a b e * this
  have hS : ∀ a b, ∑ c, d a b c • T c =
      T a * T b + T b * T a - (if a = b then (1 / (N : ℂ)) else 0) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    intro a b
    rw [hd a b]; abel
  have hF : ∀ a b, ∑ c, f a b c • T c = (-Complex.I) • (T a * T b - T b * T a) := by
    intro a b
    rw [hf a b, smul_smul]
    have : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I]; norm_num
    rw [this, one_smul]
  have hsym1 : ∀ a b c, d a b c = d c a b := by
    intro a b c
    rw [hdx a b c, hdx c a b]
    simp only [add_mul, Matrix.trace_add]
    rw [Matrix.trace_mul_cycle (T a) (T b) (T c), Matrix.trace_mul_cycle (T a) (T c) (T b)]
  have hsym2 : ∀ a b c, d a b c = d b a c := by
    intro a b c
    rw [hdx a b c, hdx b a c, add_comm (T a * T b)]
  have hs : ∀ a b c, d a b c = d b c a := by
    intro a b c
    rw [hsym1 a b c, hsym1 c a b]
  have hDD : ∀ p q r s, ∑ g, d p q g * d r s g =
      2 * Matrix.trace ((T r * T s + T s * T r) * (T p * T q + T q * T p))
        - (2 / (N : ℂ)) * (if p = q then 1 else 0) * (if r = s then 1 else 0) := by
    intro p q r s
    have h1 : ∀ g, d p q g * d r s g =
        2 * (d p q g * Matrix.trace ((T r * T s + T s * T r) * T g)) := by
      intro g
      rw [hdx r s g]; ring
    rw [Finset.sum_congr rfl (fun g _ => h1 g), ← Finset.mul_sum,
      mo308001_sum_tr T _ (d p q), hS p q]
    have hY : Matrix.trace (T r * T s + T s * T r) = if r = s then 1 else 0 := by
      rw [Matrix.trace_add, Matrix.trace_mul_comm (T s) (T r)]
      by_cases hrs : r = s
      · subst hrs
        simp only [ho, if_true]
        norm_num
      · simp [ho, hrs]
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, mul_one, hY]
    simp only [smul_eq_mul]
    split_ifs <;> ring
  have hFF : ∀ p q r s, ∑ g, f p q g * f r s g =
      -2 * Matrix.trace ((T r * T s - T s * T r) * (T p * T q - T q * T p)) := by
    intro p q r s
    have h1 : ∀ g, f p q g * f r s g =
        -2 * Complex.I * (f p q g * Matrix.trace ((T r * T s - T s * T r) * T g)) := by
      intro g
      rw [hfx r s g]; ring
    rw [Finset.sum_congr rfl (fun g _ => h1 g), ← Finset.mul_sum,
      mo308001_sum_tr T _ (f p q), hF p q, Matrix.mul_smul, Matrix.trace_smul]
    have : Complex.I * Complex.I = -1 := Complex.I_mul_I
    simp only [smul_eq_mul]
    linear_combination (2 * Matrix.trace ((T r * T s - T s * T r) * (T p * T q - T q * T p))) * this
  refine ⟨hdx, fun a b c => ⟨hsym1 a b c, hsym2 a b c⟩, ?_, ?_⟩
  · intro b c g h
    have := hDD b c g h
    rw [Finset.sum_congr rfl (fun a _ => by rw [hs a b c, hs a g h])]
    rw [this, Matrix.trace_mul_comm (T g * T h + T h * T g)]
  · intro a b c e
    rw [hFF a b c e, Finset.sum_sub_distrib, hDD a c b e, hDD b c a e]
    have := mo308001_tr4 (T a) (T b) (T c) (T e)
    linear_combination 2 * this
