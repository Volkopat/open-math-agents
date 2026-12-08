import OMAStatements.S_mo_182290

open OMA.S_mo_182290

lemma deg_nonneg' {n : ℕ} (X : Fin n → Fin n → ℝ) (h : ∀ i j, 0 ≤ X i j) (i : Fin n) :
    0 ≤ deg X i := Finset.sum_nonneg fun j _ => h i j

lemma e1 {n : ℕ} (X : Fin n → Fin n → ℝ) (hs : ∀ i j, X i j = X j i) :
    ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, X i j * X i a * X b j * X c d
      = (∑ i, ∑ j, X i j * deg X i * deg X j) * ∑ i, deg X i := by
  have hc : ∀ j, ∑ b, X b j = deg X j := fun j => Finset.sum_congr rfl fun b _ => hs b j
  simp only [← Finset.mul_sum, ← Finset.sum_mul, hc, deg]

lemma e2 {n : ℕ} (X : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, X i j * X i a * X i b * X c d
      = (∑ i, deg X i * deg X i * deg X i) * ∑ i, deg X i := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, deg]

lemma e3 {n : ℕ} (X : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, X i j * X i k * X a b * X a c
      = (∑ i, deg X i * deg X i) * ∑ i, deg X i * deg X i := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul, deg, mul_assoc]
  rw [Finset.sum_mul]
  simp only [mul_assoc]

lemma sA {n : ℕ} (X : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, X i j * deg X i = ∑ i, deg X i * deg X i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  rfl

lemma sD {n : ℕ} (X : Fin n → Fin n → ℝ) (hs : ∀ i j, X i j = X j i) :
    ∑ i, ∑ j, X i j * deg X j = ∑ i, deg X i * deg X i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ i, X i j = deg X j := Finset.sum_congr rfl fun b _ => hs b j
  rw [this]

lemma sB {n : ℕ} (X : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, X i j * (deg X i * deg X i) = ∑ i, deg X i * deg X i * deg X i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  show deg X i * (deg X i * deg X i) = _
  ring

lemma sC {n : ℕ} (X : Fin n → Fin n → ℝ) (hs : ∀ i j, X i j = X j i) :
    ∑ i, ∑ j, X i j * (deg X j * deg X j) = ∑ i, deg X i * deg X i * deg X i := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ i, X i j = deg X j := Finset.sum_congr rfl fun b _ => hs b j
  rw [this]
  ring

lemma lagr {n : ℕ} (d : Fin n → ℝ) :
    ∑ i, ∑ j, d i * d j * (d i - d j) ^ 2
      = 2 * ((∑ i, d i) * (∑ i, d i * d i * d i) - (∑ i, d i * d i) * (∑ i, d i * d i)) := by
  have h1 : ∑ i, ∑ j, d i * d j * (d i - d j) ^ 2
      = ∑ i, ∑ j, d i * (d j * d j * d j) + ∑ i, ∑ j, d j * (d i * d i * d i)
        - 2 * ∑ i, ∑ j, (d i * d i) * (d j * d j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : ∑ i, ∑ j, d j * (d i * d i * d i) = ∑ i, ∑ j, d i * (d j * d j * d j) :=
    Finset.sum_comm
  rw [h1, h2, Finset.sum_mul_sum, Finset.sum_mul_sum]
  ring

lemma expand_sub {n : ℕ} (X : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, X i j * (deg X i - deg X j) ^ 2
      = (∑ i, ∑ j, X i j * (deg X i * deg X i)) + (∑ i, ∑ j, X i j * (deg X j * deg X j))
        - 2 * ∑ i, ∑ j, X i j * deg X i * deg X j := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma expand_add {n : ℕ} (X : Fin n → Fin n → ℝ) (t : ℝ) :
    ∑ i, ∑ j, X i j * (deg X i + deg X j - t) ^ 2
      = (∑ i, ∑ j, X i j * (deg X i * deg X i)) + (∑ i, ∑ j, X i j * (deg X j * deg X j))
        + 2 * (∑ i, ∑ j, X i j * deg X i * deg X j)
        - 2 * t * (∑ i, ∑ j, X i j * deg X i) - 2 * t * (∑ i, ∑ j, X i j * deg X j)
        + t ^ 2 * ∑ i, ∑ j, X i j := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem OMA.solution : type_of% @OMA.S_mo_182290.main := by
  intro n X hs h01 _
  have hnn : ∀ i j, 0 ≤ X i j := fun i j => by rcases h01 i j with h | h <;> simp [h]
  have hd : ∀ i, 0 ≤ deg X i := deg_nonneg' X hnn
  have hnum : numer X = (∑ i, deg X i) * (∑ i, ∑ j, X i j * deg X i * deg X j)
      - (∑ i, deg X i * deg X i) * ∑ i, deg X i * deg X i := by
    unfold numer
    rw [e1 X hs, e3]
    ring
  have hden : denom X = (∑ i, deg X i) * (∑ i, deg X i * deg X i * deg X i)
      - (∑ i, deg X i * deg X i) * ∑ i, deg X i * deg X i := by
    unfold denom
    rw [e2, e3]
    ring
  have hL := lagr (deg X)
  have hTnn : ∀ i j, 0 ≤ deg X i * deg X j * (deg X i - deg X j) ^ 2 := fun i j =>
    mul_nonneg (mul_nonneg (hd i) (hd j)) (sq_nonneg _)
  have hB : denom X = (1 / 2) * ∑ i, ∑ j, deg X i * deg X j * (deg X i - deg X j) ^ 2 := by
    rw [hL, hden]
    ring
  have hTpos : 0 ≤ ∑ i, ∑ j, deg X i * deg X j * (deg X i - deg X j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hTnn i j
  have hS1 : 0 ≤ ∑ i, deg X i := Finset.sum_nonneg fun i _ => hd i
  have hUnn : 0 ≤ ∑ i, ∑ j, X i j * (deg X i - deg X j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (sq_nonneg _)
  have hU := expand_sub X
  rw [sB, sC X hs] at hU
  have hSe : ∑ i, ∑ j, X i j * deg X i * deg X j ≤ ∑ i, deg X i * deg X i * deg X i := by
    linarith
  have hupper : numer X ≤ denom X := by
    rw [hnum, hden]
    nlinarith [mul_nonneg hS1 (sub_nonneg.mpr hSe)]
  have hq : ∀ t : ℝ, 0 ≤ (∑ i, deg X i) * (t * t) + (-4 * ∑ i, deg X i * deg X i) * t
      + (2 * ∑ i, deg X i * deg X i * deg X i + 2 * ∑ i, ∑ j, X i j * deg X i * deg X j) := by
    intro t
    have h0 : 0 ≤ ∑ i, ∑ j, X i j * (deg X i + deg X j - t) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hnn i j) (sq_nonneg _)
    rw [expand_add, sB, sC X hs, sA, sD X hs] at h0
    have h3 : ∑ i, ∑ j, X i j = ∑ i, deg X i := rfl
    rw [h3] at h0
    nlinarith [h0]
  have hdisc := discrim_le_zero hq
  unfold discrim at hdisc
  have hlower : -denom X ≤ numer X := by
    rw [hnum, hden]
    nlinarith [hdisc]
  refine ⟨?_, abs_le.mpr ⟨hlower, hupper⟩, ?_⟩
  · rw [hB]; linarith
  · rw [hB]
    constructor
    · intro h i j hi hj
      have h0 : ∑ i, ∑ j, deg X i * deg X j * (deg X i - deg X j) ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hTnn i j] at h0
      have h1 := h0 i (Finset.mem_univ _)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hTnn i j] at h1
      have h2 := h1 j (Finset.mem_univ _)
      have h4 : (deg X i - deg X j) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h2 with h5 | h5
        · exact absurd h5 (mul_pos hi hj).ne'
        · exact h5
      have := (pow_eq_zero_iff (two_ne_zero)).mp h4
      linarith
    · intro h
      have h0 : ∑ i, ∑ j, deg X i * deg X j * (deg X i - deg X j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rcases (hd i).eq_or_lt with hi | hi
        · rw [← hi]; ring
        · rcases (hd j).eq_or_lt with hj | hj
          · rw [← hj]; ring
          · rw [h i j hi hj]; ring
      rw [h0]; ring
