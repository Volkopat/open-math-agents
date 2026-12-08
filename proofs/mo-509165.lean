import OMAStatements.S_mo_509165

open OMA.S_mo_509165

theorem OMA.solution : type_of% @OMA.S_mo_509165.main := by
  intro r hr
  have hr0 : 0 < r := by
    by_contra h
    have hrle : r ≤ 0 := le_of_not_gt h
    have h3 : r ^ 3 ≤ 0 := by
      have h3' : r * r ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hrle (sq_nonneg r)
      nlinarith [h3']
    nlinarith [sq_nonneg r]
  have hr85 : 17 / 2 < r := by
    by_contra h
    have hrle : r ≤ 17 / 2 := le_of_not_gt h
    let z : ℝ := 17 / 2 - r
    have hz : 0 ≤ z := by
      dsimp [z]
      linarith
    have hz10 : 0 < 10 - z := by
      dsimp [z]
      linarith
    have hp1 : 0 ≤ z * (z - 33 / 4) ^ 2 :=
      mul_nonneg hz (sq_nonneg _)
    have hp2 : 0 < (5 / 16) * (10 - z) :=
      mul_pos (by norm_num) hz10
    have hid : r ^ 3 - 9 * r ^ 2 + 4 * r - 1 =
        -(z * (z - 33 / 4) ^ 2 + (5 / 16) * (10 - z)) := by
      dsimp [z]
      ring
    nlinarith
  have hr9 : r < 9 := by
    by_contra h
    have hrge : 9 ≤ r := le_of_not_gt h
    have hp : 0 ≤ r ^ 2 * (r - 9) :=
      mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hrge)
    nlinarith
  set s : ℝ := Real.sqrt (1 + 8 * r) with hs_def
  have hbase : 0 < 1 + 8 * r := by linarith
  have hs_sq : s ^ 2 = 1 + 8 * r := by
    rw [hs_def]
    exact Real.sq_sqrt hbase.le
  have hs_pos : 0 < s := by
    rw [hs_def]
    exact Real.sqrt_pos.2 hbase
  have hs9 : s < 9 := by
    by_contra h
    have hsge : 9 ≤ s := le_of_not_gt h
    have hsquare := sq_nonneg (s - 9)
    nlinarith [hs_sq, hr9]
  have h6 : 6 < 58 / s := by
    refine (lt_div_iff₀ hs_pos).2 ?_
    nlinarith
  have hK : 0 < s ^ 2 - 75 + 58 / s := by
    nlinarith [hs_sq, hr85, h6]
  have hD : 0 < 74 - 8 * r + 58 / s := by
    have h58 : 0 < 58 / s := div_pos (by norm_num) hs_pos
    nlinarith
  set t : ℝ := Real.sqrt (74 - 8 * r + 58 / s) with ht_def
  have ht_sq : t ^ 2 = 74 - 8 * r + 58 / s := by
    rw [ht_def]
    exact Real.sq_sqrt hD.le
  have ht_pos : 0 < t := by
    rw [ht_def]
    exact Real.sqrt_pos.2 hD
  have ht_sq' : t ^ 2 = 75 - s ^ 2 + 58 / s := by
    nlinarith [hs_sq, ht_sq]
  have hr_eq : r = (s ^ 2 - 1) / 8 := by
    linarith [hs_sq]
  have hspoly : s ^ 6 - 75 * s ^ 4 + 403 * s ^ 2 - 841 = 0 := by
    have hr_copy := hr
    rw [hr_eq] at hr_copy
    linear_combination 512 * hr_copy
  have hfactor (y : ℝ) :
      y ^ 4 - 150 * y ^ 2 - 232 * y + 4013 =
        ((y - s) ^ 2 - t ^ 2) *
          (y ^ 2 + 2 * s * y + (2 * s ^ 2 - 75 + 58 / s)) := by
    rw [ht_sq']
    field_simp [ne_of_gt hs_pos]
    nlinarith [hspoly]
  have hquartic (x : ℝ) :
      2 * x ^ 4 - 5 * x ^ 3 + 3 * x + 1 =
        ((8 * x - 5) ^ 4 - 150 * (8 * x - 5) ^ 2 -
          232 * (8 * x - 5) + 4013) / 2048 := by
    ring
  have hroot (x : ℝ) (hP : (8 * x - 5 - s) ^ 2 - t ^ 2 = 0) :
      2 * x ^ 4 - 5 * x ^ 3 + 3 * x + 1 = 0 := by
    rw [hquartic x, hfactor (8 * x - 5), hP]
    ring
  refine ⟨?_, ?_⟩
  · intro heq
    have ht0 : t = 0 := by linarith
    linarith
  · intro x
    constructor
    · intro hx
      have hN : (8 * x - 5) ^ 4 - 150 * (8 * x - 5) ^ 2 -
          232 * (8 * x - 5) + 4013 = 0 := by
        have hq := hquartic x
        nlinarith
      have hprod :
          ((8 * x - 5 - s) ^ 2 - t ^ 2) *
            ((8 * x - 5) ^ 2 + 2 * s * (8 * x - 5) +
              (2 * s ^ 2 - 75 + 58 / s)) = 0 := by
        rw [← hfactor (8 * x - 5)]
        exact hN
      have hQ : 0 < (8 * x - 5) ^ 2 + 2 * s * (8 * x - 5) +
          (2 * s ^ 2 - 75 + 58 / s) := by
        nlinarith [sq_nonneg (8 * x - 5 + s), hK]
      have hP : (8 * x - 5 - s) ^ 2 - t ^ 2 = 0 :=
        (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hQ)
      have hsigns :
          ((8 * x - 5 - s) - t) * ((8 * x - 5 - s) + t) = 0 := by
        nlinarith [hP]
      rcases mul_eq_zero.mp hsigns with h | h
      · right
        linarith
      · left
        linarith
    · intro hx
      rcases hx with rfl | rfl
      · apply hroot
        ring
      · apply hroot
        ring
