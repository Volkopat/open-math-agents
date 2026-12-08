import OMAStatements.S_oeis_a180638

open OMA.S_oeis_a180638

namespace OMA.S_oeis_a180638

noncomputable def thresholdA (z : Nat) (n : Int) : ℝ :=
  ((50 : ℝ) * (n : ℝ) - 61 * (z : ℝ)) / 155

noncomputable def thresholdB (z : Nat) (n : Int) : ℝ :=
  ((50 : ℝ) * ((n : ℝ) + 1) - 61 * (z : ℝ)) / 155

lemma rpow_cube_self {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 3) ^ (1 / 3 : ℝ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma le_rpow_one_third {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 3 ≤ y) :
    x ≤ y ^ (1 / 3 : ℝ) := by
  have h' := Real.rpow_le_rpow (pow_nonneg hx 3) h
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rwa [rpow_cube_self hx] at h'

lemma rpow_one_third_lt {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (h : y < x ^ 3) : y ^ (1 / 3 : ℝ) < x := by
  have h' := Real.rpow_lt_rpow hy h (by norm_num : (0 : ℝ) < 1 / 3)
  rwa [rpow_cube_self hx] at h'

lemma bound_eq_threshold (z : Nat) (n : Int)
    (ha0 : 0 ≤ thresholdA z n)
    (hb0 : 0 ≤ thresholdB z n)
    (ha : (thresholdA z n) ^ 3 ≤ (z : ℝ))
    (hb : (z : ℝ) < (thresholdB z n) ^ 3) :
    bound z = n := by
  have hz : (0 : ℝ) ≤ (z : ℝ) := by positivity
  have hca : thresholdA z n ≤ (z : ℝ) ^ (1 / 3 : ℝ) :=
    le_rpow_one_third ha0 ha
  have hcb : (z : ℝ) ^ (1 / 3 : ℝ) < thresholdB z n :=
    rpow_one_third_lt hz hb0 hb
  have hA : (1.22 : ℝ) * (z : ℝ) + 3.1 * thresholdA z n = (n : ℝ) := by
    have h122 : (1.22 : ℝ) = (61 : ℝ) / 50 := by norm_num
    have h31 : (3.1 : ℝ) = (31 : ℝ) / 10 := by norm_num
    unfold thresholdA
    rw [h122, h31]
    ring_nf
  have hB : (1.22 : ℝ) * (z : ℝ) + 3.1 * thresholdB z n = (n : ℝ) + 1 := by
    have h122 : (1.22 : ℝ) = (61 : ℝ) / 50 := by norm_num
    have h31 : (3.1 : ℝ) = (31 : ℝ) / 10 := by norm_num
    unfold thresholdB
    rw [h122, h31]
    ring_nf
  unfold bound
  rw [Int.floor_eq_iff]
  constructor
  · nlinarith [hca, hA]
  · nlinarith [hcb, hB]

end OMA.S_oeis_a180638

theorem OMA.solution : type_of% @OMA.S_oeis_a180638.main := by
  repeat' constructor
  · exact bound_eq_threshold 1 4 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 2 6 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 3 8 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 4 9 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 5 11 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 6 12 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 7 14 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 8 15 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 9 17 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 10 18 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 11 20 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 12 21 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 13 23 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 14 24 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 15 25 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 16 27 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 17 28 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 18 30 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 19 31 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 20 32 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 21 34 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 22 35 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 23 36 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 24 38 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 25 39 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 26 40 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 27 42 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 28 43 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 29 44 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 30 46 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 31 47 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 32 48 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 33 50 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 34 51 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 35 52 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 36 54 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 37 55 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 38 56 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 39 58 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 40 59 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 41 60 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 42 62 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 43 63 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 44 64 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 45 65 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 46 67 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 47 68 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 48 69 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 49 71 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 50 72 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 51 73 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 52 75 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 53 76 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 54 77 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 55 78 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 56 80 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 57 81 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 58 82 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 59 84 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 60 85 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 61 86 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 62 87 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 63 89 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 64 90 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 65 91 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 66 93 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 67 94 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 68 95 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 69 96 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 70 98 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 71 99 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 72 100 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
  · exact bound_eq_threshold 73 102 (by norm_num [thresholdA]) (by norm_num [thresholdB])
      (by norm_num [thresholdA]) (by norm_num [thresholdB])
