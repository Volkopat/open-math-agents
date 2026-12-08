import OMAStatements.S_mse_100293

open OMA.S_mse_100293

private lemma existsUnique_remainder (m x : ℤ) (hm : 0 < m) :
    ∃! q : ℤ, 0 ≤ x - m * q ∧ x - m * q < m := by
  let d := x / m
  have hrem0 : 0 ≤ x % m := Int.emod_nonneg x (by omega)
  have hremlt : x % m < m := Int.emod_lt_of_pos x hm
  have hdiv : x % m = x - m * (x / m) := Int.emod_def x m
  have hd : 0 ≤ x - m * d ∧ x - m * d < m := by
    dsimp [d]
    constructor <;> nlinarith
  refine ⟨d, hd, ?_⟩
  intro q hq
  rcases lt_trichotomy q d with hqd | hqd | hqd
  · exfalso
    have hstep : q + 1 ≤ d := by omega
    have hmul := mul_le_mul_of_nonneg_left hstep hm.le
    nlinarith
  · exact hqd
  · exfalso
    have hstep : d + 1 ≤ q := by omega
    have hmul := mul_le_mul_of_nonneg_left hstep hm.le
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mse_100293.main := by
  intro n hn
  constructor
  · intro x y
    simp only [inRectangle, inL]
    omega
  · intro x y
    obtain ⟨a, ha, hau⟩ := existsUnique_remainder (3 * n) x (by omega)
    obtain ⟨c, hc, hcu⟩ := existsUnique_remainder (2 * n) y (by omega)
    refine ⟨(a, c), ?_, ?_⟩
    · exact ⟨ha.1, ha.2, hc.1, hc.2⟩
    · intro q hq
      apply Prod.ext
      · apply hau q.1
        exact ⟨hq.1, hq.2.1⟩
      · apply hcu q.2
        exact ⟨hq.2.2.1, hq.2.2.2⟩
