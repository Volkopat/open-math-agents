import OMAStatements.S_mo_270682

open OMA.S_mo_270682

theorem OMA.solution : type_of% @OMA.S_mo_270682.main := by
  intro K _ _ _ _ b hb0 hb hex
  rcases hex with ⟨a, ha0, has⟩
  have hr : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hnat : ∀ m : ℕ, ‖(m : K)‖ ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.cast_succ]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le ih (by simp))
  have hz : ∀ z : ℤ, ‖(z : K)‖ ≤ 1 := by
    intro z
    cases z with
    | ofNat m => simpa using hnat m
    | negSucc m =>
        rw [show ((Int.negSucc m : ℤ) : K) = -((m + 1 : ℕ) : K) by simp,
          norm_neg]
        exact hnat (m + 1)
  have hev : ∀ᶠ i : ℤ in Filter.cofinite, ‖a i‖ < 1 := by
    have hball : ∀ᶠ i : ℤ in Filter.cofinite, a i ∈ Metric.ball (0 : K) 1 :=
      ha0.eventually (Metric.ball_mem_nhds 0 zero_lt_one)
    filter_upwards [hball] with i hi
    simpa [Metric.mem_ball, dist_zero_right] using hi
  have hfin : {i : ℤ | ¬ ‖a i‖ < 1}.Finite :=
    Filter.eventually_cofinite.mp hev
  let s : Finset ℤ := hfin.toFinset
  let C : ℝ := 1 + ∑ i ∈ s, ‖a i‖
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hC1 : (1 : ℝ) ≤ C := by
    dsimp [C]
    have hs : 0 ≤ ∑ i ∈ s, ‖a i‖ :=
      Finset.sum_nonneg fun i _ => norm_nonneg (a i)
    linarith
  have haC : ∀ i, ‖a i‖ ≤ C := by
    intro i
    by_cases hi : ‖a i‖ < 1
    · exact hi.le.trans hC1
    · have his : i ∈ s := by
        simpa [s] using hi
      have hle : ‖a i‖ ≤ ∑ j ∈ s, ‖a j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (a j)) his
      dsimp [C]
      linarith
  have hsum_bound : ∀ (t : Finset ℤ) (f : ℤ → K) (D : ℝ),
      0 ≤ D → (∀ i ∈ t, ‖f i‖ ≤ D) → ‖∑ i ∈ t, f i‖ ≤ D := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro f D hD h
        simpa using hD
    | @insert i t hi ih =>
        intro f D hD h
        rw [Finset.sum_insert hi]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · exact h i (Finset.mem_insert_self i t)
        · apply ih f D hD
          intro j hj
          exact h j (Finset.mem_insert_of_mem hj)
  have hterm : ∀ n i,
      ‖a i * (coeffZ i n : K) * (b ^ 2) ^ n‖ ≤ C * ‖b‖ ^ (2 * n) := by
    intro n i
    calc
      ‖a i * (coeffZ i n : K) * (b ^ 2) ^ n‖ =
          (‖a i‖ * ‖(coeffZ i n : K)‖) * (‖b‖ ^ 2) ^ n := by
        simp only [norm_mul, norm_pow]
      _ ≤ (C * 1) * (‖b‖ ^ 2) ^ n := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (haC i) (hz _) (norm_nonneg _) hC.le
      _ = C * ‖b‖ ^ (2 * n) := by
        simp [pow_mul]
  have hpartial : ∀ (n : ℕ) (t : Finset ℤ),
      ‖∑ i ∈ t, a i * (coeffZ i n : K) * (b ^ 2) ^ n‖ ≤
        C * ‖b‖ ^ (2 * n) := by
    intro n t
    apply hsum_bound t _ _ (by positivity)
    intro i _
    exact hterm n i
  have hnorm : ∀ n : ℕ, ‖b‖ ^ n ≤ C * ‖b‖ ^ (2 * n) := by
    intro n
    have hlim : b ^ n ∈ Metric.closedBall (0 : K) (C * ‖b‖ ^ (2 * n)) := by
      refine IsClosed.mem_of_tendsto Metric.isClosed_closedBall (has n) ?_
      filter_upwards with t
      simpa only [Metric.mem_closedBall, dist_zero_right] using hpartial n t
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_pow] using hlim
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hC) hb
  have hn' : C * ‖b‖ ^ n < 1 := by
    calc
      C * ‖b‖ ^ n < C * C⁻¹ := mul_lt_mul_of_pos_left hn hC
      _ = 1 := mul_inv_cancel₀ hC.ne'
  have hge : 1 ≤ C * ‖b‖ ^ n := by
    have hrn : 0 < ‖b‖ ^ n := pow_pos hr n
    apply le_of_mul_le_mul_left ?_ hrn
    calc
      ‖b‖ ^ n * 1 = ‖b‖ ^ n := mul_one _
      _ ≤ C * ‖b‖ ^ (2 * n) := hnorm n
      _ = ‖b‖ ^ n * (C * ‖b‖ ^ n) := by
        rw [show 2 * n = n + n by omega, pow_add]
        ring
  linarith
