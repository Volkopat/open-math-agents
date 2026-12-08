import OMAStatements.S_mo_374083

open OMA.S_mo_374083 Filter

lemma tri_succ (k : ℕ) : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
  have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]

lemma tri_sub (m : ℕ) : m * (m + 3) / 2 + 1 = (m + 1) * (m + 1 + 1) / 2 := by
  have h : (m + 1) * (m + 1 + 1) = m * (m + 3) + 2 := by ring
  rw [h, Nat.add_div_right _ (by norm_num)]

/-- A normalised solution of the recurrence satisfies a perturbed-sum recurrence. -/
lemma norm_rec (x : ℝ) (hx : 1 < x) (F : ℕ → ℝ)
    (hF : ∀ k, F (k + 2) = x ^ (k + 2) * F (k + 1) + F k) (k : ℕ) :
    F (k + 2) / x ^ ((k + 2) * (k + 2 + 1) / 2) =
      F (k + 1) / x ^ ((k + 1) * (k + 1 + 1) / 2) +
        (x⁻¹) ^ (2 * k + 3) * (F k / x ^ (k * (k + 1) / 2)) := by
  have hx0 : x ≠ 0 := by positivity
  have h1 := tri_succ k
  have h2 := tri_succ (k + 1)
  rw [hF k, h2, h1]
  have e : k + 1 + (k + 1 + 1) = 2 * k + 3 := by ring
  have : (k * (k + 1) / 2 + (k + 1) + (k + 1 + 1)) = k * (k + 1) / 2 + (2 * k + 3) := by ring
  rw [this]
  simp only [pow_add, inv_pow]
  field_simp
  ring

/-- General convergence lemma. -/
lemma conv_gen (x : ℝ) (hx : 1 < x) (u : ℕ → ℝ) (h0 : 0 ≤ u 0) (h01 : u 0 ≤ u 1)
    (hu : ∀ k, u (k + 2) = u (k + 1) + (x⁻¹) ^ (2 * k + 3) * u k) :
    Monotone u ∧ ∃ l, Tendsto u atTop (nhds l) := by
  have hq0 : 0 < x⁻¹ := by positivity
  have hq1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hnn : ∀ k, 0 ≤ u k ∧ u k ≤ u (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h01⟩
    | succ n ih =>
      have hnn1 : 0 ≤ u (n + 1) := le_trans ih.1 ih.2
      refine ⟨hnn1, ?_⟩
      rw [hu n]
      have : 0 ≤ (x⁻¹) ^ (2 * n + 3) * u n := mul_nonneg (by positivity) ih.1
      linarith
  have hmono : Monotone u := monotone_nat_of_le_succ (fun k => (hnn k).2)
  refine ⟨hmono, ?_⟩
  set w : ℕ → ℝ := fun j => (x⁻¹) ^ (2 * j + 1) with hw
  have hsumm : Summable w := by
    have : w = fun j => x⁻¹ * ((x⁻¹) ^ 2) ^ j := by
      funext j; simp only [hw]; rw [← pow_mul, pow_succ]; ring
    rw [this]
    exact (summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_left _
  have hbound : ∀ k, u k ≤ u 1 * Real.exp (∑ j ∈ Finset.range k, w j) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [h01]
    | one =>
      have h1 : 0 ≤ u 1 := le_trans h0 h01
      have : 1 ≤ Real.exp (∑ j ∈ Finset.range 1, w j) := Real.one_le_exp (by
        simp only [Finset.sum_range_one, hw]; positivity)
      nlinarith
    | more n ih1 ih2 =>
      have hle : u (n + 2) ≤ u (n + 1) * (1 + (x⁻¹) ^ (2 * n + 3)) := by
        rw [hu n]
        have := mul_le_mul_of_nonneg_left (hnn n).2 (show 0 ≤ (x⁻¹) ^ (2 * n + 3) by positivity)
        nlinarith
      have hexp : 1 + (x⁻¹) ^ (2 * n + 3) ≤ Real.exp (w (n + 1)) := by
        have := Real.add_one_le_exp (w (n + 1))
        have e : w (n + 1) = (x⁻¹) ^ (2 * n + 3) := by simp only [hw]; ring_nf
        linarith
      have hpos : 0 ≤ 1 + (x⁻¹) ^ (2 * n + 3) := by positivity
      calc u (n + 2) ≤ u (n + 1) * (1 + (x⁻¹) ^ (2 * n + 3)) := hle
        _ ≤ (u 1 * Real.exp (∑ j ∈ Finset.range (n + 1), w j)) * Real.exp (w (n + 1)) := by
          apply mul_le_mul ih2 hexp hpos
          exact mul_nonneg (le_trans h0 h01) (Real.exp_pos _).le
        _ = u 1 * Real.exp (∑ j ∈ Finset.range (n + 2), w j) := by
          rw [Finset.sum_range_succ _ (n + 1), Real.exp_add]; ring
  have hbdd : BddAbove (Set.range u) := by
    refine ⟨u 1 * Real.exp (∑' j, w j), ?_⟩
    rintro _ ⟨k, rfl⟩
    refine le_trans (hbound k) ?_
    apply mul_le_mul_of_nonneg_left _ (le_trans h0 h01)
    apply Real.exp_le_exp.mpr
    exact hsumm.sum_le_tsum _ (fun j _ => by simp only [hw]; positivity)
  exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩

lemma P_rec (x : ℝ) (k : ℕ) : P (k + 2) x = x ^ (k + 2) * P (k + 1) x + P k x := by
  rw [P]
lemma Q_rec (x : ℝ) (k : ℕ) : Q (k + 2) x = x ^ (k + 2) * Q (k + 1) x + Q k x := by
  rw [Q]

theorem OMA.solution : type_of% @OMA.S_mo_374083.main := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have htpos : ∀ k : ℕ, 0 < x ^ (k * (k + 1) / 2) := fun k => by positivity
  have t0 : (0 * (0 + 1) / 2 : ℕ) = 0 := by norm_num
  have t1 : (1 * (1 + 1) / 2 : ℕ) = 1 := by norm_num
  have hrecD : ∀ k, (P (k + 2) x - Q (k + 2) x) =
      x ^ (k + 2) * (P (k + 1) x - Q (k + 1) x) + (P k x - Q k x) := by
    intro k; rw [P_rec, Q_rec]; ring
  obtain ⟨hmE, L, hL⟩ := conv_gen x hx (fun k => Q k x / x ^ (k * (k + 1) / 2))
    (by simp only [t0]; simp [Q])
    (by simp only [t0, t1]; simp only [Q]; rw [pow_one, div_self hx0.ne']; simp)
    (fun k => norm_rec x hx (fun k => Q k x) (fun k => Q_rec x k) k)
  obtain ⟨hmD, d, hd⟩ := conv_gen x hx (fun k => (P k x - Q k x) / x ^ (k * (k + 1) / 2))
    (by simp only [t0]; simp [P, Q])
    (by
      simp only [t0, t1, P, Q]; rw [pow_one, sub_self, zero_div]
      have : x + 1 - x = 1 := by ring
      rw [this]; positivity)
    (fun k => norm_rec x hx (fun k => P k x - Q k x) hrecD k)
  have hη0 : Q 0 x / x ^ (0 * (0 + 1) / 2) = 1 := by
    simp only [t0]; simp [Q]
  have hδ1 : (P 1 x - Q 1 x) / x ^ (1 * (1 + 1) / 2) = x⁻¹ := by
    simp only [t1]; simp only [P, Q]; rw [pow_one]
    have : x + 1 - x = 1 := by ring
    rw [this, one_div]
  have hL1 : 1 ≤ L := by
    have := hmE.ge_of_tendsto hL 0
    rw [hη0] at this; exact this
  have hdpos : 0 < d := by
    have := hmD.ge_of_tendsto hd 1
    rw [hδ1] at this
    exact lt_of_lt_of_le (by positivity) this
  have hL0 : 0 < L := by linarith
  have hηk : ∀ k, 1 ≤ Q k x / x ^ (k * (k + 1) / 2) := fun k => by
    have h : Q 0 x / x ^ (0 * (0 + 1) / 2) ≤ Q k x / x ^ (k * (k + 1) / 2) :=
      hmE (Nat.zero_le k)
    rw [hη0] at h
    exact h
  have hQpos : ∀ k, 0 < Q k x := fun k => by
    have h := hηk k
    rw [le_div_iff₀ (htpos k)] at h
    linarith [htpos k]
  set R : ℝ := 1 + d / L with hR
  have hR1 : 1 < R := by
    have : 0 < d / L := div_pos hdpos hL0
    linarith
  have hPQ : Tendsto (fun k : ℕ => P k x / Q k x) atTop (nhds R) := by
    have h1 : Tendsto (fun k : ℕ => 1 + ((P k x - Q k x) / x ^ (k * (k + 1) / 2)) /
        (Q k x / x ^ (k * (k + 1) / 2))) atTop (nhds (1 + d / L)) :=
      tendsto_const_nhds.add (hd.div hL hL0.ne')
    refine h1.congr (fun k => ?_)
    have h2 := (hQpos k).ne'
    have h3 := (htpos k).ne'
    field_simp
    ring
  refine ⟨L, R, hL1, hR1, hPQ, hL, ?_, ?_⟩
  · have h1 : Tendsto (fun k : ℕ => (Q k x / x ^ (k * (k + 1) / 2) +
        (P k x - Q k x) / x ^ (k * (k + 1) / 2)) / R) atTop (nhds ((L + d) / R)) :=
      (hL.add hd).div_const R
    have hval : (L + d) / R = L := by
      have : R = (L + d) / L := by rw [hR]; field_simp
      rw [this]; field_simp
    rw [hval] at h1
    refine h1.congr (fun k => ?_)
    have h3 := (htpos k).ne'
    have hR0 : R ≠ 0 := by linarith
    field_simp
    ring
  · have h1 : Tendsto (fun k : ℕ => x * ((P k x - Q k x) / x ^ (k * (k + 1) / 2))) atTop
        (nhds (x * d)) := hd.const_mul x
    have hval : x * L * (R - 1) = x * d := by
      rw [hR]; field_simp; ring
    rw [hval]
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have e1 : (m + 1 - 1) * (m + 1 + 2) / 2 = m * (m + 3) / 2 := by
      have : m + 1 + 2 = m + 3 := by ring
      rw [this]; simp
    rw [e1, ← tri_sub m, pow_succ]
    have h3 : x ^ (m * (m + 3) / 2) ≠ 0 := by positivity
    field_simp
