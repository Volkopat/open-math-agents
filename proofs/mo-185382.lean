import OMAStatements.S_mo_185382

open OMA.S_mo_185382

lemma mo185382_diff {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    Differentiable ℝ Φ ∧ ContDiff ℝ 1 (deriv Φ) := by
  have h : ContDiff ℝ (1 + 1) Φ := by convert hΦ using 1; norm_num
  have := (contDiff_succ_iff_deriv (n := 1) (f := Φ)).1 h
  exact ⟨this.1, this.2.2⟩

lemma mo185382_diff2 {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    Differentiable ℝ (deriv Φ) ∧ Continuous (deriv (deriv Φ)) := by
  obtain ⟨_, h1⟩ := mo185382_diff hΦ
  have h : ContDiff ℝ (0 + 1) (deriv Φ) := by convert h1 using 1; norm_num
  have := (contDiff_succ_iff_deriv (n := 0) (f := deriv Φ)).1 h
  exact ⟨this.1, contDiff_zero.1 this.2.2⟩

lemma mo185382_d1 {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (s x : ℝ) :
    HasDerivAt (fun x => Φ x * Real.exp (s * Φ x))
      (Real.exp (s * Φ x) * (deriv Φ x * (1 + s * Φ x))) x := by
  obtain ⟨hd, _⟩ := mo185382_diff hΦ
  have h1 : HasDerivAt Φ (deriv Φ x) x := (hd x).hasDerivAt
  have h2 : HasDerivAt (fun x => Real.exp (s * Φ x)) (Real.exp (s * Φ x) * (s * deriv Φ x)) x :=
    (h1.const_mul s).exp
  exact (h1.mul h2).congr_deriv (by ring)

lemma mo185382_d2 {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (s x : ℝ) :
    HasDerivAt (fun x => Real.exp (s * Φ x) * (deriv Φ x * (1 + s * Φ x)))
      (Real.exp (s * Φ x) * (s * deriv Φ x * (deriv Φ x * (1 + s * Φ x)) +
        (deriv (deriv Φ) x * (1 + s * Φ x) + deriv Φ x * (s * deriv Φ x)))) x := by
  obtain ⟨hd, _⟩ := mo185382_diff hΦ
  obtain ⟨hd2, _⟩ := mo185382_diff2 hΦ
  have h1 : HasDerivAt Φ (deriv Φ x) x := (hd x).hasDerivAt
  have h1' : HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x := (hd2 x).hasDerivAt
  have h2 : HasDerivAt (fun x => Real.exp (s * Φ x)) (Real.exp (s * Φ x) * (s * deriv Φ x)) x :=
    (h1.const_mul s).exp
  have h3 : HasDerivAt (fun x => 1 + s * Φ x) (s * deriv Φ x) x := by
    simpa using (h1.const_mul s).const_add 1
  exact (h2.mul (h1'.mul h3)).congr_deriv (by simp only [Pi.mul_apply]; ring)

lemma mo185382_deriv_u {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (s : ℝ) :
    deriv (fun x => Φ x * Real.exp (s * Φ x)) =
      fun x => Real.exp (s * Φ x) * (deriv Φ x * (1 + s * Φ x)) := by
  funext x
  exact (mo185382_d1 hΦ s x).deriv

lemma mo185382_deriv_u2 {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (s x : ℝ) :
    deriv (deriv (fun x => Φ x * Real.exp (s * Φ x))) x =
      Real.exp (s * Φ x) * (s * deriv Φ x * (deriv Φ x * (1 + s * Φ x)) +
        (deriv (deriv Φ) x * (1 + s * Φ x) + deriv Φ x * (s * deriv Φ x))) := by
  rw [mo185382_deriv_u hΦ s]
  exact (mo185382_d2 hΦ s x).deriv

lemma mo185382_integral {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 2 Φ) (h0 : deriv Φ 0 = 0)
    (h1 : deriv Φ 1 = 0) (hpos : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 < Φ x)
    (hne : ∃ x ∈ Set.Icc (0:ℝ) 1, deriv Φ x ≠ 0) (s : ℝ) (hs : 0 < s) :
    ∫ x in (0:ℝ)..1, ((Φ x * Real.exp (s * Φ x)) * (deriv (deriv Φ) x / Φ x) +
      Φ x * (deriv (deriv (fun x => Φ x * Real.exp (s * Φ x))) x /
        (Φ x * Real.exp (s * Φ x)))) < 0 := by
  obtain ⟨hd, hP⟩ := mo185382_diff hΦ
  obtain ⟨hd2, hQ⟩ := mo185382_diff2 hΦ
  have hΦc : Continuous Φ := hd.continuous
  have hPc : Continuous (deriv Φ) := hd2.continuous
  set P := deriv Φ with hPdef
  set Q := deriv (deriv Φ) with hQdef
  -- antiderivative
  let H : ℝ → ℝ := fun x => Real.exp (s * Φ x) * P x + (1 + s * Φ x) * P x
  let H' : ℝ → ℝ := fun x => Real.exp (s * Φ x) * (s * P x * P x + Q x) +
      (s * P x * P x + (1 + s * Φ x) * Q x)
  have hH : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt H (H' x) x := by
    intro x _
    have e1 : HasDerivAt Φ (P x) x := (hd x).hasDerivAt
    have e2 : HasDerivAt P (Q x) x := (hd2 x).hasDerivAt
    have e3 : HasDerivAt (fun x => Real.exp (s * Φ x)) (Real.exp (s * Φ x) * (s * P x)) x :=
      (e1.const_mul s).exp
    have e4 : HasDerivAt (fun x => 1 + s * Φ x) (s * P x) x := by
      simpa using (e1.const_mul s).const_add 1
    exact ((e3.mul e2).add (e4.mul e2)).congr_deriv (by simp only [H']; ring)
  have hH'c : Continuous H' := by
    simp only [H']
    have : Continuous Q := hQ
    fun_prop
  have hint : ∫ x in (0:ℝ)..1, H' x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH (hH'c.intervalIntegrable _ _)]
    simp [H, h0, h1]
  let k : ℝ → ℝ := fun x => s * (P x) ^ 2 * (1 + s * Φ x - Real.exp (s * Φ x))
  have hkc : Continuous k := by
    simp only [k]
    fun_prop
  have heq : ∫ x in (0:ℝ)..1, ((Φ x * Real.exp (s * Φ x)) * (Q x / Φ x) +
      Φ x * (deriv (deriv (fun x => Φ x * Real.exp (s * Φ x))) x /
        (Φ x * Real.exp (s * Φ x)))) = ∫ x in (0:ℝ)..1, (k x + H' x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hx0 := hpos x hx
    have hE := Real.exp_pos (s * Φ x)
    simp only [k, H']
    rw [mo185382_deriv_u2 hΦ s x]
    field_simp
    ring
  rw [heq, intervalIntegral.integral_add (hkc.intervalIntegrable _ _) (hH'c.intervalIntegrable _ _),
    hint, add_zero]
  have hle : ∀ x ∈ Set.Ioc (0:ℝ) 1, k x ≤ 0 := by
    intro x hx
    have hx' : x ∈ Set.Icc (0:ℝ) 1 := Set.Ioc_subset_Icc_self hx
    have hx0 := hpos x hx'
    have hlt : 1 + s * Φ x - Real.exp (s * Φ x) ≤ 0 := by
      have := Real.add_one_le_exp (s * Φ x)
      linarith
    simp only [k]
    have : 0 ≤ s * (P x) ^ 2 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos this hlt
  obtain ⟨c, hc, hcne⟩ := hne
  have hclt : k c < 0 := by
    have hc0 := hpos c hc
    have hlt : 1 + s * Φ c - Real.exp (s * Φ c) < 0 := by
      have := Real.add_one_lt_exp (show s * Φ c ≠ 0 by positivity)
      linarith
    simp only [k]
    have : 0 < s * (P c) ^ 2 := by positivity
    exact mul_neg_of_pos_of_neg this hlt
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := k) (g := fun _ => (0:ℝ)) zero_lt_one hkc.continuousOn continuousOn_const hle
    ⟨c, hc, hclt⟩
  simpa using this

theorem OMA.solution : type_of% @OMA.S_mo_185382.main := by
  intro Φ hΦ h0 h1 hpos hne δ hδ
  obtain ⟨hd, hP⟩ := mo185382_diff hΦ
  have hΦc : ContinuousOn Φ (Set.Icc (0:ℝ) 1) := hd.continuous.continuousOn
  have hPc : ContinuousOn (deriv Φ) (Set.Icc (0:ℝ) 1) := hP.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦc
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hPc
  set M : ℝ := max 1 (max M1 M2) with hM
  have hM1' : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := by linarith
  have hΦM : ∀ x ∈ Set.Icc (0:ℝ) 1, |Φ x| ≤ M := fun x hx => by
    have : |Φ x| ≤ M1 := by simpa using hM1 x hx
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hPM : ∀ x ∈ Set.Icc (0:ℝ) 1, |deriv Φ x| ≤ M := fun x hx => by
    have : |deriv Φ x| ≤ M2 := by simpa using hM2 x hx
    exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
  set s : ℝ := min (1 / M) (δ / (7 * M ^ 2)) with hs
  have hspos : 0 < s := lt_min (by positivity) (by positivity)
  have hs1 : s * M ≤ 1 := by
    have : s ≤ 1 / M := min_le_left _ _
    calc s * M ≤ 1 / M * M := by gcongr
      _ = 1 := by field_simp
  have hs2 : 7 * (s * M ^ 2) ≤ δ := by
    have : s ≤ δ / (7 * M ^ 2) := min_le_right _ _
    calc 7 * (s * M ^ 2) = s * (7 * M ^ 2) := by ring
      _ ≤ δ / (7 * M ^ 2) * (7 * M ^ 2) := by gcongr
      _ = δ := by field_simp
  refine ⟨fun x => Φ x * Real.exp (s * Φ x), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hΦ.mul (Real.contDiff_exp.comp (contDiff_const.mul hΦ))
  · rw [mo185382_deriv_u hΦ s]; simp [h0]
  · rw [mo185382_deriv_u hΦ s]; simp [h1]
  · intro x hx
    exact mul_pos (hpos x hx) (Real.exp_pos _)
  · intro x hx
    have ht : |s * Φ x| ≤ 1 := by
      rw [abs_mul, abs_of_pos hspos]
      calc s * |Φ x| ≤ s * M := by gcongr; exact hΦM x hx
        _ ≤ 1 := hs1
    have htM : |s * Φ x| ≤ s * M := by
      rw [abs_mul, abs_of_pos hspos]
      gcongr
      exact hΦM x hx
    have hexp := Real.abs_exp_sub_one_le ht
    constructor
    · have : Φ x * Real.exp (s * Φ x) - Φ x = Φ x * (Real.exp (s * Φ x) - 1) := by ring
      rw [this, abs_mul]
      have h3 : |Φ x| * |Real.exp (s * Φ x) - 1| ≤ M * (2 * (s * M)) := by
        apply mul_le_mul (hΦM x hx) (hexp.trans (by linarith)) (abs_nonneg _) hMpos.le
      nlinarith
    · rw [mo185382_deriv_u hΦ s]
      have : Real.exp (s * Φ x) * (deriv Φ x * (1 + s * Φ x)) - deriv Φ x =
          deriv Φ x * ((Real.exp (s * Φ x) - 1) * (1 + s * Φ x) + s * Φ x) := by ring
      show |_ - _| < δ
      rw [this, abs_mul]
      have h4 : |(Real.exp (s * Φ x) - 1) * (1 + s * Φ x) + s * Φ x| ≤ 5 * (s * M) := by
        calc _ ≤ |(Real.exp (s * Φ x) - 1) * (1 + s * Φ x)| + |s * Φ x| := abs_add_le _ _
          _ = |Real.exp (s * Φ x) - 1| * |1 + s * Φ x| + |s * Φ x| := by rw [abs_mul]
          _ ≤ (2 * (s * M)) * 2 + s * M := by
            gcongr
            · exact hexp.trans (by linarith)
            · have := abs_add_le (1:ℝ) (s * Φ x)
              rw [abs_one] at this
              linarith
          _ = 5 * (s * M) := by ring
      have h5 : |deriv Φ x| * |(Real.exp (s * Φ x) - 1) * (1 + s * Φ x) + s * Φ x| ≤
          M * (5 * (s * M)) :=
        mul_le_mul (hPM x hx) h4 (abs_nonneg _) hMpos.le
      nlinarith
  · exact mo185382_integral hΦ h0 h1 hpos hne s hspos
