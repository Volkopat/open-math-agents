import OMAStatements.S_mo_195585

open OMA.S_mo_195585 MeasureTheory

/-- derivative series of `Ein`. -/
noncomputable def hfS (z : ℝ) : ℝ := ∑' k : ℕ, (-1) ^ k * z ^ k / ((k + 1).factorial : ℝ)

lemma hfS_term_bound (R z : ℝ) (hz : |z| ≤ R) (k : ℕ) :
    ‖(-1) ^ k * z ^ k / ((k + 1).factorial : ℝ)‖ ≤ R ^ k / (k.factorial : ℝ) := by
  have hR : 0 ≤ R := le_trans (abs_nonneg z) hz
  have hfk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfk1 : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    Real.norm_eq_abs, Real.norm_natCast]
  calc |z| ^ k / ((k + 1).factorial : ℝ) ≤ |z| ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hfk hfk1
    _ ≤ R ^ k / (k.factorial : ℝ) := by
        apply div_le_div_of_nonneg_right _ hfk.le
        exact pow_le_pow_left₀ (abs_nonneg z) hz k

lemma hasDerivAt_Ein (z : ℝ) : HasDerivAt Ein (hfS z) z := by
  set R : ℝ := |z| + 1 with hRdef
  have hRpos : 0 < R := by positivity
  have hsum : Summable (fun k : ℕ => R ^ k / (k.factorial : ℝ)) := Real.summable_pow_div_factorial R
  have hz : z ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  have h := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (u := fun k : ℕ => R ^ k / (k.factorial : ℝ))
    (t := Metric.ball (0 : ℝ) R) (y₀ := 0) (y := z)
    (g := fun (k : ℕ) (x : ℝ) => (-1) ^ k * x ^ (k + 1) / (((k : ℝ) + 1) * ((k + 1).factorial : ℝ)))
    (g' := fun (k : ℕ) (x : ℝ) => (-1) ^ k * x ^ k / ((k + 1).factorial : ℝ))
    hsum Metric.isOpen_ball (convex_ball (0 : ℝ) R).isPreconnected ?_ ?_ (Metric.mem_ball_self hRpos) ?_ hz
  · exact h
  · intro k y _
    have h1 := (hasDerivAt_pow (k + 1) y).const_mul ((-1 : ℝ) ^ k)
    have h2 := h1.div_const (((k : ℝ) + 1) * ((k + 1).factorial : ℝ))
    refine HasDerivAt.congr_deriv h2 ?_
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  · intro k y hy
    apply hfS_term_bound
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    exact hy.le
  · simp

lemma hfS_mul (z : ℝ) : z * hfS z = 1 - Real.exp (-z) := by
  have h1 : HasSum (fun n : ℕ => (-z) ^ n / (n.factorial : ℝ)) (Real.exp (-z)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-z)
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at h2
  have h3 : (fun k : ℕ => (-z) * ((-1) ^ k * z ^ k / ((k + 1).factorial : ℝ))) =
      fun n : ℕ => (-z) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    funext k
    rw [pow_succ, neg_pow z k]
    ring
  have h4 : HasSum (fun k : ℕ => (-z) * ((-1) ^ k * z ^ k / ((k + 1).factorial : ℝ)))
      (Real.exp (-z) - 1) := by
    rw [h3]; exact h2
  have h5 : (-z) * hfS z = Real.exp (-z) - 1 := by
    unfold hfS
    rw [← tsum_mul_left]
    exact h4.tsum_eq
  linarith

lemma hfS_continuous : Continuous hfS := by
  rw [continuous_iff_continuousAt]
  intro z0
  set R : ℝ := |z0| + 1 with hRdef
  have hRpos : 0 < R := by positivity
  have hsum : Summable (fun k : ℕ => R ^ k / (k.factorial : ℝ)) := Real.summable_pow_div_factorial R
  have hc : ContinuousOn hfS (Metric.ball (0 : ℝ) R) := by
    unfold hfS
    refine continuousOn_tsum (u := fun k : ℕ => R ^ k / (k.factorial : ℝ)) ?_ hsum ?_
    · intro k
      fun_prop
    · intro k y hy
      apply hfS_term_bound
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      exact hy.le
  have hz : z0 ∈ Metric.ball (0 : ℝ) R := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith
  exact hc.continuousAt (Metric.isOpen_ball.mem_nhds hz)

lemma Ein_zero : Ein 0 = 0 := by
  unfold Ein
  simp

theorem OMA.solution : type_of% @OMA.S_mo_195585.main := by
  intro a δ ha hδ0 hδ1
  set L : ℝ := Real.log a with hL
  have hexpL : Real.exp L = a := Real.exp_log ha
  let F : ℝ → ℝ := fun T => Ein (-L * T) + a * Ein (L * T)
  let Fd : ℝ → ℝ := fun T => (-L) * hfS (-L * T) + a * (L * hfS (L * T))
  have hF : ∀ T, HasDerivAt F (Fd T) T := by
    intro T
    have h1 := (hasDerivAt_Ein (-L * T)).comp T ((hasDerivAt_id T).const_mul (-L))
    have h2 := (hasDerivAt_Ein (L * T)).comp T ((hasDerivAt_id T).const_mul L)
    have h3 := h1.add (h2.const_mul a)
    refine HasDerivAt.congr_deriv h3 ?_
    simp only [Fd]
    ring
  have hFd_cont : Continuous Fd := by
    have := hfS_continuous
    simp only [Fd]
    fun_prop
  have hid : ∀ x : ℝ, x ≠ 0 → Fd x = (a ^ x - 1) * (a ^ (1 - x) - 1) / x := by
    intro x hx
    have e1 : a ^ x = Real.exp (L * x) := by rw [Real.rpow_def_of_pos ha]
    have e2 : a ^ (1 - x) = a * Real.exp (-(L * x)) := by
      rw [Real.rpow_def_of_pos ha, mul_sub, mul_one, Real.exp_sub, hexpL, ← hL]
      rw [Real.exp_neg]; field_simp
    have hA := hfS_mul (-L * x)
    have hB := hfS_mul (L * x)
    rw [show -(-L * x) = L * x by ring] at hA
    rw [e1, e2, eq_div_iff hx]
    have hee : Real.exp (L * x) * Real.exp (-(L * x)) = 1 := by
      rw [← Real.exp_add]; simp
    simp only [Fd]
    rw [show -L * x = -L * x from rfl] at hA
    linear_combination hA + a * hB - a * hee
  have hint : ∀ x : ℝ, x ≠ 0 → x ≠ 1 →
      (a ^ x - 1) * (a ^ (1 - x) - 1) / (x * (1 - x)) = Fd x + Fd (1 - x) := by
    intro x hx0 hx1
    have h1x : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
    rw [hid x hx0, hid (1 - x) h1x, sub_sub_cancel]
    field_simp
    ring
  have hae : ∫ x in δ..1, (a ^ x - 1) * (a ^ (1 - x) - 1) / (x * (1 - x)) =
      ∫ x in δ..1, (Fd x + Fd (1 - x)) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(Set.countable_singleton (1 : ℝ)).ae_notMem volume] with x hx hxI
    have hxm : x ∈ Set.Ioc δ 1 := by
      rwa [Set.uIoc_of_le hδ1.le] at hxI
    apply hint x (by linarith [hxm.1]) (by simpa using hx)
  have hc1 : Continuous (fun x : ℝ => Fd (1 - x)) := by
    have := hFd_cont
    fun_prop
  rw [hae, intervalIntegral.integral_add (hFd_cont.intervalIntegrable _ _) (hc1.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left (fun x => Fd x) 1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hF x)
      (hFd_cont.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x _ => hF x)
      (hFd_cont.intervalIntegrable _ _)]
  have hF0 : F 0 = 0 := by
    simp only [F, mul_zero, Ein_zero]; ring
  simp only [sub_self, hF0] at *
  simp only [F]
  ring
