import OMAStatements.S_mo_257447

open OMA.S_mo_257447 MeasureTheory Filter Topology

noncomputable def Mk (W : ℝ) (h : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∫ y in (-W)..W, (-y) ^ k * Real.exp (-(x * y)) * h y

lemma Mk_hasDerivAt (W : ℝ) (hW : 0 < W) (h : ℝ → ℝ) (hh : Continuous h) (k : ℕ) (x₀ : ℝ) :
    HasDerivAt (Mk W h k) (Mk W h (k + 1) x₀) x₀ := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ y ∈ Set.Icc (-W) W, ‖h y‖ ≤ C :=
    (isCompact_Icc).exists_bound_of_continuousOn hh.continuousOn
  have hcont : ∀ (m : ℕ) (x : ℝ), Continuous (fun y : ℝ => (-y) ^ m * Real.exp (-(x * y)) * h y) := by
    intro m x
    have h1 : Continuous (fun y : ℝ => (-y) ^ m) := by fun_prop
    have h2 : Continuous (fun y : ℝ => Real.exp (-(x * y))) := by fun_prop
    exact (h1.mul h2).mul hh
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -W) (b := W)
    (F := fun x y => (-y) ^ k * Real.exp (-(x * y)) * h y)
    (F' := fun x y => (-y) ^ (k + 1) * Real.exp (-(x * y)) * h y)
    (x₀ := x₀) (s := Metric.ball x₀ 1)
    (bound := fun _ => W ^ (k + 1) * Real.exp ((|x₀| + 1) * W) * C)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall fun x => (hcont k x).aestronglyMeasurable)
    ((hcont k x₀).intervalIntegrable _ _)
    (hcont (k + 1) x₀).aestronglyMeasurable
    ?_ intervalIntegrable_const ?_
  · exact key.2
  · refine Filter.Eventually.of_forall fun t ht x hx => ?_
    rw [Set.uIoc_of_le (by linarith)] at ht
    have htW : |t| ≤ W := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hxR : |x| ≤ |x₀| + 1 := by
      have := abs_sub_abs_le_abs_sub x x₀
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith
    have hexp : Real.exp (-(x * t)) ≤ Real.exp ((|x₀| + 1) * W) := by
      apply Real.exp_le_exp.mpr
      have h3 : -(x * t) ≤ |x * t| := neg_le_abs _
      rw [abs_mul] at h3
      have h4 : |x| * |t| ≤ (|x₀| + 1) * W :=
        mul_le_mul hxR htW (abs_nonneg _) (by positivity)
      linarith
    have hht : ‖h t‖ ≤ C := hC t ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, Real.abs_exp]
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) hht
    have hpow : |t| ^ (k + 1) ≤ W ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg _) htW _
    rw [Real.norm_eq_abs] at hht
    exact mul_le_mul (mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)) hht
      (abs_nonneg _) (by positivity)
  · refine Filter.Eventually.of_forall fun t _ x _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => -(x * t)) (-t) x := by
      have := ((hasDerivAt_id' x).mul_const t).neg
      rwa [one_mul] at this
    have h2 := (h1.exp).const_mul ((-t) ^ k) |>.mul_const (h t)
    rw [show (-t) ^ (k + 1) * Real.exp (-(x * t)) * h t
      = (-t) ^ k * (Real.exp (-(x * t)) * -t) * h t by ring]
    exact h2

lemma iteratedDeriv_Mk (W : ℝ) (hW : 0 < W) (h : ℝ → ℝ) (hh : Continuous h) (k : ℕ) :
    iteratedDeriv k (Mk W h 0) = Mk W h k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (Mk_hasDerivAt W hW h hh n x).deriv

lemma iteratedDeriv_poly (p : Polynomial ℝ) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) = fun x => (Polynomial.derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [Function.iterate_succ_apply']
    exact Polynomial.deriv _

lemma moments_zero (W : ℝ) (hW : 0 < W) (h : ℝ → ℝ) (hh : Continuous h) (p : Polynomial ℝ)
    (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, p.eval x = Mk W h 0 x) (k : ℕ) (hk : p.natDegree < k) :
    ∫ y in (-W)..W, y ^ k * h y = 0 := by
  have ev : (fun x => p.eval x) =ᶠ[𝓝 (0 : ℝ)] Mk W h 0 := by
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with x hx using hp x hx
  have h1 := Filter.EventuallyEq.iteratedDeriv_eq k ev
  rw [iteratedDeriv_poly, iteratedDeriv_Mk W hW h hh] at h1
  have h2 : Polynomial.derivative^[k] p = 0 := Polynomial.iterate_derivative_eq_zero hk
  rw [h2] at h1
  simp only [Polynomial.eval_zero] at h1
  have h3 : Mk W h k 0 = (-1) ^ k * ∫ y in (-W)..W, y ^ k * h y := by
    unfold Mk
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext y
    rw [neg_pow]
    simp
    ring
  rw [h3] at h1
  rcases mul_eq_zero.mp h1.symm with h4 | h4
  · exact absurd h4 (pow_ne_zero _ (by norm_num))
  · exact h4

lemma ortho_poly (W : ℝ) (h : ℝ → ℝ) (hh : Continuous h) (d : ℕ)
    (hm : ∀ k, d < k → ∫ y in (-W)..W, y ^ k * h y = 0) (q : Polynomial ℝ) :
    ∫ y in (-W)..W, q.eval y * (y ^ (d + 1) * h y) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    have hi : ∀ r : Polynomial ℝ, IntervalIntegrable (fun y => r.eval y * (y ^ (d + 1) * h y))
        volume (-W) W := by
      intro r
      have : Continuous (fun y : ℝ => r.eval y * (y ^ (d + 1) * h y)) := by
        have := r.continuous
        fun_prop
      exact this.intervalIntegrable _ _
    simp only [Polynomial.eval_add, add_mul]
    rw [intervalIntegral.integral_add (hi p) (hi q), hp, hq, add_zero]
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have : ∀ y : ℝ, a * y ^ n * (y ^ (d + 1) * h y) = a * (y ^ (n + d + 1) * h y) := by
      intro y; ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, hm (n + d + 1) (by omega), mul_zero]

lemma phi_zero (W : ℝ) (hW : 0 < W) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (hq : ∀ q : Polynomial ℝ, ∫ y in (-W)..W, q.eval y * φ y = 0) :
    ∀ y ∈ Set.Icc (-W) W, φ y = 0 := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ y ∈ Set.Icc (-W) W, ‖φ y‖ ≤ C :=
    (isCompact_Icc).exists_bound_of_continuousOn hφ.continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨by linarith, hW.le⟩)
  set I := ∫ y in (-W)..W, φ y * φ y with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) (fun y _ => mul_self_nonneg _)
  have hbound : ∀ ε : ℝ, 0 < ε → I ≤ C * ε * (2 * W) := by
    intro ε hε
    let φc : C(Set.Icc (-W) W, ℝ) := ⟨fun y => φ y.1, hφ.comp continuous_subtype_val⟩
    obtain ⟨q, hq'⟩ := exists_polynomial_near_continuousMap (-W) W φc ε hε
    have hqy : ∀ y ∈ Set.Icc (-W) W, ‖q.eval y - φ y‖ ≤ ε := by
      intro y hy
      have := ContinuousMap.norm_coe_le_norm (q.toContinuousMapOn (Set.Icc (-W) W) - φc) ⟨y, hy⟩
      simp only [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply] at this
      exact le_trans this hq'.le
    have hsplit : I = ∫ y in (-W)..W, (φ y * (φ y - q.eval y) + q.eval y * φ y) := by
      rw [hI]
      congr 1; funext y; ring
    have hc1 : Continuous (fun y => φ y * (φ y - q.eval y)) := by
      have := q.continuous
      fun_prop
    have hc2 : Continuous (fun y => q.eval y * φ y) := by
      have := q.continuous
      fun_prop
    rw [hsplit, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _), hq q, add_zero]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -W) (b := W)
      (f := fun y => φ y * (φ y - q.eval y)) (C := C * ε) (by
        intro y hy
        rw [Set.uIoc_of_le (by linarith)] at hy
        have hy' : y ∈ Set.Icc (-W) W := ⟨hy.1.le, hy.2⟩
        rw [norm_mul]
        have := hqy y hy'
        rw [norm_sub_rev] at this
        exact mul_le_mul (hC y hy') this (norm_nonneg _) hC0)
    have h2 : |W - -W| = 2 * W := by
      rw [abs_of_nonneg (by linarith)]; ring
    rw [h2] at this
    exact le_trans (le_abs_self _) (by simpa using this)
  have hIz : I = 0 := by
    by_contra hne
    have hpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hne)
    have := hbound (I / (2 * (C * (2 * W) + 1))) (by positivity)
    have hB : 0 ≤ C * (2 * W) := by positivity
    have e1 : C * (I / (2 * (C * (2 * W) + 1))) * (2 * W) =
        I * (C * (2 * W)) / (2 * (C * (2 * W) + 1)) := by
      field_simp
    rw [e1, div_eq_mul_inv] at this
    have hden : 0 < 2 * (C * (2 * W) + 1) := by positivity
    have : I * (C * (2 * W)) < I * (2 * (C * (2 * W) + 1)) := by nlinarith
    have h5 : I * (C * (2 * W)) / (2 * (C * (2 * W) + 1)) < I := by
      rw [div_lt_iff₀ hden]; exact this
    have h6 : I ≤ I * (C * (2 * W)) / (2 * (C * (2 * W) + 1)) := by
      have := hbound (I / (2 * (C * (2 * W) + 1))) (by positivity)
      rw [e1] at this
      exact this
    linarith
  have hae : (fun y => φ y * φ y) =ᵐ[volume.restrict (Set.Ioc (-W) W)] 0 := by
    rw [← intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by linarith)
      (Filter.Eventually.of_forall fun y => mul_self_nonneg _)
      ((hφ.mul hφ).intervalIntegrable _ _)]
    exact hIz
  have hae' : (fun y => φ y * φ y) =ᵐ[volume.restrict (Set.Icc (-W) W)] 0 := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact hae
  have heq := Measure.eqOn_Icc_of_ae_eq volume (by linarith : (-W) ≠ W) hae'
    (hφ.mul hφ).continuousOn continuousOn_const
  intro y hy
  have := heq hy
  simp only [Pi.zero_apply] at this
  exact mul_self_eq_zero.mp this

lemma core (W : ℝ) (hW : 0 < W) (h : ℝ → ℝ) (hh : Continuous h) (p : Polynomial ℝ)
    (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, p.eval x = Mk W h 0 x) : ∀ y ∈ Set.Icc (-W) W, h y = 0 := by
  have hφ : Continuous (fun y : ℝ => y ^ (p.natDegree + 1) * h y) := by fun_prop
  have hz := phi_zero W hW _ hφ
    (ortho_poly W h hh p.natDegree (fun k hk => moments_zero W hW h hh p hp k hk))
  have h0 : ∀ y ∈ Set.Icc (-W) W, y ≠ 0 → h y = 0 := by
    intro y hy hy0
    have := hz y hy
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd (pow_eq_zero_iff (by omega) |>.mp h1) hy0
    · exact h1
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0
    have hcl : IsClosed {t : ℝ | h t = 0} := isClosed_eq hh continuous_const
    have hsub : Set.Ioc 0 W ⊆ {t : ℝ | h t = 0} := by
      intro t ht
      exact h0 t ⟨by linarith [ht.1], ht.2⟩ ht.1.ne'
    have := hcl.closure_subset_iff.mpr hsub
    rw [closure_Ioc hW.ne] at this
    exact this ⟨le_refl _, hW.le⟩
  · exact h0 y hy hy0

theorem OMA.solution : type_of% @OMA.S_mo_257447.main := by
  intro W hW g hg p hp y hy
  set gt : ℝ → ℝ := fun y => g (max (-W) (min W y)) with hgt
  have hmem : ∀ y : ℝ, max (-W) (min W y) ∈ Set.Icc (-W) W := by
    intro y
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgtc : Continuous gt := by
    have hc : Continuous (fun y : ℝ => max (-W) (min W y)) := by fun_prop
    exact hg.comp_continuous hc hmem
  have hgtg : ∀ y ∈ Set.Icc (-W) W, gt y = g y := by
    intro y hy
    simp only [hgt]
    rw [min_eq_right hy.2, max_eq_right hy.1]
  have hcosh : Continuous (fun y : ℝ => Real.cosh y) := Real.continuous_cosh
  have hhc : Continuous (fun y : ℝ => gt y / Real.cosh y) :=
    hgtc.div hcosh (fun y => (Real.cosh_pos y).ne')
  have hp' : ∀ x ∈ Set.Icc (-1 : ℝ) 1, p.eval x = Mk W (fun y => gt y / Real.cosh y) 0 x := by
    intro x hx
    rw [hp x hx]
    unfold Mk
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    simp only
    rw [hgtg y hy]
    ring
  have := core W hW _ hhc p hp' y hy
  rw [← hgtg y hy]
  rcases div_eq_zero_iff.mp this with h1 | h1
  · exact h1
  · exact absurd h1 (Real.cosh_pos y).ne'
