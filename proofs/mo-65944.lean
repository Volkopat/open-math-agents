import OMAStatements.S_mo_65944

open OMA.S_mo_65944 MeasureTheory Complex Filter Topology Set
open scoped Convolution

lemma mo65944_circ (g : ℂ → ℂ) (z : ℂ) (r : ℝ) (hr : 0 < r) (h : ∮ w in C(z, r), g w = 0) :
    ∫ θ in (0:ℝ)..2 * Real.pi, Complex.exp (θ * I) * g (circleMap z r θ) = 0 := by
  have h1 : ∮ w in C(z, r), g w =
      ((r : ℂ) * I) * ∫ θ in (0:ℝ)..2 * Real.pi, Complex.exp (θ * I) * g (circleMap z r θ) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp only [deriv_circleMap, circleMap_zero, smul_eq_mul]
    ring
  rw [h1] at h
  have : ((r : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') I_ne_zero
  exact (mul_eq_zero.mp h).resolve_left this

lemma mo65944_exp_int : ∫ θ in (0:ℝ)..2 * Real.pi, Complex.exp (θ * I) = 0 := by
  have : ∀ θ : ℝ, Complex.exp (θ * I) = Complex.exp (I * θ) := fun θ => by rw [mul_comm]
  simp_rw [this]
  rw [integral_exp_mul_complex I_ne_zero]
  have h1 : Complex.exp (I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [mul_comm]; push_cast; exact Complex.exp_two_pi_mul_I
  rw [h1]
  simp

lemma mo65944_exp_int2 : ∫ θ in (0:ℝ)..2 * Real.pi, Complex.exp (θ * I) * Complex.exp (θ * I) = 0 := by
  have : ∀ θ : ℝ, Complex.exp (θ * I) * Complex.exp (θ * I) = Complex.exp ((2 * I) * θ) := fun θ => by
    rw [← Complex.exp_add]; congr 1; ring
  simp_rw [this]
  rw [integral_exp_mul_complex (by simp)]
  have h1 : Complex.exp ((2 * I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have : (2 * I) * ((2 * Real.pi : ℝ) : ℂ) = (2 : ℕ) * (2 * Real.pi * I) := by push_cast; ring
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  rw [h1]
  simp

lemma mo65944_lim (g : ℂ → ℂ) (hg : ContDiff ℝ 1 g) (z : ℂ)
    (h0 : ∀ r : ℝ, 0 < r →
      ∫ θ in (0:ℝ)..2 * Real.pi, Complex.exp (θ * I) * g (circleMap z r θ) = 0) :
    ∫ θ in (0:ℝ)..2 * Real.pi, Complex.exp (θ * I) * (fderiv ℝ g z (Complex.exp (θ * I))) = 0 := by
  have hgc : Continuous g := hg.continuous
  have key : ∀ r : ℝ, 0 < r → ∫ θ in (0:ℝ)..2 * Real.pi,
      Complex.exp (θ * I) * ((r:ℂ)⁻¹ * (g (circleMap z r θ) - g z)) = 0 := by
    intro r hr
    have hc1 : Continuous fun θ : ℝ => Complex.exp (θ * I) * g (circleMap z r θ) := by
      have := continuous_circleMap z r
      fun_prop
    have hc2 : Continuous fun θ : ℝ => Complex.exp (θ * I) * g z := by fun_prop
    have e1 : ∀ θ : ℝ, Complex.exp (θ * I) * ((r:ℂ)⁻¹ * (g (circleMap z r θ) - g z)) =
        (r:ℂ)⁻¹ * (Complex.exp (θ * I) * g (circleMap z r θ) - Complex.exp (θ * I) * g z) :=
      fun θ => by ring
    simp_rw [e1]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      h0 r hr, intervalIntegral.integral_mul_const, mo65944_exp_int]
    simp
  set L := fderiv ℝ g z with hL
  have hd : HasFDerivAt g L z := (hg.differentiable one_ne_zero z).hasFDerivAt
  -- bound on the derivative near z
  obtain ⟨C, hC⟩ : ∃ C, ∀ w ∈ Metric.closedBall z 1, ‖fderiv ℝ g w‖ ≤ C :=
    (isCompact_closedBall z 1).exists_bound_of_continuousOn
      (hg.continuous_fderiv one_ne_zero).continuousOn
  have hbound : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ θ : ℝ,
      ‖Complex.exp (θ * I) * ((r:ℂ)⁻¹ * (g (circleMap z r θ) - g z))‖ ≤ C := by
    intro r hr hr1 θ
    have hmv := (convex_closedBall z 1).norm_image_sub_le_of_norm_fderiv_le
      (f := g) (fun w _ => hg.differentiable one_ne_zero w) hC
      (Metric.mem_closedBall_self zero_le_one) (y := circleMap z r θ) (by
        rw [Metric.mem_closedBall, dist_eq_norm, circleMap, add_sub_cancel_left,
          norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr]
        exact hr1)
    have hn : ‖circleMap z r θ - z‖ = r := by
      rw [circleMap, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rw [hn] at hmv
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC z (Metric.mem_closedBall_self zero_le_one))
    rw [inv_mul_le_iff₀ hr]
    linarith [hmv]
  have hlim : Tendsto (fun r : ℝ => ∫ θ in (0:ℝ)..2 * Real.pi,
      Complex.exp (θ * I) * ((r:ℂ)⁻¹ * (g (circleMap z r θ) - g z))) (𝓝[>] 0)
      (𝓝 (∫ θ in (0:ℝ)..2 * Real.pi, Complex.exp (θ * I) * (L (Complex.exp (θ * I))))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall (fun r => Continuous.aestronglyMeasurable ?_)
      have := continuous_circleMap z r
      fun_prop
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with r hr
      exact Eventually.of_forall (fun θ _ => hbound r hr.1 hr.2 θ)
    · refine Eventually.of_forall (fun θ _ => ?_)
      set u := Complex.exp (θ * I) with hu
      have hφ : HasDerivAt (fun r : ℝ => z + r • u) u 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add z
      have hL' : HasFDerivAt g L ((fun r : ℝ => z + r • u) 0) := by simpa using hd
      have h2 := (hL'.comp_hasDerivAt (0:ℝ) hφ)
      have h3 := (hasDerivAt_iff_tendsto_slope.mp h2).mono_left
        (nhdsWithin_mono (0:ℝ) (fun x (hx : 0 < x) => ne_of_gt hx))
      have h4 := h3.const_mul u
      refine h4.congr (fun r => ?_)
      simp [slope_def_module, circleMap, Complex.real_smul, hu, mul_comm]
  have h5 : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∫ θ in (0:ℝ)..2 * Real.pi,
      Complex.exp (θ * I) * ((r:ℂ)⁻¹ * (g (circleMap z r θ) - g z)) = 0 :=
    eventually_nhdsWithin_of_forall (fun r hr => key r hr)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (h5.mono fun r hr => hr.symm))

lemma mo65944_smooth (g : ℂ → ℂ) (hg : ContDiff ℝ 1 g)
    (h : ∀ (z : ℂ) (r : ℝ), 0 < r → (∮ w in C(z, r), g w) = 0) : Differentiable ℂ g := by
  intro z
  have hd : DifferentiableAt ℝ g z := hg.differentiable one_ne_zero z
  have hint := mo65944_lim g hg z (fun r hr => mo65944_circ g z r hr (h z r hr))
  set L := fderiv ℝ g z with hL
  set a : ℂ := (L 1 - I * L I) / 2 with ha
  set b : ℂ := (L 1 + I * L I) / 2 with hb
  have hdec : ∀ w : ℂ, L w = a * w + b * (starRingEnd ℂ) w := by
    intro w
    have e : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I := by
      apply Complex.ext <;> simp
    have e2 : L w = (w.re : ℝ) • L 1 + (w.im : ℝ) • L I := by
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul]
    rw [e2]
    conv_rhs => rw [← Complex.re_add_im w]
    simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, ha, hb]
    linear_combination (↑w.im * L I) * Complex.I_sq
  have hint2 : ∀ θ : ℝ, Complex.exp (θ * I) * L (Complex.exp (θ * I)) =
      a * (Complex.exp (θ * I) * Complex.exp (θ * I)) + b := by
    intro θ
    rw [hdec]
    have : Complex.exp (θ * I) * (starRingEnd ℂ) (Complex.exp (θ * I)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      simp
    linear_combination b * this
  simp_rw [hint2] at hint
  have c1 : Continuous fun θ : ℝ => a * (Complex.exp (θ * I) * Complex.exp (θ * I)) := by fun_prop
  have c2 : Continuous fun _ : ℝ => b := continuous_const
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, mo65944_exp_int2] at hint
  have hb0 : b = 0 := by simpa [Real.pi_ne_zero] using hint
  rw [differentiableAt_iff_restrictScalars ℝ hd]
  refine ⟨(1 : ℂ →L[ℂ] ℂ).smulRight a, ?_⟩
  ext w
  have h1 := hdec w
  rw [hb0] at h1
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul]
  linear_combination -h1

lemma mo65944_conv_circle (f : ℂ → ℂ) (hf : Continuous f) (φ : ℂ → ℝ) (hφc : Continuous φ)
    (hφs : HasCompactSupport φ)
    (h : ∀ (z : ℂ) (r : ℝ), 0 < r → (∮ w in C(z, r), f w) = 0) (z : ℂ) (r : ℝ) (hr : 0 < r) :
    ∮ w in C(z, r), (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) w = 0 := by
  have hconv : ∀ x, (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x = ∫ t, φ t • f (x - t) := by
    intro x; simp [convolution_def]
  set F : ℝ → ℂ → ℂ := fun θ t => (circleMap 0 r θ * I) * (φ t • f (circleMap z r θ - t)) with hF
  have hFc : Continuous (Function.uncurry F) := by
    have h1 := continuous_circleMap 0 r
    have h2 := continuous_circleMap z r
    have h3 : Continuous fun p : ℝ × ℂ => (circleMap 0 r p.1 * I) * (φ p.2 • f (circleMap z r p.1 - p.2)) := by
      refine Continuous.mul (by fun_prop) (Continuous.smul (hφc.comp continuous_snd) (hf.comp ?_))
      fun_prop
    exact h3
  have h1 : ∮ w in C(z, r), (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) w =
      ∫ θ in (0:ℝ)..2 * Real.pi, ∫ t, F θ t := by
    rw [circleIntegral]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp only [deriv_circleMap, smul_eq_mul, hconv, hF]
    rw [integral_const_mul]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ θ ∈ Icc (0:ℝ) (2 * Real.pi), ∀ t ∈ tsupport φ,
      ‖f (circleMap z r θ - t)‖ ≤ M := by
    have hK : IsCompact ((fun p : ℝ × ℂ => circleMap z r p.1 - p.2) ''
        (Icc (0:ℝ) (2 * Real.pi) ×ˢ tsupport φ)) :=
      (isCompact_Icc.prod hφs).image (by have := continuous_circleMap z r; fun_prop)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun θ hθ t ht => hM _ ⟨(θ, t), ⟨hθ, ht⟩, rfl⟩⟩
  have hprod : (volume.restrict (Ioc (0:ℝ) (2 * Real.pi))).prod (volume : Measure ℂ) =
      (volume.prod volume).restrict (Ioc (0:ℝ) (2 * Real.pi) ×ˢ (univ : Set ℂ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0:ℝ) (2 * Real.pi))).prod (volume : Measure ℂ)) := by
    have hb : Integrable (fun t : ℂ => ‖φ t‖) volume :=
      (hφc.integrable_of_hasCompactSupport hφs).norm
    have hG : Integrable (fun p : ℝ × ℂ => (1:ℝ) * ((r * |M|) * ‖φ p.2‖))
        ((volume.restrict (Ioc (0:ℝ) (2 * Real.pi))).prod (volume : Measure ℂ)) :=
      Integrable.mul_prod (integrable_const 1) (hb.const_mul (r * |M|))
    refine hG.mono' hFc.aestronglyMeasurable ?_
    rw [hprod, ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine Eventually.of_forall (fun p hp => ?_)
    obtain ⟨θ, t⟩ := p
    have hθ : θ ∈ Icc (0:ℝ) (2 * Real.pi) := Ioc_subset_Icc_self hp.1
    simp only [Function.uncurry_apply_pair, hF, one_mul]
    by_cases ht : t ∈ tsupport φ
    · have hf1 := hM θ hθ t ht
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, circleMap_zero, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr, norm_smul, Real.norm_eq_abs]
      have h0 := abs_nonneg (φ t)
      have h3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hf1.trans (le_abs_self M)) h0) hr.le
      calc _ ≤ r * (|φ t| * |M|) := h3
        _ = _ := by ring
    · have : φ t = 0 := image_eq_zero_of_notMem_tsupport ht
      simp [this]
  rw [h1, intervalIntegral.integral_of_le (by positivity), integral_integral_swap hint]
  have h2 : ∀ t : ℂ, ∫ θ in Ioc (0:ℝ) (2 * Real.pi), F θ t = 0 := by
    intro t
    have e1 : ∀ θ : ℝ, F θ t = φ t • ((circleMap 0 r θ * I) * f (circleMap z r θ - t)) :=
      fun θ => by simp only [hF]; rw [mul_smul_comm]
    simp_rw [e1]
    rw [integral_smul, ← intervalIntegral.integral_of_le (by positivity)]
    have e2 : ∮ w in C(z - t, r), f w = ∫ θ in (0:ℝ)..2 * Real.pi,
        (circleMap 0 r θ * I) * f (circleMap z r θ - t) := by
      rw [circleIntegral]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      simp only [deriv_circleMap, smul_eq_mul, circleMap]
      ring_nf
    rw [← e2, h (z - t) r hr, smul_zero]
  simp [h2]


theorem OMA.solution : type_of% @OMA.S_mo_65944.main := by
  intro f hf h
  have hb : ∀ n : ℕ, ∃ b : ContDiffBump (0 : ℂ), b.rOut = 1 / ((n : ℝ) + 1) := by
    intro n
    refine ⟨⟨1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 1), by positivity, ?_⟩, rfl⟩
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  choose φ hφ using hb
  have hFc : ∀ n : ℕ, ContDiff ℝ 1 (((φ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
    fun n => ((φ n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (n := 1) (φ n).contDiff_normed hf.locallyIntegrable
  have hdiff : ∀ n : ℕ,
      Differentiable ℂ (((φ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) := by
    intro n
    exact mo65944_smooth _ (hFc n) (fun z r hr => mo65944_conv_circle f hf _
      ((φ n).contDiff_normed (n := 0) |>.continuous) (φ n).hasCompactSupport_normed h z r hr)
  have hloc : TendstoLocallyUniformly
      (fun (n : ℕ) => ((φ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) f atTop := by
    rw [tendstoLocallyUniformly_iff_forall_tendsto]
    intro x
    have hrOut : Tendsto (fun i : ℕ × ℂ => (φ i.1).rOut) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
      simp_rw [hφ]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat).comp tendsto_fst
    have h1 : Tendsto (fun y : ℕ × ℂ =>
        (((φ y.1).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y.2)
        (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
      ContDiffBump.convolution_tendsto_right (μ := volume) (φ := fun i : ℕ × ℂ => φ i.1)
        (g := fun _ => f) (k := fun i => i.2) (x₀ := x) (z₀ := f x) hrOut
        (Eventually.of_forall fun _ => hf.aestronglyMeasurable)
        ((hf.tendsto x).comp tendsto_snd) tendsto_snd
    have h2 : Tendsto (fun y : ℕ × ℂ => f y.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
      (hf.tendsto x).comp tendsto_snd
    exact (h2.prodMk_nhds h1).mono_right (nhds_le_uniformity (f x))
  exact differentiableOn_univ.mp
    ((tendstoLocallyUniformlyOn_univ.mpr hloc).differentiableOn
      (Eventually.of_forall fun n => (hdiff n).differentiableOn) isOpen_univ)
