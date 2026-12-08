import OMAStatements.S_mo_211156

open OMA.S_mo_211156 MeasureTheory Set Filter Topology

lemma mo211156_gamma_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ 1 / Real.Gamma (1 - t) ∧
      1 / Real.Gamma (1 - t) ≤ C := by
  have hcont : ContinuousOn Real.Gamma (Set.Icc (1:ℝ) 2) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono (fun x hx => by
      simp only [Set.mem_Ioi]; exact lt_of_lt_of_le one_pos hx.1)
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (1:ℝ) ≤ 2)) hcont
  have hm : 0 < Real.Gamma x0 :=
    Real.Gamma_pos_of_pos (lt_of_lt_of_le one_pos hx0.1)
  refine ⟨1 / Real.Gamma x0, by positivity, fun t ht => ?_⟩
  by_cases h0 : 1 - t = 0
  · rw [h0, Real.Gamma_zero]; simp; positivity
  · have hy : 0 < 1 - t := lt_of_le_of_ne (by linarith [ht.2]) (Ne.symm h0)
    have hg : 0 < Real.Gamma (1 - t) := Real.Gamma_pos_of_pos hy
    refine ⟨by positivity, ?_⟩
    have h1 : Real.Gamma x0 ≤ Real.Gamma (1 - t + 1) :=
      isMinOn_iff.mp hmin (1 - t + 1) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [Real.Gamma_add_one h0] at h1
    have h2 : Real.Gamma x0 ≤ Real.Gamma (1 - t) := by nlinarith [ht.1]
    exact one_div_le_one_div_of_le hm h2

lemma mo211156_key :
    Tendsto (fun L : ℝ => ∫ u in (0:ℝ)..L, Real.exp (-u) * (u / Real.Gamma (1 - u / L)))
      atTop (𝓝 1) := by
  obtain ⟨C, hC, hCb⟩ := mo211156_gamma_bound
  set F : ℝ → ℝ → ℝ := fun L u =>
    (Set.Ioo 0 L).indicator (fun u => Real.exp (-u) * (u / Real.Gamma (1 - u / L))) u with hF
  set f : ℝ → ℝ := (Set.Ioi 0).indicator (fun u => Real.exp (-u) * u) with hf
  set bd : ℝ → ℝ := (Set.Ioi 0).indicator (fun u => C * (Real.exp (-u) * u)) with hbd
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u) * u) (Set.Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := 2) (by norm_num)
    refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
    norm_num
  have hbdint : Integrable bd := by
    rw [hbd, integrable_indicator_iff measurableSet_Ioi]
    exact (hint.const_mul C)
  have hfval : ∫ u, f u = 1 := by
    rw [hf, integral_indicator measurableSet_Ioi]
    have := Real.Gamma_eq_integral (s := 2) (by norm_num)
    rw [Real.Gamma_two] at this
    rw [this]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    norm_num
  have hmain : Tendsto (fun L : ℝ => ∫ u, F L u) atTop (𝓝 (∫ u, f u)) := by
    refine tendsto_integral_filter_of_dominated_convergence bd ?_ ?_ hbdint ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      rw [hF]
      refine (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr ?_
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine (Real.continuous_exp.comp continuous_neg).continuousOn.mul ?_
      refine continuousOn_id.div ?_ (fun u hu => ?_)
      · refine Real.differentiableOn_Gamma_Ioi.continuousOn.comp
          ((continuous_const.sub (continuous_id.div_const L)).continuousOn) (fun u hu => ?_)
        simp only [Set.mem_Ioi]
        have : u / L < 1 := (div_lt_one hL).mpr hu.2
        linarith
      · have : u / L < 1 := (div_lt_one hL).mpr hu.2
        exact (Real.Gamma_pos_of_pos (by linarith)).ne'
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      refine Filter.Eventually.of_forall (fun u => ?_)
      rw [hF, hbd]
      simp only
      by_cases hu : u ∈ Set.Ioo 0 L
      · have hu0 : 0 < u := hu.1
        have huI : u ∈ Set.Ioi (0:ℝ) := hu0
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem huI]
        have hb := hCb (u / L) ⟨by positivity, ((div_le_one hL).mpr hu.2.le)⟩
        have e : Real.exp (-u) * (u / Real.Gamma (1 - u / L)) =
            (Real.exp (-u) * u) * (1 / Real.Gamma (1 - u / L)) := by ring
        rw [e, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hb.1)]
        calc Real.exp (-u) * u * (1 / Real.Gamma (1 - u / L)) ≤ Real.exp (-u) * u * C :=
              mul_le_mul_of_nonneg_left hb.2 (by positivity)
          _ = C * (Real.exp (-u) * u) := by ring
      · rw [Set.indicator_of_notMem hu]
        simp only [norm_zero]
        by_cases hu' : u ∈ Set.Ioi (0:ℝ)
        · rw [Set.indicator_of_mem hu']; have : 0 < u := hu'
          positivity
        · rw [Set.indicator_of_notMem hu']
    · refine Filter.Eventually.of_forall (fun u => ?_)
      by_cases hu : 0 < u
      · have huI : u ∈ Set.Ioi (0:ℝ) := hu
        rw [hf]; rw [Set.indicator_of_mem huI]
        have hc : ContinuousAt Real.Gamma 1 :=
          (Real.differentiableAt_Gamma (fun m => by
            intro h; have := Nat.cast_nonneg (α := ℝ) m; linarith)).continuousAt
        have hl : Tendsto (fun L : ℝ => 1 - u / L) atTop (𝓝 1) := by
          have := (tendsto_const_nhds (x := u)).div_atTop tendsto_id
          simpa using (tendsto_const_nhds (x := (1:ℝ))).sub this
        have h2 : Tendsto (fun L : ℝ => Real.Gamma (1 - u / L)) atTop (𝓝 1) := by
          have := hc.tendsto.comp hl
          rw [Real.Gamma_one] at this
          exact this
        have h3 : Tendsto (fun L : ℝ => Real.exp (-u) * (u / Real.Gamma (1 - u / L))) atTop
            (𝓝 (Real.exp (-u) * (u / 1))) :=
          (tendsto_const_nhds.mul ((tendsto_const_nhds).div h2 one_ne_zero))
        rw [div_one] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop u] with L hL
        rw [hF]; simp only
        rw [Set.indicator_of_mem (show u ∈ Set.Ioo 0 L from ⟨hu, hL⟩)]
      · have huI : u ∉ Set.Ioi (0:ℝ) := hu
        rw [hf]; rw [Set.indicator_of_notMem huI]
        refine tendsto_const_nhds.congr (fun L => ?_)
        rw [hF]; simp only
        rw [Set.indicator_of_notMem (fun h => hu h.1)]
  rw [hfval] at hmain
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with L hL
  rw [hF]
  simp only
  rw [integral_indicator measurableSet_Ioo, intervalIntegral.integral_of_le hL,
    integral_Ioc_eq_integral_Ioo]

lemma mo211156_pt (n : ℕ) (x : ℝ) (hx : x ∈ Set.uIcc (0:ℝ) 1) :
    -((n:ℝ) ^ (x - 1) / Real.Gamma (x - 1)) = (n:ℝ) ^ (x - 1) * ((1 - x) / Real.Gamma x) := by
  rw [Set.uIcc_of_le zero_le_one] at hx
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    have : Real.Gamma ((0:ℝ) - 1) = 0 := by
      have := Real.Gamma_neg_nat_eq_zero 1
      simpa [sub_eq_add_neg] using this
    rw [this]; simp
  · rcases eq_or_lt_of_le hx.2 with h1 | h1
    · subst h1; simp
    · have hne : x - 1 ≠ 0 := by linarith
      have hg := Real.Gamma_add_one hne
      rw [sub_add_cancel] at hg
      rw [hg]
      have : Real.Gamma (x - 1) ≠ 0 := by
        intro h0'
        rw [h0', mul_zero] at hg
        exact (Real.Gamma_pos_of_pos h0).ne' (by rw [hg])
      field_simp
      ring

lemma mo211156_reduce (n : ℕ) (hn : 2 ≤ n) :
    I n * (Real.log n) ^ 2 =
      ∫ u in (0:ℝ)..Real.log n, Real.exp (-u) * (u / Real.Gamma (1 - u / Real.log n)) := by
  have hnpos : (0:ℝ) < n := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hL0 : Real.log n ≠ 0 := hL.ne'
  set L := Real.log n with hLdef
  have h1 : I n = ∫ x in (0:ℝ)..1, (n:ℝ) ^ (x - 1) * ((1 - x) / Real.Gamma x) := by
    unfold I
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun x hx => mo211156_pt n x hx)
  have h2 := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => (n:ℝ) ^ (x - 1) * ((1 - x) / Real.Gamma x)) (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero] at h2
  rw [← h2] at h1
  have h3 : ∀ t : ℝ, (n:ℝ) ^ ((1 - t) - 1) * ((1 - (1 - t)) / Real.Gamma (1 - t)) =
      Real.exp (-(L * t)) * (t / Real.Gamma (1 - t)) := by
    intro t
    rw [Real.rpow_def_of_pos hnpos]
    congr 2
    · rw [← hLdef]; ring_nf
    · ring
  simp_rw [h3] at h1
  have h4 := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ => Real.exp (-u) * ((u / L) / Real.Gamma (1 - u / L))) (a := 0) (b := 1) hL0
  have h5 : ∀ t : ℝ, Real.exp (-(L * t)) * (t / Real.Gamma (1 - t)) =
      (fun u : ℝ => Real.exp (-u) * ((u / L) / Real.Gamma (1 - u / L))) (L * t) := by
    intro t
    simp only
    rw [mul_div_cancel_left₀ _ hL0]
  simp_rw [h5] at h1
  rw [h4, mul_zero, mul_one, smul_eq_mul] at h1
  have h6 : ∀ u : ℝ, Real.exp (-u) * ((u / L) / Real.Gamma (1 - u / L)) =
      L⁻¹ * (Real.exp (-u) * (u / Real.Gamma (1 - u / L))) := by
    intro u; ring
  simp_rw [h6] at h1
  rw [intervalIntegral.integral_const_mul] at h1
  rw [h1]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_211156.main := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have := mo211156_key.comp hlog
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Function.comp_apply, mo211156_reduce n hn]
