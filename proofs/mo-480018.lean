import OMAStatements.S_mo_480018

open MeasureTheory Set Filter Topology intervalIntegral

lemma trig_id (t : ℝ) :
    3 * Real.sin t ^ 2 * Real.cos t = 3 / 4 * (Real.cos t - Real.cos (3 * t)) := by
  have h : Real.cos (3 * t) = 4 * Real.cos t ^ 3 - 3 * Real.cos t := Real.cos_three_mul t
  have h2 : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by rw [Real.sin_sq]
  rw [h, h2]; ring

lemma cinv_int' (c : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ => s⁻¹ * Real.cos (c * s)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.mul
  · apply continuousOn_inv₀.mono
    intro x hx
    have : 0 < min a b := lt_min ha hb
    exact ne_of_gt (lt_of_lt_of_le this (by simpa [uIcc] using hx.1))
  · exact (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn

lemma cinv_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ => s⁻¹ * Real.cos s) volume a b := by
  simpa using cinv_int' 1 ha hb

lemma cos3_scale {ε r : ℝ} :
    ∫ t in ε..r, t⁻¹ * Real.cos (3 * t) = ∫ s in (3 * ε)..(3 * r), s⁻¹ * Real.cos s := by
  have e : ∀ t : ℝ, t⁻¹ * Real.cos (3 * t) = 3 * ((3 * t)⁻¹ * Real.cos (3 * t)) := by
    intro t
    by_cases ht : t = 0
    · simp [ht]
    · field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul,
    integral_comp_mul_left (fun s : ℝ => s⁻¹ * Real.cos s) (by norm_num : (3:ℝ) ≠ 0)]
  simp

lemma cos3_int {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∫ t in ε..r, (Real.cos t - Real.cos (3 * t)) / t =
      (∫ t in ε..(3 * ε), t⁻¹ * Real.cos t) - ∫ t in r..(3 * r), t⁻¹ * Real.cos t := by
  have h3ε : 0 < 3 * ε := by positivity
  have h3r : 0 < 3 * r := by positivity
  have h1 : ∫ t in ε..r, (Real.cos t - Real.cos (3 * t)) / t =
      (∫ t in ε..r, t⁻¹ * Real.cos t) - ∫ t in ε..r, t⁻¹ * Real.cos (3 * t) := by
    rw [← intervalIntegral.integral_sub (cinv_int hε hr)]
    · congr 1; ext t; ring
    · exact cinv_int' 3 hε hr
  have h2 := cos3_scale (ε := ε) (r := r)
  have h4 : (∫ t in ε..r, t⁻¹ * Real.cos t) = (∫ t in ε..(3 * ε), t⁻¹ * Real.cos t) +
      ∫ t in (3 * ε)..r, t⁻¹ * Real.cos t :=
    (integral_add_adjacent_intervals (cinv_int hε h3ε) (cinv_int h3ε hr)).symm
  have h5 : (∫ s in (3 * ε)..(3 * r), s⁻¹ * Real.cos s) = (∫ t in (3 * ε)..r, t⁻¹ * Real.cos t) +
      ∫ t in r..(3 * r), t⁻¹ * Real.cos t :=
    (integral_add_adjacent_intervals (cinv_int h3ε hr) (cinv_int hr h3r)).symm
  rw [h1, h2, h4, h5]; ring

lemma pos_of_mem_uIcc {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : x ∈ uIcc a b) : 0 < x :=
  lt_of_lt_of_le (lt_min ha hb) (by simpa [uIcc] using hx.1)

lemma ibp1 {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∫ t in ε..r, Real.sin t ^ 3 / t ^ 2 =
      -(Real.sin r ^ 3 / r) + Real.sin ε ^ 3 / ε +
        3 / 4 * ∫ t in ε..r, (Real.cos t - Real.cos (3 * t)) / t := by
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := ε) (b := r)
    (u := fun t : ℝ => Real.sin t ^ 3) (u' := fun t : ℝ => 3 * Real.sin t ^ 2 * Real.cos t)
    (v := fun t : ℝ => -t⁻¹) (v' := fun t : ℝ => (t ^ 2)⁻¹)
    (fun x _ => by
      have := (Real.hasDerivAt_sin x).fun_pow 3
      simpa using this)
    (fun x hx => by
      have hx0 : x ≠ 0 := (pos_of_mem_uIcc hε hr hx).ne'
      simpa using (hasDerivAt_inv hx0).fun_neg)
    (by
      apply Continuous.intervalIntegrable
      fun_prop)
    (by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.inv₀
      · fun_prop
      · intro x hx
        exact (pow_pos (pos_of_mem_uIcc hε hr hx) 2).ne')
  have e1 : ∫ t in ε..r, Real.sin t ^ 3 / t ^ 2 = ∫ t in ε..r, Real.sin t ^ 3 * (t ^ 2)⁻¹ := by
    congr 1
  rw [e1, key]
  have e2 : ∫ t in ε..r, 3 * Real.sin t ^ 2 * Real.cos t * -t⁻¹ =
      -(3 / 4 * ∫ t in ε..r, (Real.cos t - Real.cos (3 * t)) / t) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1
    ext t
    rw [mul_neg, trig_id]
    ring
  rw [e2]
  ring

lemma E_bound {ε : ℝ} (hε : 0 < ε) :
    ‖(∫ t in ε..(3 * ε), t⁻¹ * Real.cos t) - Real.log 3‖ ≤ 3 * ε ^ 2 := by
  have h3ε : 0 < 3 * ε := by positivity
  have hlog : ∫ t in ε..(3 * ε), t⁻¹ = Real.log 3 := by
    rw [integral_inv_of_pos hε h3ε]
    congr 1
    field_simp
  have hint1 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume ε (3 * ε) := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_inv₀.mono
    intro x hx
    exact (pos_of_mem_uIcc hε h3ε hx).ne'
  have hsub : (∫ t in ε..(3 * ε), t⁻¹ * Real.cos t) - Real.log 3 =
      ∫ t in ε..(3 * ε), t⁻¹ * (Real.cos t - 1) := by
    rw [← hlog, ← intervalIntegral.integral_sub (cinv_int hε h3ε) hint1]
    congr 1; ext t; ring
  rw [hsub]
  have hb : ∀ t ∈ Set.uIoc ε (3 * ε), ‖t⁻¹ * (Real.cos t - 1)‖ ≤ 3 * ε / 2 := by
    intro t ht
    have ht' : ε < t ∧ t ≤ 3 * ε := by
      have := ht
      rw [uIoc_of_le (by linarith)] at this
      exact this
    have tpos : 0 < t := lt_trans hε ht'.1
    have h1 := Real.one_sub_sq_div_two_le_cos (x := t)
    have h2 := Real.cos_le_one t
    rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos tpos,
      abs_of_nonpos (by linarith)]
    have : -(Real.cos t - 1) ≤ t ^ 2 / 2 := by linarith
    calc t⁻¹ * -(Real.cos t - 1) ≤ t⁻¹ * (t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 tpos.le)
      _ = t / 2 := by field_simp
      _ ≤ 3 * ε / 2 := by linarith [ht'.2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  calc _ ≤ 3 * ε / 2 * |3 * ε - ε| := this
    _ = 3 * ε ^ 2 := by
      rw [abs_of_pos (by linarith)]; ring

lemma tail_bound {r : ℝ} (hr : 0 < r) :
    ‖∫ t in r..(3 * r), t⁻¹ * Real.cos t‖ ≤ 4 / r := by
  have h3r : 0 < 3 * r := by positivity
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := r) (b := 3 * r)
    (u := fun t : ℝ => t⁻¹) (u' := fun t : ℝ => -(t ^ 2)⁻¹)
    (v := Real.sin) (v' := Real.cos)
    (fun x hx => by
      have hx0 : x ≠ 0 := (pos_of_mem_uIcc hr h3r hx).ne'
      simpa using hasDerivAt_inv hx0)
    (fun x _ => Real.hasDerivAt_sin x)
    (by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀
      · fun_prop
      · intro x hx
        exact (pow_pos (pos_of_mem_uIcc hr h3r hx) 2).ne')
    (Real.continuous_cos.intervalIntegrable _ _)
  rw [key]
  have hb : ∀ t ∈ Set.uIoc r (3 * r), ‖-(t ^ 2)⁻¹ * Real.sin t‖ ≤ 1 / r ^ 2 := by
    intro t ht
    have ht' : r < t ∧ t ≤ 3 * r := by
      have := ht
      rw [uIoc_of_le (by linarith)] at this
      exact this
    have tpos : 0 < t := lt_trans hr ht'.1
    rw [norm_mul, norm_neg, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow,
      abs_of_pos tpos]
    have hs : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have hinv : (t ^ 2)⁻¹ ≤ 1 / r ^ 2 := by
      rw [one_div]
      exact inv_anti₀ (pow_pos hr 2) (pow_le_pow_left₀ hr.le ht'.1.le 2)
    calc (t ^ 2)⁻¹ * |Real.sin t| ≤ (t ^ 2)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (by positivity))
      _ ≤ 1 / r ^ 2 := by simpa using hinv
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hI2 : ‖∫ t in r..(3 * r), -(t ^ 2)⁻¹ * Real.sin t‖ ≤ 2 / r := by
    calc _ ≤ 1 / r ^ 2 * |3 * r - r| := hI
      _ = 2 / r := by rw [abs_of_pos (by linarith)]; field_simp; ring
  have e1 : ‖(3 * r)⁻¹ * Real.sin (3 * r)‖ ≤ 1 / r := by
    rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h3r]
    have hs : |Real.sin (3 * r)| ≤ 1 := Real.abs_sin_le_one _
    calc (3 * r)⁻¹ * |Real.sin (3 * r)| ≤ (3 * r)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.2 h3r.le)
      _ ≤ 1 / r := by
        rw [mul_one, one_div]
        exact inv_anti₀ hr (by linarith)
  have e2 : ‖r⁻¹ * Real.sin r‖ ≤ 1 / r := by
    rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr]
    have hs : |Real.sin r| ≤ 1 := Real.abs_sin_le_one _
    calc r⁻¹ * |Real.sin r| ≤ r⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hr.le)
      _ = 1 / r := by simp
  have h4 := norm_sub_le ((3 * r)⁻¹ * Real.sin (3 * r) - r⁻¹ * Real.sin r)
    (∫ t in r..(3 * r), -(t ^ 2)⁻¹ * Real.sin t)
  have h5 := norm_sub_le ((3 * r)⁻¹ * Real.sin (3 * r)) (r⁻¹ * Real.sin r)
  have h6 : 4 / r = 1 / r + 1 / r + 2 / r := by ring
  have h7 : (3 * r)⁻¹ * Real.sin (3 * r) - r⁻¹ * Real.sin r -
      ∫ t in r..(3 * r), -(t ^ 2)⁻¹ * Real.sin t =
      (3 * r)⁻¹ * Real.sin (3 * r) - r⁻¹ * Real.sin r -
      ∫ t in r..(3 * r), -(t ^ 2)⁻¹ * Real.sin t := rfl
  show ‖(3 * r)⁻¹ * Real.sin (3 * r) - r⁻¹ * Real.sin r -
      ∫ t in r..(3 * r), -(t ^ 2)⁻¹ * Real.sin t‖ ≤ 4 / r
  linarith

lemma g_abs_le {t : ℝ} (ht : 0 < t) : |Real.sin t ^ 3 / t ^ 2| ≤ t := by
  have h1 : |Real.sin t| ≤ t := by simpa [abs_of_pos ht] using Real.abs_sin_le_abs (x := t)
  have h2 : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  rw [abs_div, abs_pow, abs_pow, abs_of_pos ht, div_le_iff₀ (pow_pos ht 2)]
  have h0 : 0 ≤ |Real.sin t| := abs_nonneg _
  calc |Real.sin t| ^ 3 = |Real.sin t| * |Real.sin t| ^ 2 := by ring
    _ ≤ t * t ^ 2 := by
        apply mul_le_mul h1 _ (by positivity) ht.le
        exact pow_le_pow_left₀ h0 h1 2

lemma g_abs_le' {t : ℝ} (ht : 0 < t) : |Real.sin t ^ 3 / t ^ 2| ≤ (t ^ 2)⁻¹ := by
  have h2 : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  have h0 : 0 ≤ |Real.sin t| := abs_nonneg _
  rw [abs_div, abs_pow, abs_pow, abs_of_pos ht, div_eq_mul_inv]
  have : |Real.sin t| ^ 3 ≤ 1 := pow_le_one₀ h0 h2
  calc |Real.sin t| ^ 3 * (t ^ 2)⁻¹ ≤ 1 * (t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = (t ^ 2)⁻¹ := one_mul _

lemma g_meas : Measurable (fun t : ℝ => Real.sin t ^ 3 / t ^ 2) := by fun_prop

lemma g_int : IntegrableOn (fun t : ℝ => Real.sin t ^ 3 / t ^ 2) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  apply IntegrableOn.union
  · have : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) := by
      simp
    refine Integrable.mono' this g_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Real.norm_eq_abs]
    exact (g_abs_le ht.1).trans ht.2
  · have h : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine Integrable.mono' h g_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have tpos : 0 < t := lt_trans one_pos ht
    rw [Real.norm_eq_abs]
    refine (g_abs_le' tpos).trans (le_of_eq ?_)
    rw [Real.rpow_neg tpos.le, Real.rpow_two]

lemma sin_tail_tendsto :
    Tendsto (fun r : ℝ => Real.sin r ^ 3 / r) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hr, div_eq_mul_inv]
  have h2 : |Real.sin r| ≤ 1 := Real.abs_sin_le_one r
  have h0 : 0 ≤ |Real.sin r| := abs_nonneg _
  have : |Real.sin r| ^ 3 ≤ 1 := pow_le_one₀ h0 h2
  calc |Real.sin r| ^ 3 * r⁻¹ ≤ 1 * r⁻¹ := mul_le_mul_of_nonneg_right this (by positivity)
    _ = r⁻¹ := one_mul _

lemma tail_tendsto :
    Tendsto (fun r : ℝ => ∫ t in r..(3 * r), t⁻¹ * Real.cos t) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => 4 * r⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 4
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_gt_atTop 0] with r hr
  have := tail_bound hr
  rw [div_eq_mul_inv] at this
  exact this

lemma Ioi_formula {ε : ℝ} (hε : 0 < ε) :
    ∫ t in Ioi ε, Real.sin t ^ 3 / t ^ 2 =
      Real.sin ε ^ 3 / ε + 3 / 4 * ∫ t in ε..(3 * ε), t⁻¹ * Real.cos t := by
  have h1 := intervalIntegral_tendsto_integral_Ioi ε (g_int.mono_set (Ioi_subset_Ioi hε.le))
    tendsto_id
  have h2 : Tendsto (fun r : ℝ => -(Real.sin r ^ 3 / r) + Real.sin ε ^ 3 / ε +
      3 / 4 * ((∫ t in ε..(3 * ε), t⁻¹ * Real.cos t) - ∫ t in r..(3 * r), t⁻¹ * Real.cos t))
      atTop (𝓝 (-0 + Real.sin ε ^ 3 / ε +
        3 / 4 * ((∫ t in ε..(3 * ε), t⁻¹ * Real.cos t) - 0))) := by
    apply Tendsto.add
    · exact (sin_tail_tendsto.neg).add tendsto_const_nhds
    · exact (tendsto_const_nhds.sub tail_tendsto).const_mul _
  have h3 : (fun r : ℝ => ∫ t in ε..r, Real.sin t ^ 3 / t ^ 2) =ᶠ[atTop]
      fun r : ℝ => -(Real.sin r ^ 3 / r) + Real.sin ε ^ 3 / ε +
      3 / 4 * ((∫ t in ε..(3 * ε), t⁻¹ * Real.cos t) - ∫ t in r..(3 * r), t⁻¹ * Real.cos t) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [ibp1 hε hr, cos3_int hε hr]
  have h4 := tendsto_nhds_unique h1 ((h2.congr' h3.symm))
  rw [h4]; ring

lemma Ioc_small {ε : ℝ} (hε : 0 < ε) :
    ‖∫ t in Ioc 0 ε, Real.sin t ^ 3 / t ^ 2‖ ≤ ε * ε := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 ε)
    (f := fun t : ℝ => Real.sin t ^ 3 / t ^ 2) (C := ε) (by simp)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact (g_abs_le ht.1).trans ht.2)
  simpa [Real.volume_real_Ioc, hε.le, mul_comm] using this

lemma final_bound {ε : ℝ} (hε : 0 < ε) :
    |(∫ t in Ioi (0 : ℝ), Real.sin t ^ 3 / t ^ 2) - 3 / 4 * Real.log 3| ≤ 5 * ε ^ 2 := by
  have hsplit : ∫ t in Ioi (0 : ℝ), Real.sin t ^ 3 / t ^ 2 =
      (∫ t in Ioc 0 ε, Real.sin t ^ 3 / t ^ 2) + ∫ t in Ioi ε, Real.sin t ^ 3 / t ^ 2 := by
    calc ∫ t in Ioi (0 : ℝ), Real.sin t ^ 3 / t ^ 2
        = ∫ t in Ioc 0 ε ∪ Ioi ε, Real.sin t ^ 3 / t ^ 2 := by rw [Ioc_union_Ioi_eq_Ioi hε.le]
      _ = _ := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (g_int.mono_set Ioc_subset_Ioi_self) (g_int.mono_set (Ioi_subset_Ioi hε.le))
  have h1 := Ioc_small hε
  have h2 := E_bound hε
  have h3 : |Real.sin ε ^ 3 / ε| ≤ ε * ε := by
    have := g_abs_le hε
    have e : Real.sin ε ^ 3 / ε = Real.sin ε ^ 3 / ε ^ 2 * ε := by field_simp
    rw [e, abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_right this hε.le
  rw [Real.norm_eq_abs] at h1 h2
  rw [hsplit, Ioi_formula hε]
  have e2 : (∫ t in Ioc 0 ε, Real.sin t ^ 3 / t ^ 2) + (Real.sin ε ^ 3 / ε +
      3 / 4 * ∫ t in ε..(3 * ε), t⁻¹ * Real.cos t) - 3 / 4 * Real.log 3 =
      (∫ t in Ioc 0 ε, Real.sin t ^ 3 / t ^ 2) + Real.sin ε ^ 3 / ε +
      3 / 4 * ((∫ t in ε..(3 * ε), t⁻¹ * Real.cos t) - Real.log 3) := by ring
  rw [e2]
  have h4 := abs_add_le ((∫ t in Ioc 0 ε, Real.sin t ^ 3 / t ^ 2) + Real.sin ε ^ 3 / ε)
    (3 / 4 * ((∫ t in ε..(3 * ε), t⁻¹ * Real.cos t) - Real.log 3))
  have h5 := abs_add_le (∫ t in Ioc 0 ε, Real.sin t ^ 3 / t ^ 2) (Real.sin ε ^ 3 / ε)
  have h6 : |3 / 4 * ((∫ t in ε..(3 * ε), t⁻¹ * Real.cos t) - Real.log 3)| ≤ 3 / 4 * (3 * ε ^ 2) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3 / 4)]
    exact mul_le_mul_of_nonneg_left h2 (by norm_num)
  nlinarith [sq_nonneg ε]

lemma main_value : ∫ t in Ioi (0 : ℝ), Real.sin t ^ 3 / t ^ 2 = 3 / 4 * Real.log 3 := by
  by_contra hne
  set d := |(∫ t in Ioi (0 : ℝ), Real.sin t ^ 3 / t ^ 2) - 3 / 4 * Real.log 3| with hd
  have hdpos : 0 < d := abs_pos.2 (sub_ne_zero.2 hne)
  have hε : 0 < min 1 (d / 10) := lt_min one_pos (by positivity)
  have hb := final_bound hε
  have h1 : min 1 (d / 10) ≤ 1 := min_le_left _ _
  have h2 : min 1 (d / 10) ≤ d / 10 := min_le_right _ _
  set e := min 1 (d / 10)
  have : 5 * e ^ 2 ≤ 5 * e * (d / 10) := by
    nlinarith [hε]
  nlinarith [hε]

theorem OMA.solution : type_of% @OMA.S_mo_480018.main := ⟨g_int, main_value⟩
