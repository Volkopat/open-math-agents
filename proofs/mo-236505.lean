import OMAStatements.S_mo_236505

open MeasureTheory ProbabilityTheory InformationTheory

noncomputable def PP (δ M : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 - δ) • volume.restrict (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) +
    ENNReal.ofReal δ • volume.restrict (Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1))

lemma icc_int1 (u : ℝ) : ∫ x in Set.Icc u (u + 1), x = u + 1 / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  simp only [integral_id]
  ring

lemma icc_int2 (u : ℝ) : ∫ x in Set.Icc u (u + 1), x ^ 2 = u ^ 2 + u + 1 / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  simp only [integral_pow]
  ring

lemma icc_int0 (u : ℝ) : ∫ _ in Set.Icc u (u + 1), (1:ℝ) = 1 := by
  rw [setIntegral_const, Real.volume_real_Icc]
  simp

lemma setint_prod (s : Set ℝ) (f h : ℝ → ℝ) :
    ∫ z in s ×ˢ s, f z.1 * h z.2 = (∫ x in s, f x) * ∫ y in s, h y := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul]

lemma PP_integral (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (g : ℝ × ℝ → ℝ) (hg : Continuous g) :
    ∫ z, g z ∂(PP δ M) = (1 - δ) * (∫ z in Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1, g z) +
      δ * ∫ z in Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1), g z := by
  unfold PP
  have h1 : Integrable g (ENNReal.ofReal (1 - δ) • volume.restrict
      (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)) := by
    apply Integrable.smul_measure
    · exact (hg.continuousOn).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    · simp
  have h2 : Integrable g (ENNReal.ofReal δ • volume.restrict
      (Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1))) := by
    apply Integrable.smul_measure
    · exact (hg.continuousOn).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    · simp
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hδ0.le]
  simp only [smul_eq_mul]

lemma I1 : ∫ x in Set.Icc (0:ℝ) 1, x = 1 / 2 := by simpa using icc_int1 0
lemma I2 : ∫ x in Set.Icc (0:ℝ) 1, x ^ 2 = 1 / 3 := by simpa using icc_int2 0
lemma I0 : ∫ _ in Set.Icc (0:ℝ) 1, (1:ℝ) = 1 := by simp

lemma PP_fg (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (f h : ℝ → ℝ) (hf : Continuous f)
    (hh : Continuous h) :
    ∫ z, f z.1 * h z.2 ∂(PP δ M) =
      (1 - δ) * ((∫ x in Set.Icc (0:ℝ) 1, f x) * ∫ y in Set.Icc (0:ℝ) 1, h y) +
      δ * ((∫ x in Set.Icc M (M + 1), f x) * ∫ y in Set.Icc M (M + 1), h y) := by
  rw [PP_integral δ M hδ0 hδ1 (fun z => f z.1 * h z.2) (by fun_prop), setint_prod, setint_prod]

lemma PP_EX (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ z, z.1 ∂(PP δ M) = (1 - δ) * (1 / 2) + δ * (M + 1 / 2) := by
  have := PP_fg δ M hδ0 hδ1 (fun x => x) (fun _ => 1) continuous_id continuous_const
  simp only [mul_one] at this
  rw [this, I1, icc_int1, I0, icc_int0]
  simp only [mul_one]

lemma PP_EY (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ z, z.2 ∂(PP δ M) = (1 - δ) * (1 / 2) + δ * (M + 1 / 2) := by
  have := PP_fg δ M hδ0 hδ1 (fun _ => 1) (fun x => x) continuous_const continuous_id
  simp only [one_mul] at this
  rw [this, I1, icc_int1, I0, icc_int0]
  simp only [one_mul]

lemma PP_EXX (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ z, z.1 ^ 2 ∂(PP δ M) = (1 - δ) * (1 / 3) + δ * (M ^ 2 + M + 1 / 3) := by
  have := PP_fg δ M hδ0 hδ1 (fun x => x ^ 2) (fun _ => 1) (continuous_pow 2) continuous_const
  simp only [mul_one] at this
  rw [this, I2, icc_int2, I0, icc_int0]
  simp only [mul_one]

lemma PP_EYY (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ z, z.2 ^ 2 ∂(PP δ M) = (1 - δ) * (1 / 3) + δ * (M ^ 2 + M + 1 / 3) := by
  have := PP_fg δ M hδ0 hδ1 (fun _ => 1) (fun x => x ^ 2) continuous_const (continuous_pow 2)
  simp only [one_mul] at this
  rw [this, I2, icc_int2, I0, icc_int0]
  simp only [one_mul]

lemma PP_EXY (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ z, z.1 * z.2 ∂(PP δ M) = (1 - δ) * (1 / 2 * (1 / 2)) + δ * ((M + 1 / 2) * (M + 1 / 2)) := by
  have := PP_fg δ M hδ0 hδ1 (fun x => x) (fun x => x) continuous_id continuous_id
  rw [this, I1, icc_int1]

lemma PP_univ (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) : PP δ M Set.univ = 1 := by
  unfold PP
  simp only [Measure.add_apply, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, smul_eq_mul]
  have e2 : M + 1 - M = 1 := by ring
  rw [e2, sub_zero, ENNReal.ofReal_one, mul_one, mul_one, mul_one,
    ← ENNReal.ofReal_add (by linarith) hδ0.le]
  simp

lemma PP_ae_bound (δ M : ℝ) (hM : 0 ≤ M) :
    ∀ᵐ z ∂(PP δ M), ‖z.1‖ ≤ M + 1 ∧ ‖z.2‖ ≤ M + 1 := by
  unfold PP
  rw [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
    simp only [Real.norm_eq_abs, abs_le]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
    simp only [Real.norm_eq_abs, abs_le]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma corr_gt (c ε : ℝ) (hε : 0 < ε) (hc : 1 / ε ≤ c) :
    1 - ε < c / Real.sqrt ((1 / 12 + c) * (1 / 12 + c)) := by
  have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hc
  rw [Real.sqrt_mul_self (by positivity), lt_div_iff₀ (by positivity)]
  have h1 : 1 ≤ ε * c := by
    have := mul_le_mul_of_nonneg_left hc hε.le
    rwa [mul_one_div_cancel hε.ne'] at this
  nlinarith

lemma PP_memLp (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 0 ≤ M) :
    MemLp Prod.fst 2 (PP δ M) ∧ MemLp Prod.snd 2 (PP δ M) := by
  have : IsProbabilityMeasure (PP δ M) := ⟨PP_univ δ M hδ0 hδ1⟩
  have hb := PP_ae_bound δ M hM
  exact ⟨MemLp.of_bound measurable_fst.aestronglyMeasurable (M + 1)
      (hb.mono fun z hz => hz.1),
    MemLp.of_bound measurable_snd.aestronglyMeasurable (M + 1) (hb.mono fun z hz => hz.2)⟩

lemma PP_stats (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 0 ≤ M) :
    cov[Prod.fst, Prod.snd; PP δ M] = δ * (1 - δ) * M ^ 2 ∧
    Var[Prod.fst; PP δ M] = 1 / 12 + δ * (1 - δ) * M ^ 2 ∧
    Var[Prod.snd; PP δ M] = 1 / 12 + δ * (1 - δ) * M ^ 2 := by
  have : IsProbabilityMeasure (PP δ M) := ⟨PP_univ δ M hδ0 hδ1⟩
  obtain ⟨hX, hY⟩ := PP_memLp δ M hδ0 hδ1 hM
  have eX : (PP δ M)[Prod.fst] = ∫ z, z.1 ∂PP δ M := rfl
  have eY : (PP δ M)[Prod.snd] = ∫ z, z.2 ∂PP δ M := rfl
  have eXX : (PP δ M)[(Prod.fst ^ 2 : ℝ × ℝ → ℝ)] = ∫ z, z.1 ^ 2 ∂PP δ M := rfl
  have eYY : (PP δ M)[(Prod.snd ^ 2 : ℝ × ℝ → ℝ)] = ∫ z, z.2 ^ 2 ∂PP δ M := rfl
  have eXY : (PP δ M)[(Prod.fst * Prod.snd : ℝ × ℝ → ℝ)] = ∫ z, z.1 * z.2 ∂PP δ M := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [covariance_eq_sub hX hY, eXY, eX, eY, PP_EXY δ M hδ0 hδ1, PP_EX δ M hδ0 hδ1,
      PP_EY δ M hδ0 hδ1]
    ring
  · rw [variance_eq_sub hX, eXX, eX, PP_EXX δ M hδ0 hδ1, PP_EX δ M hδ0 hδ1]
    ring
  · rw [variance_eq_sub hY, eYY, eY, PP_EYY δ M hδ0 hδ1, PP_EY δ M hδ0 hδ1]
    ring

noncomputable def aM : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)
noncomputable def bM (M : ℝ) : Measure ℝ := volume.restrict (Set.Icc M (M + 1))
noncomputable def muM (δ M : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - δ) • aM + ENNReal.ofReal δ • bM M

instance : IsFiniteMeasure aM := by unfold aM; infer_instance
instance (M : ℝ) : IsFiniteMeasure (bM M) := by unfold bM; infer_instance

lemma aM_univ : aM Set.univ = 1 := by simp [aM]
lemma bM_univ (M : ℝ) : bM M Set.univ = 1 := by simp [bM]

lemma PP_prod (δ M : ℝ) :
    PP δ M = ENNReal.ofReal (1 - δ) • aM.prod aM + ENNReal.ofReal δ • (bM M).prod (bM M) := by
  unfold PP aM bM
  simp only [Measure.volume_eq_prod, Measure.prod_restrict]

lemma PP_map_fst (δ M : ℝ) : (PP δ M).map Prod.fst = muM δ M := by
  rw [PP_prod, Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
    Measure.map_fst_prod, Measure.map_fst_prod, aM_univ, bM_univ]
  simp [muM]

lemma PP_map_snd (δ M : ℝ) : (PP δ M).map Prod.snd = muM δ M := by
  rw [PP_prod, Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
    Measure.map_snd_prod, Measure.map_snd_prod, aM_univ, bM_univ]
  simp [muM]

lemma muM_restrict_I (δ M : ℝ) (hM : 1 < M) :
    (muM δ M).restrict (Set.Icc (0:ℝ) 1) = ENNReal.ofReal (1 - δ) • aM := by
  have hd : Disjoint (Set.Icc (0:ℝ) 1) (Set.Icc M (M + 1)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    linarith [hx.2, hx'.1]
  unfold muM aM bM
  rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_self, hd.inter_eq]
  simp

lemma muM_restrict_J (δ M : ℝ) (hM : 1 < M) :
    (muM δ M).restrict (Set.Icc M (M + 1)) = ENNReal.ofReal δ • bM M := by
  have hd : Disjoint (Set.Icc M (M + 1)) (Set.Icc (0:ℝ) 1) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    linarith [hx.1, hx'.2]
  unfold muM aM bM
  rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_self, hd.inter_eq]
  simp

noncomputable def QQ (δ M : ℝ) : Measure (ℝ × ℝ) := (muM δ M).prod (muM δ M)

noncomputable def ff (δ M : ℝ) : ℝ × ℝ → ENNReal :=
  (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1).indicator (fun _ => (ENNReal.ofReal (1 - δ))⁻¹) +
    (Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1)).indicator (fun _ => (ENNReal.ofReal δ)⁻¹)

instance (δ M : ℝ) : IsFiniteMeasure (muM δ M) := by
  refine ⟨?_⟩
  unfold muM
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, aM_univ, bM_univ, mul_one]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

instance (δ M : ℝ) : IsFiniteMeasure (QQ δ M) := by
  unfold QQ; infer_instance

lemma QQ_restrict_I (δ M : ℝ) (hM : 1 < M) :
    (QQ δ M).restrict (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) =
      (ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 - δ)) • aM.prod aM := by
  unfold QQ
  rw [← Measure.prod_restrict, muM_restrict_I δ M hM, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul]

lemma QQ_restrict_J (δ M : ℝ) (hM : 1 < M) :
    (QQ δ M).restrict (Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1)) =
      (ENNReal.ofReal δ * ENNReal.ofReal δ) • (bM M).prod (bM M) := by
  unfold QQ
  rw [← Measure.prod_restrict, muM_restrict_J δ M hM, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul]

lemma ff_meas (δ M : ℝ) : Measurable (ff δ M) := by
  unfold ff
  exact (measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc)).add
    (measurable_const.indicator (measurableSet_Icc.prod measurableSet_Icc))

lemma PP_eq_withDensity (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 1 < M) :
    PP δ M = (QQ δ M).withDensity (ff δ M) := by
  have hp0 : ENNReal.ofReal (1 - δ) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  have hq0 : ENNReal.ofReal δ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  unfold ff
  rw [withDensity_add_left (measurable_const.indicator
    (measurableSet_Icc.prod measurableSet_Icc)),
    withDensity_indicator (measurableSet_Icc.prod measurableSet_Icc),
    withDensity_indicator (measurableSet_Icc.prod measurableSet_Icc),
    withDensity_const, withDensity_const, QQ_restrict_I δ M hM, QQ_restrict_J δ M hM,
    PP_prod, smul_smul, smul_smul]
  congr 2
  · rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 ENNReal.ofReal_ne_top, one_mul]
  · rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 ENNReal.ofReal_ne_top, one_mul]

lemma PP_A (δ M : ℝ) (hM : 1 < M) :
    PP δ M (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) = ENNReal.ofReal (1 - δ) := by
  have hd : Disjoint (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) (Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1)) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    linarith [hz.1.2, hz'.1.1]
  unfold PP
  simp only [Measure.add_apply, Measure.smul_apply,
    Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc), Set.inter_self,
    hd.inter_eq, smul_eq_mul, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    measure_empty]
  simp

lemma PP_B (δ M : ℝ) (hM : 1 < M) :
    PP δ M (Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1)) = ENNReal.ofReal δ := by
  have hd : Disjoint (Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1)) (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    linarith [hz.1.1, hz'.1.2]
  unfold PP
  simp only [Measure.add_apply, Measure.smul_apply,
    Measure.restrict_apply (measurableSet_Icc.prod measurableSet_Icc), Set.inter_self,
    hd.inter_eq, smul_eq_mul, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    measure_empty]
  simp

lemma AB_disj (M : ℝ) (hM : 1 < M) :
    Disjoint (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) (Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1)) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  linarith [hz.1.2, hz'.1.1]

lemma ff_A (δ M : ℝ) (hM : 1 < M) (z : ℝ × ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) :
    ff δ M z = (ENNReal.ofReal (1 - δ))⁻¹ := by
  have hz' : z ∉ Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1) := Set.disjoint_left.1 (AB_disj M hM) hz
  rw [ff, Pi.add_apply, Set.indicator_of_mem hz, Set.indicator_of_notMem hz', add_zero]

lemma ff_B (δ M : ℝ) (hM : 1 < M) (z : ℝ × ℝ) (hz : z ∈ Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1)) :
    ff δ M z = (ENNReal.ofReal δ)⁻¹ := by
  have hz' : z ∉ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 :=
    fun h => Set.disjoint_left.1 (AB_disj M hM) h hz
  rw [ff, Pi.add_apply, Set.indicator_of_mem hz, Set.indicator_of_notMem hz', zero_add]

lemma ae_AB (δ M : ℝ) :
    ∀ᵐ z ∂(PP δ M), z ∈ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 ∨
      z ∈ Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1) := by
  unfold PP
  rw [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
    exact Or.inl hz
  · apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with z hz
    exact Or.inr hz

noncomputable def hh (δ M : ℝ) : ℝ × ℝ → ℝ :=
  (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1).indicator (fun _ => -Real.log (1 - δ)) +
    (Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1)).indicator (fun _ => -Real.log δ)

lemma llr_ae (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 1 < M) :
    llr (PP δ M) (QQ δ M) =ᵐ[PP δ M] hh δ M := by
  have hac : PP δ M ≪ QQ δ M := by
    rw [PP_eq_withDensity δ M hδ0 hδ1 hM]
    exact withDensity_absolutelyContinuous _ _
  have hrn : (PP δ M).rnDeriv (QQ δ M) =ᵐ[QQ δ M] ff δ M := by
    have := Measure.rnDeriv_withDensity (QQ δ M) (ff_meas δ M)
    rwa [← PP_eq_withDensity δ M hδ0 hδ1 hM] at this
  filter_upwards [hac.ae_le hrn, ae_AB δ M] with z hz hAB
  rcases hAB with hA | hB
  · have hzB : z ∉ Set.Icc M (M + 1) ×ˢ Set.Icc M (M + 1) :=
      Set.disjoint_left.1 (AB_disj M hM) hA
    rw [llr_def]
    simp only [hz, ff_A δ M hM z hA, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ), Real.log_inv]
    rw [hh, Pi.add_apply, Set.indicator_of_mem hA, Set.indicator_of_notMem hzB, add_zero]
  · have hzA : z ∉ Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1 :=
      fun h => Set.disjoint_left.1 (AB_disj M hM) h hB
    rw [llr_def]
    simp only [hz, ff_B δ M hM z hB, ENNReal.toReal_inv, ENNReal.toReal_ofReal hδ0.le, Real.log_inv]
    rw [hh, Pi.add_apply, Set.indicator_of_mem hB, Set.indicator_of_notMem hzA, zero_add]

lemma hh_integrable (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Integrable (hh δ M) (PP δ M) := by
  have : IsProbabilityMeasure (PP δ M) := ⟨PP_univ δ M hδ0 hδ1⟩
  unfold hh
  exact ((integrable_const _).indicator (measurableSet_Icc.prod measurableSet_Icc)).add
    ((integrable_const _).indicator (measurableSet_Icc.prod measurableSet_Icc))

lemma hh_integral (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 1 < M) :
    ∫ z, hh δ M z ∂(PP δ M) = Real.negMulLog δ + Real.negMulLog (1 - δ) := by
  have : IsProbabilityMeasure (PP δ M) := ⟨PP_univ δ M hδ0 hδ1⟩
  unfold hh
  simp only [Pi.add_apply]
  rw [integral_add ((integrable_const _).indicator (measurableSet_Icc.prod measurableSet_Icc))
    ((integrable_const _).indicator (measurableSet_Icc.prod measurableSet_Icc)),
    integral_indicator_const _ (measurableSet_Icc.prod measurableSet_Icc),
    integral_indicator_const _ (measurableSet_Icc.prod measurableSet_Icc)]
  simp only [Measure.real, PP_A δ M hM, PP_B δ M hM, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - δ),
    ENNReal.toReal_ofReal hδ0.le, smul_eq_mul, Real.negMulLog]
  ring

lemma PP_kl (δ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hM : 1 < M) :
    (klDiv (PP δ M) (((PP δ M).map Prod.fst).prod ((PP δ M).map Prod.snd))).toReal =
      Real.negMulLog δ + Real.negMulLog (1 - δ) := by
  have hP : IsProbabilityMeasure (PP δ M) := ⟨PP_univ δ M hδ0 hδ1⟩
  rw [PP_map_fst, PP_map_snd]
  have hmu : IsProbabilityMeasure (muM δ M) := ⟨by
    rw [← PP_map_fst δ M, Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hQ : IsProbabilityMeasure (QQ δ M) := by unfold QQ; infer_instance
  change (klDiv (PP δ M) (QQ δ M)).toReal = _
  have hac : PP δ M ≪ QQ δ M := by
    rw [PP_eq_withDensity δ M hδ0 hδ1 hM]
    exact withDensity_absolutelyContinuous _ _
  rw [toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]),
    integral_congr_ae (llr_ae δ M hδ0 hδ1 hM), hh_integral δ M hδ0 hδ1 hM]

lemma exists_delta (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Real.negMulLog δ + Real.negMulLog (1 - δ) < ε := by
  have hc : Continuous (fun δ : ℝ => Real.negMulLog δ + Real.negMulLog (1 - δ)) := by
    fun_prop
  obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hc.continuousAt ε hε
  refine ⟨min (η / 2) (1 / 2), by positivity, by
    have := min_le_right (η / 2) (1 / 2); linarith, ?_⟩
  have h1 := h (x := min (η / 2) (1 / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have := min_le_left (η / 2) (1 / 2); linarith)
  simp only [Real.dist_eq, Real.negMulLog_zero, sub_zero, Real.negMulLog_one, add_zero] at h1
  exact lt_of_le_of_lt (le_abs_self _) h1

theorem OMA.solution : type_of% @OMA.S_mo_236505.main := by
  intro ε hε
  obtain ⟨δ, hδ0, hδ1, hkl⟩ := exists_delta ε hε
  have hq : 0 < δ * (1 - δ) := mul_pos hδ0 (by linarith)
  set M : ℝ := 2 + 1 / (ε * (δ * (1 - δ))) with hMdef
  have hMpos : 0 < 1 / (ε * (δ * (1 - δ))) := by positivity
  have hM : 1 < M := by rw [hMdef]; linarith
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨hX, hY⟩ := PP_memLp δ M hδ0 hδ1 hM0
  obtain ⟨hc, hv1, hv2⟩ := PP_stats δ M hδ0 hδ1 hM0
  refine ⟨PP δ M, ⟨PP_univ δ M hδ0 hδ1⟩, ?_, hX, hY, ?_, ?_⟩
  · unfold PP
    exact Measure.AbsolutelyContinuous.add_left_iff.2 ⟨
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left
        (ENNReal.ofReal (1 - δ))),
      ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left
        (ENNReal.ofReal δ))⟩
  · rw [hc, hv1, hv2]
    apply corr_gt _ _ hε
    have h1 : 1 / (ε * (δ * (1 - δ))) ≤ M := by rw [hMdef]; linarith
    have h2 : M ≤ M ^ 2 := by nlinarith
    have h1δ : 1 - δ ≠ 0 := by linarith
    have hδne : δ ≠ 0 := hδ0.ne'
    have hεne : ε ≠ 0 := hε.ne'
    calc 1 / ε = δ * (1 - δ) * (1 / (ε * (δ * (1 - δ)))) := by field_simp
      _ ≤ δ * (1 - δ) * M := by gcongr
      _ ≤ δ * (1 - δ) * M ^ 2 := by gcongr
  · rw [PP_kl δ M hδ0 hδ1 hM]
    exact hkl
