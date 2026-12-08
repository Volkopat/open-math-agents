import OMAStatements.S_mo_184818

open OMA.S_mo_184818 MeasureTheory

lemma gconv (a b x μ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ m : ℝ, Real.exp (-(x - m) ^ 2 / (2 * a)) * Real.exp (-(m - μ) ^ 2 / (2 * b)) =
      Real.sqrt (2 * Real.pi * (a * b / (a + b))) * Real.exp (-(x - μ) ^ 2 / (2 * (a + b))) := by
  have hab : 0 < a + b := by linarith
  have key : ∀ m : ℝ, Real.exp (-(x - m) ^ 2 / (2 * a)) * Real.exp (-(m - μ) ^ 2 / (2 * b)) =
      Real.exp (-(x - μ) ^ 2 / (2 * (a + b))) *
        Real.exp (-((a + b) / (2 * (a * b))) * (m - (b * x + a * μ) / (a + b)) ^ 2) := by
    intro m
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [key]
  rw [MeasureTheory.integral_const_mul]
  have h2 : ∫ m : ℝ, Real.exp (-((a + b) / (2 * (a * b))) * (m - (b * x + a * μ) / (a + b)) ^ 2) =
      Real.sqrt (Real.pi / ((a + b) / (2 * (a * b)))) := by
    rw [MeasureTheory.integral_sub_right_eq_self
      (fun m : ℝ => Real.exp (-((a + b) / (2 * (a * b))) * m ^ 2)) ((b * x + a * μ) / (a + b))]
    exact integral_gaussian _
  rw [h2, mul_comm]
  congr 2
  field_simp

open ProbabilityTheory NNReal

lemma gint_iff (μ : ℝ) (V : ℝ≥0) (hV : V ≠ 0) (g : ℝ → ℝ) :
    Integrable g (gaussianReal μ V) ↔ Integrable (fun x => gaussianPDFReal μ V x * g x) := by
  rw [gaussianReal_of_var_ne_zero μ hV,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF μ V)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul]

lemma gint_eq (μ : ℝ) (V : ℝ≥0) (hV : V ≠ 0) (g : ℝ → ℝ) :
    ∫ x, gaussianPDFReal μ V x * g x = ∫ x, g x ∂(gaussianReal μ V) := by
  rw [integral_gaussianReal_eq_integral_smul hV]
  simp only [smul_eq_mul]

lemma gm_int0 (μ : ℝ) (V : ℝ≥0) (hV : V ≠ 0) :
    Integrable (fun x : ℝ => gaussianPDFReal μ V x * 1) := by
  rw [← gint_iff μ V hV (fun _ => 1)]
  exact integrable_const _

lemma gm_int1 (μ : ℝ) (V : ℝ≥0) (hV : V ≠ 0) :
    Integrable (fun x : ℝ => gaussianPDFReal μ V x * x) := by
  rw [← gint_iff μ V hV (fun x => x)]
  exact memLp_one_iff_integrable.1 (memLp_id_gaussianReal' (μ := μ) (v := V) 1 (by simp))

lemma gm_int2 (μ : ℝ) (V : ℝ≥0) (hV : V ≠ 0) :
    Integrable (fun x : ℝ => gaussianPDFReal μ V x * x ^ 2) := by
  rw [← gint_iff μ V hV (fun x => x ^ 2)]
  exact (memLp_id_gaussianReal' (μ := μ) (v := V) 2 (by simp)).integrable_sq

lemma gm_val0 (μ : ℝ) (V : ℝ≥0) (hV : V ≠ 0) :
    ∫ x : ℝ, gaussianPDFReal μ V x * 1 = 1 := by
  simp [integral_gaussianPDFReal_eq_one μ hV]

lemma gm_val1 (μ : ℝ) (V : ℝ≥0) (hV : V ≠ 0) :
    ∫ x : ℝ, gaussianPDFReal μ V x * x = μ := by
  rw [gint_eq μ V hV (fun x => x)]
  exact integral_id_gaussianReal

lemma gm_val2 (μ : ℝ) (V : ℝ≥0) (hV : V ≠ 0) :
    ∫ x : ℝ, gaussianPDFReal μ V x * x ^ 2 = μ ^ 2 + V := by
  rw [gint_eq μ V hV (fun x => x ^ 2)]
  have h := variance_eq_sub (μ := gaussianReal μ V) (X := fun x : ℝ => x)
    (memLp_id_gaussianReal' (μ := μ) (v := V) 2 (by simp))
  rw [variance_fun_id_gaussianReal] at h
  simp only [Pi.pow_apply] at h
  have h2 : ∫ x : ℝ, x ∂(gaussianReal μ V) = μ := integral_id_gaussianReal
  rw [h2] at h
  have h3 : (∫ x : ℝ, x ^ 2 ∂(gaussianReal μ V)) = (V : ℝ) + μ ^ 2 := by linarith
  rw [h3]; ring

lemma pdf_eq (m t x : ℝ) :
    gaussianPDFReal m (t ^ 2).toNNReal x =
      (1 / (|t| * Real.sqrt (2 * Real.pi))) * Real.exp (-(x - m) ^ 2 / (2 * t ^ 2)) := by
  unfold gaussianPDFReal
  rw [Real.coe_toNNReal _ (sq_nonneg t), Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  field_simp

noncomputable def K (μ σ sμ sσ x : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / (|p.2| * Real.sqrt (2 * Real.pi))) * (1 / (sμ * Real.sqrt (2 * Real.pi))) *
      (1 / (sσ * Real.sqrt (2 * Real.pi))) *
      Real.exp (-(x - p.1) ^ 2 / (2 * p.2 ^ 2)) * Real.exp (-(p.1 - μ) ^ 2 / (2 * sμ ^ 2)) *
      Real.exp (-(p.2 - σ) ^ 2 / (2 * sσ ^ 2))

noncomputable def K' (μ σ sμ sσ x : ℝ) (p : ℝ × ℝ) : ℝ :=
  gaussianPDFReal p.1 (p.2 ^ 2).toNNReal x * gaussianPDFReal μ (sμ ^ 2).toNNReal p.1 *
    gaussianPDFReal σ (sσ ^ 2).toNNReal p.2

lemma K_eq (μ σ sμ sσ x : ℝ) (hμ : 0 < sμ) (hσ : 0 < sσ) (p : ℝ × ℝ) :
    K μ σ sμ sσ x p = K' μ σ sμ sσ x p := by
  unfold K K'
  rw [pdf_eq, pdf_eq, pdf_eq, abs_of_pos hμ, abs_of_pos hσ]
  ring

lemma mix_eq (μ σ sμ sσ x : ℝ) (hμ : 0 < sμ) (hσ : 0 < sσ) :
    mixPDF μ σ sμ sσ x = ∫ p : ℝ × ℝ, K' μ σ sμ sσ x p := by
  unfold mixPDF
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  exact K_eq μ σ sμ sσ x hμ hσ p

noncomputable def G' (μ σ sμ sσ : ℝ) (s x : ℝ) : ℝ :=
  gaussianPDFReal σ (sσ ^ 2).toNNReal s * gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x

lemma inner_eq (μ σ sμ sσ x s : ℝ) (hμ : 0 < sμ) (hs : s ≠ 0) :
    ∫ m : ℝ, K' μ σ sμ sσ x (m, s) = G' μ σ sμ sσ s x := by
  have ha : 0 < s ^ 2 := by positivity
  have hb : 0 < sμ ^ 2 := by positivity
  have hc : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h1 : ∀ m : ℝ, K' μ σ sμ sσ x (m, s) =
      ((1 / (|s| * Real.sqrt (2 * Real.pi))) * (1 / (sμ * Real.sqrt (2 * Real.pi))) *
        gaussianPDFReal σ (sσ ^ 2).toNNReal s) *
      (Real.exp (-(x - m) ^ 2 / (2 * s ^ 2)) * Real.exp (-(m - μ) ^ 2 / (2 * sμ ^ 2))) := by
    intro m
    unfold K'
    simp only
    rw [pdf_eq, pdf_eq, abs_of_pos hμ]
    ring
  simp_rw [h1]
  rw [MeasureTheory.integral_const_mul, gconv (s ^ 2) (sμ ^ 2) x μ ha hb]
  unfold G'
  unfold gaussianPDFReal
  have hsum : 0 < s ^ 2 + sμ ^ 2 := by positivity
  rw [Real.coe_toNNReal _ hsum.le]
  have hprod : Real.sqrt (2 * Real.pi * (s ^ 2 * sμ ^ 2 / (s ^ 2 + sμ ^ 2))) *
      Real.sqrt (2 * Real.pi * (s ^ 2 + sμ ^ 2)) = 2 * Real.pi * |s| * sμ := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 2 * Real.pi * (s ^ 2 * sμ ^ 2 / (s ^ 2 + sμ ^ 2)) * (2 * Real.pi * (s ^ 2 + sμ ^ 2)) =
        (2 * Real.pi * |s| * sμ) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  have hpos : 0 < Real.sqrt (2 * Real.pi * (s ^ 2 + sμ ^ 2)) := by positivity
  have hsabs : 0 < |s| := abs_pos.2 hs
  have hcc : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi := by
    rw [Real.mul_self_sqrt (by positivity)]
  have key : (1 / (|s| * Real.sqrt (2 * Real.pi))) * (1 / (sμ * Real.sqrt (2 * Real.pi))) *
      Real.sqrt (2 * Real.pi * (s ^ 2 * sμ ^ 2 / (s ^ 2 + sμ ^ 2))) =
      (Real.sqrt (2 * Real.pi * (s ^ 2 + sμ ^ 2)))⁻¹ := by
    generalize Real.sqrt (2 * Real.pi * (s ^ 2 * sμ ^ 2 / (s ^ 2 + sμ ^ 2))) = S1 at hprod ⊢
    generalize Real.sqrt (2 * Real.pi * (s ^ 2 + sμ ^ 2)) = S2 at hprod hpos ⊢
    generalize Real.sqrt (2 * Real.pi) = c at hcc hc ⊢
    field_simp
    linear_combination hprod - (|s| * sμ) * hcc
  rw [← key]
  ring

lemma gkey (a b x μ m : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.exp (-(x - m) ^ 2 / (2 * a)) * Real.exp (-(m - μ) ^ 2 / (2 * b)) =
      Real.exp (-(x - μ) ^ 2 / (2 * (a + b))) *
        Real.exp (-((a + b) / (2 * (a * b))) * (m - (b * x + a * μ) / (a + b)) ^ 2) := by
  have hab : 0 < a + b := by linarith
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

lemma gint_m (a b x μ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun m : ℝ => Real.exp (-(x - m) ^ 2 / (2 * a)) * Real.exp (-(m - μ) ^ 2 / (2 * b))) := by
  have hab : 0 < a + b := by linarith
  have hB : 0 < (a + b) / (2 * (a * b)) := by positivity
  simp_rw [gkey a b x μ _ ha hb]
  exact (((integrable_exp_neg_mul_sq hB).comp_sub_right ((b * x + a * μ) / (a + b))).const_mul _)

lemma K'_int_m (μ σ sμ sσ x s : ℝ) (hμ : 0 < sμ) (hs : s ≠ 0) :
    Integrable (fun m : ℝ => K' μ σ sμ sσ x (m, s)) := by
  have ha : 0 < s ^ 2 := by positivity
  have hb : 0 < sμ ^ 2 := by positivity
  have h1 : ∀ m : ℝ, K' μ σ sμ sσ x (m, s) =
      ((1 / (|s| * Real.sqrt (2 * Real.pi))) * (1 / (sμ * Real.sqrt (2 * Real.pi))) *
        gaussianPDFReal σ (sσ ^ 2).toNNReal s) *
      (Real.exp (-(x - m) ^ 2 / (2 * s ^ 2)) * Real.exp (-(m - μ) ^ 2 / (2 * sμ ^ 2))) := by
    intro m
    unfold K'
    simp only
    rw [pdf_eq, pdf_eq, abs_of_pos hμ]
    ring
  simp_rw [h1]
  exact (gint_m _ _ x μ ha hb).const_mul _

lemma K'_nonneg (μ σ sμ sσ x : ℝ) (p : ℝ × ℝ) : 0 ≤ K' μ σ sμ sσ x p := by
  unfold K'
  have := gaussianPDFReal_nonneg p.1 (p.2 ^ 2).toNNReal x
  have := gaussianPDFReal_nonneg μ (sμ ^ 2).toNNReal p.1
  have := gaussianPDFReal_nonneg σ (sσ ^ 2).toNNReal p.2
  positivity

lemma K'_meas (μ σ sμ sσ x : ℝ) : Measurable (fun p : ℝ × ℝ => K' μ σ sμ sσ x p) := by
  unfold K'
  have h := measurable_uncurry_gaussianPDFReal
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · exact h.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => (p.1, (p.2 ^ 2).toNNReal, x)))
  · exact h.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => (μ, (sμ ^ 2).toNNReal, p.1)))
  · exact h.comp (by fun_prop : Measurable (fun p : ℝ × ℝ => (σ, (sσ ^ 2).toNNReal, p.2)))

lemma G'_nonneg (μ σ sμ sσ s x : ℝ) : 0 ≤ G' μ σ sμ sσ s x := by
  unfold G'
  have := gaussianPDFReal_nonneg σ (sσ ^ 2).toNNReal s
  have := gaussianPDFReal_nonneg μ (s ^ 2 + sμ ^ 2).toNNReal x
  positivity

lemma G'_meas (μ σ sμ sσ : ℝ) :
    Measurable (fun q : ℝ × ℝ => G' μ σ sμ sσ q.2 q.1) := by
  unfold G'
  have h := measurable_uncurry_gaussianPDFReal
  refine Measurable.mul ?_ ?_
  · exact h.comp (by fun_prop : Measurable (fun q : ℝ × ℝ => (σ, (sσ ^ 2).toNNReal, q.2)))
  · exact h.comp (by fun_prop :
      Measurable (fun q : ℝ × ℝ => (μ, (q.2 ^ 2 + sμ ^ 2).toNNReal, q.1)))

lemma pdf_le (μ x : ℝ) (V : ℝ≥0) :
    gaussianPDFReal μ V x ≤ (Real.sqrt (2 * Real.pi * V))⁻¹ := by
  unfold gaussianPDFReal
  have h : Real.exp (-(x - μ) ^ 2 / (2 * V)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (x - μ) ^ 2 / (2 * (V : ℝ)) := by positivity
    have e : -(x - μ) ^ 2 / (2 * (V : ℝ)) = -((x - μ) ^ 2 / (2 * (V : ℝ))) := by ring
    linarith
  have h0 : 0 ≤ (Real.sqrt (2 * Real.pi * V))⁻¹ := by positivity
  calc (Real.sqrt (2 * Real.pi * V))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * V))
      ≤ (Real.sqrt (2 * Real.pi * V))⁻¹ * 1 := mul_le_mul_of_nonneg_left h h0
    _ = _ := mul_one _

lemma G'_le (μ σ sμ sσ s x : ℝ) (hμ : 0 < sμ) :
    G' μ σ sμ sσ s x ≤
      gaussianPDFReal σ (sσ ^ 2).toNNReal s * (Real.sqrt (2 * Real.pi * sμ ^ 2))⁻¹ := by
  unfold G'
  have h1 := pdf_le μ x (s ^ 2 + sμ ^ 2).toNNReal
  have hsum : 0 < s ^ 2 + sμ ^ 2 := by positivity
  rw [Real.coe_toNNReal _ hsum.le] at h1
  have h2 : (Real.sqrt (2 * Real.pi * (s ^ 2 + sμ ^ 2)))⁻¹ ≤ (Real.sqrt (2 * Real.pi * sμ ^ 2))⁻¹ := by
    apply inv_anti₀ (by positivity)
    apply Real.sqrt_le_sqrt
    have : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith [Real.pi_pos]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (gaussianPDFReal_nonneg _ _ _)

lemma K'_int (μ σ sμ sσ x : ℝ) (hμ : 0 < sμ) :
    Integrable (fun p : ℝ × ℝ => K' μ σ sμ sσ x p) (volume.prod volume) := by
  rw [integrable_prod_iff' (K'_meas μ σ sμ sσ x).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with s hs
    exact K'_int_m μ σ sμ sσ x s hμ hs
  · have hint : Integrable (fun s : ℝ => gaussianPDFReal σ (sσ ^ 2).toNNReal s *
        (Real.sqrt (2 * Real.pi * sμ ^ 2))⁻¹) :=
      (integrable_gaussianPDFReal σ _).mul_const _
    refine hint.mono' ?_ ?_
    · exact (((K'_meas μ σ sμ sσ x).stronglyMeasurable.norm).integral_prod_left'
        (μ := (volume : Measure ℝ))).aestronglyMeasurable
    · filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with s hs
      have : ∫ m : ℝ, ‖K' μ σ sμ sσ x (m, s)‖ = G' μ σ sμ sσ s x := by
        rw [← inner_eq μ σ sμ sσ x s hμ hs]
        refine integral_congr_ae (ae_of_all _ fun m => ?_)
        simp only
        rw [Real.norm_eq_abs, abs_of_nonneg (K'_nonneg μ σ sμ sσ x (m, s))]
      rw [this, Real.norm_eq_abs, abs_of_nonneg (G'_nonneg μ σ sμ sσ s x)]
      exact G'_le μ σ sμ sσ s x hμ

lemma mix_eq' (μ σ sμ sσ x : ℝ) (hμ : 0 < sμ) (hσ : 0 < sσ) :
    mixPDF μ σ sμ sσ x = ∫ s : ℝ, G' μ σ sμ sσ s x := by
  rw [mix_eq μ σ sμ sσ x hμ hσ]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_symm _ (K'_int μ σ sμ sσ x hμ)]
  refine integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with s hs
  exact inner_eq μ σ sμ sσ x s hμ hs

lemma gm_intk (μ : ℝ) (V : ℝ≥0) (hV : V ≠ 0) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun x : ℝ => gaussianPDFReal μ V x * x ^ k) := by
  interval_cases k
  · simpa using gm_int0 μ V hV
  · simpa using gm_int1 μ V hV
  · exact gm_int2 μ V hV

lemma G'_mul (μ σ sμ sσ s x : ℝ) (k : ℕ) :
    x ^ k * G' μ σ sμ sσ s x =
      gaussianPDFReal σ (sσ ^ 2).toNNReal s *
        (gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x * x ^ k) := by
  unfold G'
  ring

lemma sumne (s sμ : ℝ) (hμ : 0 < sμ) : (s ^ 2 + sμ ^ 2).toNNReal ≠ 0 := by
  have : 0 < s ^ 2 + sμ ^ 2 := by positivity
  simpa using this

lemma H_int (μ σ sμ sσ : ℝ) (hμ : 0 < sμ) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun q : ℝ × ℝ => q.1 ^ k * G' μ σ sμ sσ q.2 q.1) (volume.prod volume) := by
  have hmeas : Measurable (fun q : ℝ × ℝ => q.1 ^ k * G' μ σ sμ sσ q.2 q.1) :=
    (measurable_fst.pow_const k).mul (G'_meas μ σ sμ sσ)
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun s => ?_, ?_⟩
  · simp_rw [G'_mul μ σ sμ sσ s _ k]
    exact (gm_intk μ _ (sumne s sμ hμ) k hk).const_mul _
  · have hg : Integrable (fun s : ℝ => (1 + μ ^ 2 + sμ ^ 2) * gaussianPDFReal σ (sσ ^ 2).toNNReal s +
        gaussianPDFReal σ (sσ ^ 2).toNNReal s * s ^ 2) := by
      refine Integrable.add ((integrable_gaussianPDFReal σ _).const_mul _) ?_
      by_cases h : (sσ ^ 2).toNNReal = 0
      · simp [gaussianPDFReal, h]
      · exact gm_int2 σ _ h
    refine hg.mono' ?_ ?_
    · exact (hmeas.stronglyMeasurable.norm.integral_prod_left').aestronglyMeasurable
    · refine ae_of_all _ fun s => ?_
      have hV := sumne s sμ hμ
      have hsum : 0 < s ^ 2 + sμ ^ 2 := by positivity
      have hP := gaussianPDFReal_nonneg σ (sσ ^ 2).toNNReal s
      have hI : Integrable (fun x : ℝ => ‖x ^ k * G' μ σ sμ sσ s x‖) := by
        simp_rw [G'_mul μ σ sμ sσ s _ k]
        exact ((gm_intk μ _ hV k hk).const_mul _).norm
      have hJ : Integrable (fun x : ℝ => gaussianPDFReal σ (sσ ^ 2).toNNReal s *
          (gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x * 1 +
            gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x * x ^ 2)) :=
        ((gm_int0 μ _ hV).add (gm_int2 μ _ hV)).const_mul _
      have hle : ∫ x : ℝ, ‖x ^ k * G' μ σ sμ sσ s x‖ ≤
          ∫ x : ℝ, gaussianPDFReal σ (sσ ^ 2).toNNReal s *
          (gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x * 1 +
            gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x * x ^ 2) := by
        refine integral_mono hI hJ fun x => ?_
        simp only
        have habs : |x ^ k| ≤ 1 + x ^ 2 := by
          interval_cases k
          · simp; nlinarith [sq_nonneg x]
          · simp; nlinarith [sq_abs x, abs_nonneg x, sq_nonneg (|x| - 1 / 2)]
          · rw [abs_of_nonneg (sq_nonneg x)]; linarith
        have hpd := gaussianPDFReal_nonneg μ (s ^ 2 + sμ ^ 2).toNNReal x
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G'_nonneg μ σ sμ sσ s x)]
        unfold G'
        calc |x ^ k| * (gaussianPDFReal σ (sσ ^ 2).toNNReal s *
              gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x)
            ≤ (1 + x ^ 2) * (gaussianPDFReal σ (sσ ^ 2).toNNReal s *
              gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x) :=
              mul_le_mul_of_nonneg_right habs (mul_nonneg hP hpd)
          _ = _ := by ring
      have hval : ∫ x : ℝ, gaussianPDFReal σ (sσ ^ 2).toNNReal s *
          (gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x * 1 +
            gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x * x ^ 2) =
          (1 + μ ^ 2 + sμ ^ 2) * gaussianPDFReal σ (sσ ^ 2).toNNReal s +
            gaussianPDFReal σ (sσ ^ 2).toNNReal s * s ^ 2 := by
        rw [integral_const_mul, integral_add (gm_int0 μ _ hV) (gm_int2 μ _ hV),
          gm_val0 μ _ hV, gm_val2 μ _ hV, Real.coe_toNNReal _ hsum.le]
        ring
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
      exact hle.trans hval.le

lemma mom_int (μ σ sμ sσ : ℝ) (hμ : 0 < sμ) (hσ : 0 < sσ) (k : ℕ) (hk : k ≤ 2) :
    Integrable (fun x : ℝ => x ^ k * mixPDF μ σ sμ sσ x) := by
  have h := (H_int μ σ sμ sσ hμ k hk).integral_prod_left
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [mix_eq' μ σ sμ sσ x hμ hσ, integral_const_mul]

lemma mom_val (μ σ sμ sσ : ℝ) (hμ : 0 < sμ) (hσ : 0 < sσ) (k : ℕ) (hk : k ≤ 2) :
    ∫ x : ℝ, x ^ k * mixPDF μ σ sμ sσ x =
      ∫ s : ℝ, gaussianPDFReal σ (sσ ^ 2).toNNReal s *
        ∫ x : ℝ, gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x * x ^ k := by
  have h1 : ∀ x : ℝ, x ^ k * mixPDF μ σ sμ sσ x = ∫ s : ℝ, x ^ k * G' μ σ sμ sσ s x := by
    intro x
    rw [mix_eq' μ σ sμ sσ x hμ hσ, integral_const_mul]
  simp_rw [h1]
  rw [integral_integral_swap (f := fun (x s : ℝ) => x ^ k * G' μ σ sμ sσ s x)
    (H_int μ σ sμ sσ hμ k hk)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only
  simp_rw [G'_mul μ σ sμ sσ s _ k]
  rw [integral_const_mul]

theorem OMA.solution : type_of% @OMA.S_mo_184818.main := by
  intro μ σ sμ sσ hμ hσ
  have hne : (sσ ^ 2).toNNReal ≠ 0 := by
    have : 0 < sσ ^ 2 := by positivity
    exact (Real.toNNReal_pos.2 this).ne'
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mix_eq' μ σ sμ sσ x hμ hσ]
    exact integral_nonneg fun s => G'_nonneg μ σ sμ sσ s x
  · simpa using mom_int μ σ sμ sσ hμ hσ 0 (by norm_num)
  · have h := mom_val μ σ sμ sσ hμ hσ 0 (by norm_num)
    simp only [pow_zero, one_mul, mul_one] at h
    rw [h]
    have : ∀ s : ℝ, ∫ x : ℝ, gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x = 1 := by
      intro s
      exact integral_gaussianPDFReal_eq_one μ (sumne s sμ hμ)
    simp_rw [this, mul_one]
    exact integral_gaussianPDFReal_eq_one σ hne
  · simpa using mom_int μ σ sμ sσ hμ hσ 1 (by norm_num)
  · have h := mom_val μ σ sμ sσ hμ hσ 1 (by norm_num)
    simp only [pow_one] at h
    rw [h]
    have : ∀ s : ℝ, ∫ x : ℝ, gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x * x = μ := by
      intro s
      exact gm_val1 μ _ (sumne s sμ hμ)
    simp_rw [this]
    rw [integral_mul_const, integral_gaussianPDFReal_eq_one σ hne, one_mul]
  · exact mom_int μ σ sμ sσ hμ hσ 2 (by norm_num)
  · have h := mom_val μ σ sμ sσ hμ hσ 2 (by norm_num)
    rw [h]
    have : ∀ s : ℝ, ∫ x : ℝ, gaussianPDFReal μ (s ^ 2 + sμ ^ 2).toNNReal x * x ^ 2 =
        μ ^ 2 + s ^ 2 + sμ ^ 2 := by
      intro s
      have hsum : 0 < s ^ 2 + sμ ^ 2 := by positivity
      rw [gm_val2 μ _ (sumne s sμ hμ), Real.coe_toNNReal _ hsum.le]
      ring
    simp_rw [this]
    have e : ∀ s : ℝ, gaussianPDFReal σ (sσ ^ 2).toNNReal s * (μ ^ 2 + s ^ 2 + sμ ^ 2) =
        (μ ^ 2 + sμ ^ 2) * gaussianPDFReal σ (sσ ^ 2).toNNReal s +
          gaussianPDFReal σ (sσ ^ 2).toNNReal s * s ^ 2 := by
      intro s; ring
    simp_rw [e]
    rw [integral_add ((integrable_gaussianPDFReal σ _).const_mul _) (gm_int2 σ _ hne),
      integral_const_mul, integral_gaussianPDFReal_eq_one σ hne, gm_val2 σ _ hne,
      Real.coe_toNNReal _ (sq_nonneg sσ)]
    ring
