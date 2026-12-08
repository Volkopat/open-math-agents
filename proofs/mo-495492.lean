import OMAStatements.S_mo_495492

open OMA.S_mo_495492 MeasureTheory ProbabilityTheory Matrix

lemma lint_inv_top : ∫⁻ x in Set.Ioc (0:ℝ) 1, ENNReal.ofReal x⁻¹ = ⊤ := by
  by_contra h
  have hint : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioc (0:ℝ) 1) volume := by
    rw [IntegrableOn]
    refine (lintegral_ofReal_ne_top_iff_integrable ?_ ?_).1 h
    · exact (measurable_inv.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact inv_nonneg.2 hx.1.le
  have h2 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint
  have := intervalIntegrable_inv_iff.1 h2
  simp at this

lemma gauss_ge : ∃ κ : ℝ, 0 < κ ∧
    ENNReal.ofReal κ • volume.restrict (Set.Icc (-1:ℝ) 1) ≤ gaussianReal 0 1 := by
  refine ⟨gaussianPDFReal 0 1 1, gaussianPDFReal_pos 0 1 1 one_ne_zero, ?_⟩
  rw [Measure.le_iff]
  intro s hs
  rw [gaussianReal_apply 0 one_ne_zero s]
  simp only [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
  rw [← setLIntegral_const]
  calc ∫⁻ _ in s ∩ Set.Icc (-1:ℝ) 1, ENNReal.ofReal (gaussianPDFReal 0 1 1)
      ≤ ∫⁻ x in s ∩ Set.Icc (-1:ℝ) 1, gaussianPDF 0 1 x := by
        apply setLIntegral_mono' (hs.inter measurableSet_Icc)
        intro x hx
        rw [gaussianPDF_def]
        apply ENNReal.ofReal_le_ofReal
        have hx1 : x ^ 2 ≤ 1 := by nlinarith [hx.2.1, hx.2.2]
        rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.2
        have := div_le_div_of_nonneg_right (neg_le_neg hx1) (show (0:ℝ) ≤ 2 by norm_num)
        simpa using this
    _ ≤ ∫⁻ x in s, gaussianPDF 0 1 x := lintegral_mono_set Set.inter_subset_left

lemma inner_ge (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ENNReal.ofReal x⁻¹ ≤ ∫⁻ y in Set.Icc (-1:ℝ) 1, ENNReal.ofReal ((x ^ 2 + y ^ 2)⁻¹) := by
  calc ENNReal.ofReal x⁻¹ = ∫⁻ _y in Set.Icc (-x) x, ENNReal.ofReal ((2 * x ^ 2)⁻¹) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ ∫⁻ y in Set.Icc (-x) x, ENNReal.ofReal ((x ^ 2 + y ^ 2)⁻¹) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        apply inv_anti₀ (by positivity)
        nlinarith [hy.1, hy.2]
    _ ≤ ∫⁻ y in Set.Icc (-1:ℝ) 1, ENNReal.ofReal ((x ^ 2 + y ^ 2)⁻¹) := by
        apply lintegral_mono_set
        intro y hy
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma leb_top : ∫⁻ x in Set.Icc (-1:ℝ) 1, ∫⁻ y in Set.Icc (-1:ℝ) 1,
    ENNReal.ofReal ((x ^ 2 + y ^ 2)⁻¹) = ⊤ := by
  rw [eq_top_iff, ← lint_inv_top]
  calc ∫⁻ x in Set.Ioc (0:ℝ) 1, ENNReal.ofReal x⁻¹
      ≤ ∫⁻ x in Set.Ioc (0:ℝ) 1, ∫⁻ y in Set.Icc (-1:ℝ) 1, ENNReal.ofReal ((x ^ 2 + y ^ 2)⁻¹) := by
        apply setLIntegral_mono' measurableSet_Ioc
        intro x hx
        exact inner_ge x hx.1 hx.2
    _ ≤ _ := by
        apply lintegral_mono_set
        intro x hx
        exact ⟨by linarith [hx.1], hx.2⟩

lemma gauss_top : ∫⁻ g : Fin 2 → ℝ, ENNReal.ofReal (((g 0) ^ 2 + (g 1) ^ 2)⁻¹)
    ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1) = ⊤ := by
  obtain ⟨κ, hκ, hle⟩ := gauss_ge
  set H : ℝ × ℝ → ENNReal := fun p => ENNReal.ofReal ((p.1 ^ 2 + p.2 ^ 2)⁻¹) with hH
  have hHm : Measurable H := by fun_prop
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)
  have h1 : ∫⁻ g : Fin 2 → ℝ, ENNReal.ofReal (((g 0) ^ 2 + (g 1) ^ 2)⁻¹)
      ∂(Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
      = ∫⁻ p, H p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [← hmp.lintegral_comp hHm]
    rfl
  rw [h1, eq_top_iff]
  set μ : Measure ℝ := ENNReal.ofReal κ • volume.restrict (Set.Icc (-1:ℝ) 1) with hμ
  calc (⊤ : ENNReal) = ∫⁻ p, H p ∂(μ.prod μ) := by
        rw [lintegral_prod _ hHm.aemeasurable]
        simp only [hμ, lintegral_smul_measure, smul_eq_mul]
        rw [lintegral_const_mul _ (hHm.lintegral_prod_right')]
        have h2 : ∫⁻ x in Set.Icc (-1:ℝ) 1, ∫⁻ y in Set.Icc (-1:ℝ) 1, H (x, y) = ⊤ := leb_top
        rw [h2]
        have h3 : ENNReal.ofReal κ ≠ 0 := by simpa using hκ
        simp [h3]
    _ ≤ ∫⁻ p, H p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        lintegral_mono' (Measure.prod_mono hle hle) le_rfl

lemma mval_eq (S : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) (hN : 0 < x ⬝ᵥ x) :
    Mval S x = (x ⬝ᵥ (S *ᵥ x)) ^ 2 / (x ⬝ᵥ x) ^ 3 := by
  have hr : Real.sqrt (x ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hN.le
  have hr0 : Real.sqrt (x ⬝ᵥ x) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  simp only [Mval, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  generalize x ⬝ᵥ S *ᵥ x = q
  generalize Real.sqrt (x ⬝ᵥ x) = r at hr hr0 ⊢
  rw [← hr]
  field_simp

lemma M_ge (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : Fin 2 → ℝ, c * ((g 0) ^ 2 + (g 1) ^ 2)⁻¹ ≤ Mval S (S *ᵥ g) := by
  have hsym : S 1 0 = S 0 1 := by
    have := hS.isHermitian.apply 1 0
    exact (by simpa using this : S 0 1 = S 1 0).symm
  have h00 : 0 < S 0 0 := by
    have := hS.dotProduct_mulVec_pos (x := ![1, 0]) (by simp)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have h11 : 0 < S 1 1 := by
    have := hS.dotProduct_mulVec_pos (x := ![0, 1]) (by simp)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hdet : 0 < S 0 0 * S 1 1 - S 0 1 ^ 2 := by
    have := hS.det_pos
    rw [Matrix.det_fin_two, hsym] at this
    nlinarith
  set a := S 0 0 with ha
  set b := S 0 1 with hb
  set c := S 1 1 with hc
  set d := a * c - b ^ 2 with hd
  have ht : 0 < a + c := by linarith
  have hL : 0 < a ^ 2 + 2 * b ^ 2 + c ^ 2 := by positivity
  refine ⟨d ^ 2 / ((a + c) ^ 2 * (a ^ 2 + 2 * b ^ 2 + c ^ 2)), by positivity, ?_⟩
  intro g
  by_cases hg : g = 0
  · subst hg
    simp [Mval]
  have hG : 0 < (g 0) ^ 2 + (g 1) ^ 2 := by
    by_contra h
    apply hg
    have h0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    have h1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
    ext i
    fin_cases i <;> simp [h0, h1]
  have hpos := hS.dotProduct_mulVec_pos hg
  set y0 := a * g 0 + b * g 1 with hy0
  set y1 := b * g 0 + c * g 1 with hy1
  have hxe : (S *ᵥ g) = ![y0, y1] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsym, hy0, hy1, ha, hb, hc]
  have hpos' : 0 < g 0 * y0 + g 1 * y1 := by
    have := hpos
    simp only [hxe] at this
    simpa [dotProduct, Fin.sum_univ_two] using this
  have hN : 0 < y0 ^ 2 + y1 ^ 2 := by
    by_contra h
    have e0 : y0 = 0 := by nlinarith [sq_nonneg y0, sq_nonneg y1]
    have e1 : y1 = 0 := by nlinarith [sq_nonneg y0, sq_nonneg y1]
    rw [e0, e1] at hpos'
    simp at hpos'
  rw [hxe]
  have hN' : 0 < (![y0, y1] : Fin 2 → ℝ) ⬝ᵥ ![y0, y1] := by
    simpa [dotProduct, Fin.sum_univ_two, sq] using hN
  rw [mval_eq S _ hN']
  have hq : (![y0, y1] : Fin 2 → ℝ) ⬝ᵥ (S *ᵥ ![y0, y1])
      = a * y0 ^ 2 + 2 * b * y0 * y1 + c * y1 ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsym, ha, hb, hc]
    ring
  have hNN : (![y0, y1] : Fin 2 → ℝ) ⬝ᵥ ![y0, y1] = y0 ^ 2 + y1 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_two, sq]
  rw [hq, hNN]
  generalize hq' : a * y0 ^ 2 + 2 * b * y0 * y1 + c * y1 ^ 2 = q at *
  generalize hN2 : y0 ^ 2 + y1 ^ 2 = N at *
  generalize hG2 : g 0 ^ 2 + g 1 ^ 2 = G at *
  have h1 : d * N ≤ q * (a + c) := by
    have : q * (a + c) - d * N = (a * y0 + b * y1) ^ 2 + (b * y0 + c * y1) ^ 2 := by
      rw [← hq', ← hN2, hd]; ring
    nlinarith [sq_nonneg (a * y0 + b * y1), sq_nonneg (b * y0 + c * y1)]
  have h2 : N ≤ (a ^ 2 + 2 * b ^ 2 + c ^ 2) * G := by
    rw [← hN2, ← hG2, hy0, hy1]
    nlinarith [sq_nonneg (a * g 1 - b * g 0), sq_nonneg (b * g 1 - c * g 0)]
  have hd0 : 0 ≤ d := hdet.le
  have A : (d * N) ^ 2 ≤ (q * (a + c)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [show d ^ 2 / ((a + c) ^ 2 * (a ^ 2 + 2 * b ^ 2 + c ^ 2)) * G⁻¹
      = d ^ 2 / ((a + c) ^ 2 * (a ^ 2 + 2 * b ^ 2 + c ^ 2) * G) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc d ^ 2 * N ^ 3 = (d * N) ^ 2 * N := by ring
    _ ≤ (q * (a + c)) ^ 2 * N := by gcongr
    _ ≤ (q * (a + c)) ^ 2 * ((a ^ 2 + 2 * b ^ 2 + c ^ 2) * G) := by gcongr
    _ = q ^ 2 * ((a + c) ^ 2 * (a ^ 2 + 2 * b ^ 2 + c ^ 2) * G) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_495492.main := by
  intro S hS
  obtain ⟨c, hc, hle⟩ := M_ge S hS
  rw [eq_top_iff, ← ENNReal.mul_top (show ENNReal.ofReal c ≠ 0 by simpa using hc), ← gauss_top,
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_mono
  intro g
  beta_reduce
  rw [← ENNReal.ofReal_mul hc.le]
  exact ENNReal.ofReal_le_ofReal (hle g)
