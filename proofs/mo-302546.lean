import OMAStatements.S_mo_302546

open OMA.S_mo_302546 MeasureTheory

lemma cos_sq_int : ∫ y in Set.Ioo (0:ℝ) 1, Real.cos (2 * Real.pi * y) ^ 2 = 1 / 2 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun x : ℝ => Real.cos x ^ 2) (c := 2 * Real.pi) (by positivity)
  rw [h, integral_cos_sq]
  have : Real.sin (2 * Real.pi) = 0 := Real.sin_two_pi
  simp [this]
  field_simp

lemma ftc_line (u : ℝ × ℝ → ℝ × ℝ) (hu : ContDiff ℝ 1 u)
    (hs : tsupport u ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) (y : ℝ) :
    ∫ x in Set.Ioo (0:ℝ) 1, (fderiv ℝ u (x, y) (1, 0)).1 = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (u (t, y)).1) ((fderiv ℝ u (x, y) (1, 0)).1) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    have h2 : HasFDerivAt u (fderiv ℝ u (x, y)) (x, y) :=
      ((hu.differentiable one_ne_zero) (x, y)).hasFDerivAt
    have h3 := h2.comp_hasDerivAt x h1
    have h4 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp_hasDerivAt x h3
    exact h4
  have hc : Continuous fun x : ℝ => (fderiv ℝ u (x, y) (1, 0)).1 := by
    have : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
    fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  have h0 : u (0, y) = 0 := by
    by_contra h
    have := hs (subset_tsupport _ (Function.mem_support.mpr h))
    simp at this
  have h1 : u (1, y) = 0 := by
    by_contra h
    have := hs (subset_tsupport _ (Function.mem_support.mpr h))
    simp at this
  simp [h0, h1]

theorem OMA.solution : type_of% @OMA.S_mo_302546.main := by
  intro q hq u hu hc hs
  set S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 with hS
  set μ : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict S with hμ
  have hμprod : μ = ((volume : Measure ℝ).restrict (Set.Ioo 0 1)).prod
      ((volume : Measure ℝ).restrict (Set.Ioo 0 1)) := by
    rw [hμ, hS, Measure.volume_eq_prod, Measure.prod_restrict]
  have : IsProbabilityMeasure μ := by
    constructor
    rw [hμprod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp
  set g : ℝ × ℝ → ℝ := fun x => (fderiv ℝ u x (1, 0)).1 - Real.cos (2 * Real.pi * x.2) with hg
  have hgc : Continuous g := by
    have : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
    simp only [hg]
    fun_prop
  have hgi : Integrable g μ := by
    have hK : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have := hgc.continuousOn.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ))) hK
    exact (this.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
  set h : ℝ × ℝ → ℝ := fun x => Real.cos (2 * Real.pi * x.2) with hh
  have hhc : Continuous h := by simp only [hh]; fun_prop
  have hDi : Integrable (fun x : ℝ × ℝ => (fderiv ℝ u x (1, 0)).1 * h x) μ := by
    have : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
    have hcc : Continuous (fun x : ℝ × ℝ => (fderiv ℝ u x (1, 0)).1 * h x) := by
      simp only [hh]; fun_prop
    have hK : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have := hcc.continuousOn.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ))) hK
    exact (this.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
  have hhi : Integrable (fun x : ℝ × ℝ => h x * h x) μ := by
    have hcc : Continuous (fun x : ℝ × ℝ => h x * h x) := hhc.mul hhc
    have hK : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have := hcc.continuousOn.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ))) hK
    exact (this.mono_set (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self))
  have hA : ∫ x, (fderiv ℝ u x (1, 0)).1 * h x ∂μ = 0 := by
    have hDi' : Integrable (fun x : ℝ × ℝ => (fderiv ℝ u x (1, 0)).1 * h x)
        (((volume : Measure ℝ).restrict (Set.Ioo 0 1)).prod
          ((volume : Measure ℝ).restrict (Set.Ioo 0 1))) := by rw [← hμprod]; exact hDi
    rw [hμprod, integral_prod_symm _ hDi']
    have : ∀ y : ℝ, ∫ x, (fderiv ℝ u (x, y) (1, 0)).1 * h (x, y) ∂((volume : Measure ℝ).restrict (Set.Ioo 0 1)) = 0 := by
      intro y
      simp only [hh]
      rw [integral_mul_const, ftc_line u hu hs y, zero_mul]
    simp [this]
  have hB : ∫ x, h x * h x ∂μ = 1 / 2 := by
    have hhi' : Integrable (fun x : ℝ × ℝ => h x * h x)
        (((volume : Measure ℝ).restrict (Set.Ioo 0 1)).prod
          ((volume : Measure ℝ).restrict (Set.Ioo 0 1))) := by rw [← hμprod]; exact hhi
    rw [hμprod, integral_prod_symm _ hhi']
    simp only [hh]
    have : ∀ y : ℝ, ∫ x, Real.cos (2 * Real.pi * y) * Real.cos (2 * Real.pi * y) ∂((volume : Measure ℝ).restrict (Set.Ioo 0 1)) = Real.cos (2 * Real.pi * y) ^ 2 := by
      intro y
      simp [sq]
    simp only [this]
    exact cos_sq_int
  have hC : ∫ x, g x * h x ∂μ = - (1 / 2) := by
    have : (fun x => g x * h x) = fun x => (fderiv ℝ u x (1, 0)).1 * h x - h x * h x := by
      funext x; simp only [hg, hh]; ring
    rw [this, integral_sub hDi hhi, hA, hB]; ring
  have hD : 1 / 2 ≤ ∫ x, ‖g x‖ ∂μ := by
    have h1 : |∫ x, g x * h x ∂μ| ≤ ∫ x, ‖g x‖ ∂μ := by
      have := norm_integral_le_of_norm_le (μ := μ) (f := fun x => g x * h x)
        (g := fun x => ‖g x‖) hgi.norm (Filter.Eventually.of_forall (fun x => by
          rw [norm_mul]
          have : ‖h x‖ ≤ 1 := by simp only [hh]; rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
          calc ‖g x‖ * ‖h x‖ ≤ ‖g x‖ * 1 := by gcongr
            _ = ‖g x‖ := mul_one _))
      simpa [Real.norm_eq_abs] using this
    rw [hC] at h1
    have : |-(1/2 : ℝ)| = 1/2 := by norm_num
    linarith
  have hmeas : AEStronglyMeasurable g μ := hgc.aestronglyMeasurable
  calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (∫ x, ‖g x‖ ∂μ) := ENNReal.ofReal_le_ofReal hD
    _ = ∫⁻ x, ‖g x‖ₑ ∂μ := ofReal_integral_norm_eq_lintegral_enorm hgi
    _ = eLpNorm g 1 μ := (eLpNorm_one_eq_lintegral_enorm).symm
    _ ≤ eLpNorm g q μ := eLpNorm_le_eLpNorm_of_exponent_le hq hmeas
