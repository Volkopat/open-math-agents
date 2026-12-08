import OMAStatements.S_mo_161039

open OMA.S_mo_161039 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_161039.main := by
  intro n hn m σ hσ S hS
  set p : EuclideanSpace ℝ (Fin n) → ENNReal := fun x =>
    ENNReal.ofReal ((2 * Real.pi * σ) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / (2 * σ))) with hp
  have hpm : Measurable p := by
    simp only [hp]
    fun_prop
  set A : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x ≠ 0 ∧ ∃ u ∈ S, (u : EuclideanSpace ℝ (Fin n)) = ‖x‖⁻¹ • x} with hA
  have hSm : MeasurableSet ((↑) '' S : Set (EuclideanSpace ℝ (Fin n))) :=
    MeasurableSet.subtype_image Metric.isClosed_sphere.measurableSet hS
  have hAeq : A = {0}ᶜ ∩ (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖⁻¹ • x) ⁻¹'
      ((↑) '' S : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    simp only [hA, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_preimage,
      mem_image]
  have hAm : MeasurableSet A := by
    rw [hAeq]
    exact (measurableSet_singleton _).compl.inter (hSm.preimage (by fun_prop))
  have hmp := (volume : Measure (EuclideanSpace ℝ (Fin n))).measurePreserving_homeomorphUnitSphereProd
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  rw [hfr] at hmp
  set G : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × Ioi (0 : ℝ) → ENNReal :=
    fun q => (S ×ˢ (univ : Set (Ioi (0 : ℝ)))).indicator
      (fun q => p ((q.2 : ℝ) • (q.1 : EuclideanSpace ℝ (Fin n)))) q with hG
  have hGm : Measurable G := by
    refine Measurable.indicator ?_ (hS.prod MeasurableSet.univ)
    exact hpm.comp (by fun_prop)
  have hGΦ : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      G (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) x) = A.indicator p x := by
    intro x
    have hx : (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := x.2
    have hmem : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) x) ∈
        S ×ˢ (univ : Set (Ioi (0 : ℝ))) ↔ (x : EuclideanSpace ℝ (Fin n)) ∈ A := by
      simp only [mem_prod, mem_univ, and_true, hA, mem_ofPred_eq]
      constructor
      · intro h
        exact ⟨hx, _, h, by simp⟩
      · rintro ⟨_, u, hu, h2⟩
        have : u = (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) x).1 :=
          Subtype.ext (by simpa using h2)
        rw [← this]
        exact hu
    simp only [hG, indicator]
    by_cases h : (x : EuclideanSpace ℝ (Fin n)) ∈ A
    · rw [if_pos (hmem.2 h), if_pos h]
      simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
    · rw [if_neg (fun h' => h (hmem.1 h')), if_neg h]
  have key : (volume.withDensity p) A = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
      G (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin n)) x)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).comap (↑)) := by
    have : NeZero n := ⟨hn.ne'⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
    rw [withDensity_apply _ hAm, ← lintegral_indicator hAm]
    have h1 := lintegral_subtype_comap (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin n))).compl (A.indicator p)
    rw [restrict_compl_singleton] at h1
    rw [← h1]
    exact lintegral_congr (fun x => (hGΦ x).symm)
  rw [key, hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _) G,
    lintegral_prod G hGm.aemeasurable]
  have step1 : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∫⁻ y : Ioi (0 : ℝ), G (u, y) ∂(Measure.volumeIoiPow (n - 1)) =
        S.indicator (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
          ∫⁻ y : Ioi (0 : ℝ), p ((y : ℝ) • (u : EuclideanSpace ℝ (Fin n)))
            ∂(Measure.volumeIoiPow (n - 1))) u := by
    intro u
    by_cases hu : u ∈ S
    · simp [hG, indicator, hu]
    · simp [hG, indicator, hu]
  simp_rw [step1]
  rw [lintegral_indicator hS]
  refine setLIntegral_congr_fun hS (fun u _ => ?_)
  have hinn : ∫⁻ y : Ioi (0 : ℝ), p ((y : ℝ) • (u : EuclideanSpace ℝ (Fin n)))
      ∂(Measure.volumeIoiPow (n - 1)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (n - 1)) * p (r • (u : EuclideanSpace ℝ (Fin n))) := by
    rw [Measure.volumeIoiPow]
    refine (lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (g := fun y : Ioi (0 : ℝ) => p ((y : ℝ) • (u : EuclideanSpace ℝ (Fin n))))
      (hpm.comp (by fun_prop))).trans ?_
    exact lintegral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * p (r • (u : EuclideanSpace ℝ (Fin n))))
  rw [hinn, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  have hr0 : 0 < r := hr
  have hu1 : ‖(u : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin n)) - m‖ ^ 2 =
      r ^ 2 - 2 * r * inner ℝ m (u : EuclideanSpace ℝ (Fin n)) + ‖m‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_comm, hu1,
      Real.norm_of_nonneg hr0.le]
    ring
  simp only [hp]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hnorm]
  congr 1
  have : -(r ^ 2 - 2 * r * inner ℝ m (u : EuclideanSpace ℝ (Fin n)) + ‖m‖ ^ 2) / (2 * σ) =
      -‖m‖ ^ 2 / (2 * σ) + -(r ^ 2 - 2 * r * inner ℝ m (u : EuclideanSpace ℝ (Fin n))) / (2 * σ) := by
    ring
  rw [this, Real.exp_add]
  ring
