import OMAStatements.S_mo_160648

open OMA.S_mo_160648 MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_160648.main := by
  intro α p hp0 hp1 μ hμ hid hstat
  set g : ℝ → ℝ := fun x => cdf (gaussianReal 0 1) (α * x) with hgdef
  have hg : Measurable g := (cdf (gaussianReal 0 1)).mono.measurable.comp (measurable_const.mul measurable_id)
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ hgb)
  have hFm : Measurable (fun x : ℝ => x - g x) := measurable_id.sub hg
  have hFm' : Measurable (fun x : ℝ => x - g x + 1) := (measurable_id.sub hg).add measurable_const
  have hF : Integrable (fun x : ℝ => x - g x) μ := hid.sub hgi
  have hF' : Integrable (fun x : ℝ => x - g x + 1) μ := hF.add (integrable_const 1)
  have h1 : Integrable (fun x : ℝ => x) (μ.map (fun x : ℝ => x - g x)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hFm.aemeasurable).2 hF
  have h2 : Integrable (fun x : ℝ => x) (μ.map (fun x : ℝ => x - g x + 1)) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hFm'.aemeasurable).2 hF'
  have key := congrArg (fun ν : Measure ℝ => ∫ x, x ∂ν) hstat
  rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_map (f := fun y : ℝ => y) hFm.aemeasurable measurable_id.aestronglyMeasurable,
    integral_map (f := fun y : ℝ => y) hFm'.aemeasurable measurable_id.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0] at key
  have e1 : ∫ x, (x - g x) ∂μ = ∫ x, x ∂μ - ∫ x, g x ∂μ := integral_sub hid hgi
  have e2 : ∫ x, (x - g x + 1) ∂μ = ∫ x, (x - g x) ∂μ + 1 := by
    rw [integral_add hF (integrable_const 1)]
    simp
  rw [e2, e1, smul_eq_mul, smul_eq_mul] at key
  nlinarith
