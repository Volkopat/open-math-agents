import OMAStatements.S_mo_495734

open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_495734.main := by
  intro Ω E mΩ _ _ _ μ _ ℱ X hX hM s t hst
  have hXs : Measurable (X s) := (hX s).mono (ℱ.le s) le_rfl
  have hXt : Measurable (X t) := (hX t).mono (ℱ.le t) le_rfl
  refine ⟨condDistrib (X t) (X s) μ, inferInstance, ?_⟩
  intro f hf hb
  obtain ⟨C, hC⟩ := hb
  have hint : Integrable (fun ω => f (X t ω)) μ := by
    refine Integrable.of_bound (hf.comp hXt).aestronglyMeasurable C ?_
    exact Filter.Eventually.of_forall fun ω => by simpa using hC (X t ω)
  have h2 := condExp_ae_eq_integral_condDistrib hXs hXt.aemeasurable hf.stronglyMeasurable hint
  exact (hM s t hst f hf ⟨C, hC⟩).trans h2
