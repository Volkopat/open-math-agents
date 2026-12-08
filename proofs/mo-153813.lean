import OMAStatements.S_mo_153813

open MeasureTheory Set
open scoped ENNReal NNReal

lemma mo153813_opt {n : ℕ} (p : (Fin n → ℝ) → ℝ≥0∞) (hp : Measurable p)
    (hint : ∫⁻ x, p x = 1) (t : ℝ≥0) (ht : 0 < t) (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (h : (volume.withDensity p) {x | (t : ℝ≥0∞) ≤ p x} ≤ (volume.withDensity p) A) :
    volume {x | (t : ℝ≥0∞) ≤ p x} ≤ volume A := by
  set S : Set (Fin n → ℝ) := {x | (t : ℝ≥0∞) ≤ p x} with hSdef
  have hS : MeasurableSet S := measurableSet_le measurable_const hp
  have hfin : (volume.withDensity p) Set.univ ≠ ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hint]
    exact ENNReal.one_ne_top
  have hPS : (volume.withDensity p) (S ∩ A) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (Set.subset_univ _))
  have h1 : (t : ℝ≥0∞) * volume (S \ A) ≤ (volume.withDensity p) (S \ A) := by
    rw [withDensity_apply _ (hS.diff hA)]
    calc (t : ℝ≥0∞) * volume (S \ A) = ∫⁻ _ in S \ A, (t : ℝ≥0∞) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ _ := setLIntegral_mono' (hS.diff hA) (fun x hx => hx.1)
  have h2 : (volume.withDensity p) (A \ S) ≤ (t : ℝ≥0∞) * volume (A \ S) := by
    rw [withDensity_apply _ (hA.diff hS)]
    calc _ ≤ ∫⁻ _ in A \ S, (t : ℝ≥0∞) ∂volume :=
          setLIntegral_mono' (hA.diff hS) (fun x hx => le_of_lt (not_le.1 hx.2))
      _ = _ := by rw [setLIntegral_const]
  have h3 : (volume.withDensity p) (S ∩ A) + (volume.withDensity p) (S \ A)
      ≤ (volume.withDensity p) (S ∩ A) + (volume.withDensity p) (A \ S) := by
    rw [measure_inter_add_sdiff S hA]
    calc (volume.withDensity p) S ≤ (volume.withDensity p) A := h
      _ = (volume.withDensity p) (A ∩ S) + (volume.withDensity p) (A \ S) :=
          (measure_inter_add_sdiff A hS).symm
      _ = _ := by rw [Set.inter_comm]
  have h4 : (volume.withDensity p) (S \ A) ≤ (volume.withDensity p) (A \ S) :=
    (ENNReal.add_le_add_iff_left hPS).1 h3
  have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht.ne'
  have h5 : volume (S \ A) ≤ volume (A \ S) := by
    have : (t : ℝ≥0∞) * volume (S \ A) ≤ (t : ℝ≥0∞) * volume (A \ S) :=
      h1.trans (h4.trans h2)
    exact (ENNReal.mul_le_mul_iff_right ht0 ENNReal.coe_ne_top).1 this
  calc volume S = volume (S ∩ A) + volume (S \ A) := (measure_inter_add_sdiff S hA).symm
    _ ≤ volume (A ∩ S) + volume (A \ S) := by
        rw [Set.inter_comm]; exact add_le_add le_rfl h5
    _ = volume A := measure_inter_add_sdiff A hS

lemma mo153813_cont (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Continuous (ProbabilityTheory.cdf ν) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [(ProbabilityTheory.monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim]
  have hr : Function.rightLim (ProbabilityTheory.cdf ν) a = ProbabilityTheory.cdf ν a :=
    ((ProbabilityTheory.monotone_cdf ν).continuousWithinAt_Ioi_iff_rightLim_eq.1
      (((ProbabilityTheory.cdf ν).right_continuous a).mono Set.Ioi_subset_Ici_self))
  have hl : Function.leftLim (ProbabilityTheory.cdf ν) a = ProbabilityTheory.cdf ν a := by
    have h0 : (ProbabilityTheory.cdf ν).measure {a} = 0 := by
      rw [ProbabilityTheory.measure_cdf]; exact measure_singleton a
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h0
    exact le_antisymm ((ProbabilityTheory.monotone_cdf ν).leftLim_le le_rfl) (by linarith)
  rw [hl, hr]

lemma mo153813_ivt (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] (α : ℝ)
    (h0 : 0 < α) (h1 : α < 1) (hz : ν (Iic 0) = 0) :
    ∃ s : ℝ, 0 < s ∧ ν (Ici s) = ENNReal.ofReal (1 - α) := by
  obtain ⟨a, ha⟩ := ((ProbabilityTheory.tendsto_cdf_atBot ν).eventually
    (gt_mem_nhds h0)).exists
  obtain ⟨b, hb⟩ := ((ProbabilityTheory.tendsto_cdf_atTop ν).eventually
    (lt_mem_nhds h1)).exists
  have hab : a ≤ b := by
    by_contra hcon
    have := ProbabilityTheory.monotone_cdf ν (le_of_lt (not_le.1 hcon))
    linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc hab (mo153813_cont ν).continuousOn
    ⟨le_of_lt ha, le_of_lt hb⟩
  have hIic : ν (Iic s) = ENNReal.ofReal α := by
    rw [← ProbabilityTheory.ofReal_cdf, hs]
  refine ⟨s, ?_, ?_⟩
  · by_contra hcon
    have h00 : ν (Iic s) ≤ ν (Iic 0) := measure_mono (Iic_subset_Iic.2 (not_lt.1 hcon))
    rw [hz, hIic] at h00
    have := ENNReal.ofReal_eq_zero.1 (nonpos_iff_eq_zero.1 h00)
    linarith
  · have hIio : ν (Iio s) = ENNReal.ofReal α := by
      rw [← hIic]; exact Iio_ae_eq_Iic.measure_eq
    rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hIio,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h0.le]

theorem OMA.solution : type_of% @OMA.S_mo_153813.main := by
  intro n p hp hint hlevel α h0 h1
  have hpt : ∀ᵐ x, p x < ⊤ := ae_lt_top hp (by rw [hint]; exact ENNReal.one_ne_top)
  have hPuniv : (volume.withDensity p) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hint]
  have : IsProbabilityMeasure (volume.withDensity p) := ⟨hPuniv⟩
  have hq : Measurable (fun x => (p x).toReal) := hp.ennreal_toReal
  have : IsProbabilityMeasure ((volume.withDensity p).map (fun x => (p x).toReal)) :=
    Measure.isProbabilityMeasure_map hq.aemeasurable
  -- the null set N
  have hZ0 : (volume.withDensity p) {x | p x = 0} = 0 := by
    have hm : MeasurableSet {x | p x = 0} := measurableSet_eq_fun hp measurable_const
    rw [withDensity_apply _ hm]
    rw [setLIntegral_congr_fun hm (g := fun _ => (0 : ℝ≥0∞)) (fun x hx => hx)]
    simp
  have hvt : volume {x | p x = ⊤} = 0 := by
    have := ae_iff.1 hpt
    simpa [lt_top_iff_ne_top] using this
  have hZt : (volume.withDensity p) {x | p x = ⊤} = 0 :=
    withDensity_absolutelyContinuous volume p hvt
  have hN : (volume.withDensity p) ({x | p x = 0} ∪ {x | p x = ⊤}) = 0 :=
    measure_union_null hZ0 hZt
  have hkey : ∀ x, x ∉ ({x | p x = 0} ∪ {x | p x = ⊤}) →
      0 < (p x).toReal ∧ p x = ENNReal.ofReal (p x).toReal := by
    intro x hx
    rw [Set.mem_union, not_or] at hx
    refine ⟨ENNReal.toReal_pos hx.1 hx.2, ?_⟩
    rw [ENNReal.ofReal_toReal hx.2]
  have hnull : ∀ a : ℝ, (volume.withDensity p) ((fun x => (p x).toReal) ⁻¹' {a}) = 0 := by
    intro a
    by_cases ha : 0 < a
    · apply measure_mono_null (t := ({x | p x = 0} ∪ {x | p x = ⊤}) ∪
        {x | p x = ((a.toNNReal : ℝ≥0) : ℝ≥0∞)})
      · intro x hx
        by_cases hxN : x ∈ ({x | p x = 0} ∪ {x | p x = ⊤})
        · exact Or.inl hxN
        · right
          have := (hkey x hxN).2
          have hx' : (p x).toReal = a := hx
          rw [hx'] at this
          exact this
      · exact measure_union_null hN
          (withDensity_absolutelyContinuous volume p (hlevel _ (Real.toNNReal_pos.2 ha)))
    · apply measure_mono_null (t := ({x | p x = 0} ∪ {x | p x = ⊤})) _ hN
      intro x hx
      by_contra hxN
      have h1 := (hkey x hxN).1
      have hx' : (p x).toReal = a := hx
      linarith
  have : NullSingletonClass ((volume.withDensity p).map (fun x => (p x).toReal)) :=
    ⟨fun a => by
      rw [Measure.map_apply hq (measurableSet_singleton a)]
      exact hnull a⟩
  have hz : ((volume.withDensity p).map (fun x => (p x).toReal)) (Set.Iic 0) = 0 := by
    rw [Measure.map_apply hq measurableSet_Iic]
    apply measure_mono_null _ hN
    intro x hx
    by_contra hxN
    have h1 := (hkey x hxN).1
    have hx' : (p x).toReal ≤ 0 := hx
    linarith
  obtain ⟨s, hs0, hs⟩ := mo153813_ivt _ α h0 h1 hz
  rw [Measure.map_apply hq measurableSet_Ici] at hs
  have hsub1 : (fun x => (p x).toReal) ⁻¹' Set.Ici s ⊆ {x | ENNReal.ofReal s ≤ p x} := by
    intro x hx
    have hx' : s ≤ (p x).toReal := hx
    by_cases hxt : p x = ⊤
    · simp [hxt]
    · exact (ENNReal.ofReal_le_iff_le_toReal hxt).2 hx'
  have hsub2 : {x | ENNReal.ofReal s ≤ p x} ⊆
      (fun x => (p x).toReal) ⁻¹' Set.Ici s ∪ {x | p x = ⊤} := by
    intro x hx
    by_cases hxt : p x = ⊤
    · exact Or.inr hxt
    · left
      exact (ENNReal.ofReal_le_iff_le_toReal hxt).1 hx
  have hmeas : (volume.withDensity p) {x | ENNReal.ofReal s ≤ p x}
      = ENNReal.ofReal (1 - α) := by
    rw [← hs]
    apply le_antisymm
    · calc _ ≤ (volume.withDensity p) ((fun x => (p x).toReal) ⁻¹' Set.Ici s ∪ {x | p x = ⊤}) :=
            measure_mono hsub2
        _ ≤ _ := (measure_union_le _ _).trans (by rw [hZt, add_zero])
    · exact measure_mono hsub1
  refine ⟨s.toNNReal, Real.toNNReal_pos.2 hs0, hmeas, ?_⟩
  intro A hA hAP
  apply mo153813_opt p hp hint s.toNNReal (Real.toNNReal_pos.2 hs0) A hA
  exact hmeas.trans_le hAP
