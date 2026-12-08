import OMAStatements.S_mo_203006

open OMA.S_mo_203006 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_203006.main := by
  intro n m hm hmn
  set E := EuclideanSpace ℝ (Fin n) with hE
  let L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => x (Fin.castLE hmn.le i))
      map_add' := by intro x y; ext i; rfl
      map_smul' := by intro c x; ext i; rfl }
  let ψ : E →L[ℝ] EuclideanSpace ℝ (Fin m) := LinearMap.toContinuousLinearMap L
  have hψ : ∀ x i, ψ x i = x (Fin.castLE hmn.le i) := fun x i => rfl
  have hball : volume (Metric.ball (0 : E) 1) ≠ 0 :=
    (Metric.isOpen_ball.measure_pos _ ⟨0, by simp⟩).ne'
  have hball' : volume (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hrest : ∀ s : Set E, volume s = 0 → volume.restrict (Metric.ball (0 : E) 1) s = 0 :=
    fun s hs => Measure.absolutelyContinuous_of_le Measure.restrict_le_self hs
  refine ⟨ProbabilityTheory.cond volume (Metric.ball (0 : E) 1),
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hball hball', ?_, ψ, ψ, -ψ, ψ.contDiff, ψ.contDiff,
    (-ψ).contDiff, ?_, ?_⟩
  · intro s hs
    simp [ProbabilityTheory.cond, hrest s hs]
  · have hpres : MeasureTheory.MeasurePreserving (Neg.neg : E → E)
        (volume.restrict (Metric.ball (0 : E) 1)) (volume.restrict (Metric.ball (0 : E) 1)) := by
      have h1 := (Measure.measurePreserving_neg (volume : Measure E)).restrict_preimage
        (Metric.isOpen_ball (x := (0 : E)) (ε := 1)).measurableSet
      have h2 : (Neg.neg : E → E) ⁻¹' Metric.ball 0 1 = Metric.ball 0 1 := by
        ext x; simp
      rwa [h2] at h1
    have hneg : (ProbabilityTheory.cond volume (Metric.ball (0 : E) 1)).map Neg.neg
        = ProbabilityTheory.cond volume (Metric.ball (0 : E) 1) := by
      unfold ProbabilityTheory.cond
      rw [Measure.map_smul, hpres.map_eq]
    have hfun : (-⇑ψ : E → EuclideanSpace ℝ (Fin m)) = ⇑ψ ∘ Neg.neg := by
      ext x i; simp
    rw [hfun, ← Measure.map_map ψ.continuous.measurable measurable_neg, hneg]
  · intro h
    have hT : MeasurableSet ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m))) :=
      (measurableSet_singleton _).compl
    have h0 : (⇑ψ + -⇑ψ : E → EuclideanSpace ℝ (Fin m)) = fun _ => 0 := by
      ext x i; simp
    have := congrArg (fun ν => ν ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m)))) h
    rw [Measure.map_apply ((ψ.continuous.add ψ.continuous).measurable) hT, h0,
      Measure.map_apply measurable_const hT] at this
    simp at this
    rw [ProbabilityTheory.cond_apply Metric.isOpen_ball.measurableSet] at this
    have hinv : (volume (Metric.ball (0 : E) 1))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hball'
    have hz : volume (Metric.ball (0 : E) 1 ∩ ((⇑ψ + ⇑ψ) ⁻¹' {0})ᶜ) = 0 := by
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hinv
      · exact h1
    have hopen : IsOpen (Metric.ball (0 : E) 1 ∩ ((⇑ψ + ⇑ψ) ⁻¹' {0})ᶜ) :=
      Metric.isOpen_ball.inter ((isClosed_singleton.preimage
        (ψ.continuous.add ψ.continuous)).isOpen_compl)
    let i0 : Fin m := ⟨0, hm⟩
    let x0 : E := PiLp.single 2 (Fin.castLE hmn.le i0) (1 / 2 : ℝ)
    have hx0 : x0 ∈ Metric.ball (0 : E) 1 ∩ ((⇑ψ + ⇑ψ) ⁻¹' {0})ᶜ := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff]
        simp only [x0]
        rw [PiLp.norm_single]
        norm_num
      · intro h0
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i0) h0
        simp [x0, hψ] at h1
    exact (hopen.measure_pos volume ⟨x0, hx0⟩).ne' hz
