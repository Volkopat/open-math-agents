import OMAStatements.S_mo_214610

open OMA.S_mo_214610 MeasureTheory Set

lemma slice_pos (s θ L : ℝ) (h1 : 1 / 8 ≤ θ) (h2 : θ ≤ 7 / 8) (hL : 1 ≤ L) :
    0 < volume {t : ℝ | 0 ≤ t ∧ t < L ∧ θ - 1 / 8 < Int.fract (t + s) ∧
      Int.fract (t + s) < θ + 1 / 8} := by
  set x : ℝ := Int.fract (θ - s) with hx
  have hx0 : 0 ≤ x := Int.fract_nonneg _
  have hx1 : x < 1 := Int.fract_lt_one _
  have hsub : Ioo (max 0 (x - 1 / 8)) (min 1 (x + 1 / 8)) ⊆
      {t : ℝ | 0 ≤ t ∧ t < L ∧ θ - 1 / 8 < Int.fract (t + s) ∧
        Int.fract (t + s) < θ + 1 / 8} := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := ht
    rw [max_lt_iff] at ht1
    rw [lt_min_iff] at ht2
    have hfr : Int.fract (t + s) = θ + (t - x) := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [ht1.2], by linarith [ht2.2], -⌊θ - s⌋, ?_⟩
      have : x = θ - s - ⌊θ - s⌋ := by rw [hx, Int.fract]
      push_cast
      rw [this]; ring
    refine ⟨ht1.1.le, by linarith [ht2.1], ?_, ?_⟩ <;> rw [hfr] <;> linarith [ht1.2, ht2.2]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo]
  apply ENNReal.ofReal_pos.2
  rw [sub_pos, max_lt_iff, lt_min_iff, lt_min_iff]
  refine ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩

lemma ne_zero_of_slices {k : ℕ} (μ : Measure (ℕ → Fin k)) [IsProbabilityMeasure μ]
    (F : Set ((ℕ → Fin k) × ℝ)) (hF : MeasurableSet F)
    (h : ∀ a, 0 < volume (Prod.mk a ⁻¹' F)) : μ.prod volume F ≠ 0 := by
  intro h0
  rw [Measure.measure_prod_null hF] at h0
  obtain ⟨a, ha⟩ := h0.exists
  exact (h a).ne' ha

lemma not_preergodic {k : ℕ} (μ : Measure (ℕ → Fin k)) [IsProbabilityMeasure μ]
    (f : (ℕ → Fin k) → ℝ) (hf : Measurable f) (h1 : ∀ a, 1 ≤ f a)
    (g : (ℕ → Fin k) → ℤ) (u : (ℕ → Fin k) → ℝ) (hu : Measurable u)
    (hc : ∀ a, f a = g a + u (shiftMap a) - u a) :
    ¬ PreErgodic (timeOne f) (suspMeasure μ f) := by
  intro hpe
  set E : Set ((ℕ → Fin k) × ℝ) := {p | Int.fract (p.2 + u p.1) < 1 / 2} with hE
  have hEm : MeasurableSet E :=
    measurableSet_lt (measurable_fract.comp (measurable_snd.add (hu.comp measurable_fst)))
      measurable_const
  have hSm : MeasurableSet (suspSet f) :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hf.comp measurable_fst))
  have hinv : timeOne f ⁻¹' E = E := by
    ext p
    simp only [mem_preimage, hE, mem_ofPred_eq, timeOne]
    split_ifs with hlt
    · simp only [add_assoc]
      rw [add_comm 1 (u p.1), ← add_assoc, Int.fract_add_one]
    · simp only
      have : p.2 + 1 - f p.1 + u (shiftMap p.1) = (p.2 + u p.1) + ((1 - g p.1 : ℤ) : ℝ) := by
        rw [hc p.1]; push_cast; ring
      rw [this, Int.fract_add_intCast]
  have h := hpe.measure_self_or_compl_eq_zero hEm hinv
  have hSE : suspMeasure μ f E = μ.prod volume (E ∩ suspSet f) := by
    unfold suspMeasure; rw [Measure.restrict_apply hEm]
  have hSEc : suspMeasure μ f Eᶜ = μ.prod volume (Eᶜ ∩ suspSet f) := by
    unfold suspMeasure; rw [Measure.restrict_apply hEm.compl]
  rcases h with h | h
  · rw [hSE] at h
    refine ne_zero_of_slices μ (E ∩ suspSet f) (hEm.inter hSm) (fun a => ?_) h
    refine lt_of_lt_of_le (slice_pos (u a) (1 / 4) (f a) (by norm_num) (by norm_num) (h1 a))
      (measure_mono ?_)
    intro t ht
    obtain ⟨ha, hb, hc1, hd⟩ := ht
    refine ⟨?_, ha, hb⟩
    show Int.fract (t + u a) < 1 / 2
    linarith
  · rw [hSEc] at h
    refine ne_zero_of_slices μ (Eᶜ ∩ suspSet f) (hEm.compl.inter hSm) (fun a => ?_) h
    refine lt_of_lt_of_le (slice_pos (u a) (3 / 4) (f a) (by norm_num) (by norm_num) (h1 a))
      (measure_mono ?_)
    intro t ht
    obtain ⟨ha, hb, hc1, hd⟩ := ht
    refine ⟨?_, ha, hb⟩
    show ¬ Int.fract (t + u a) < 1 / 2
    intro hlt
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_214610.main := by
  refine ⟨fun k μ hμ f hf h1 g u hu hc => ?_, fun μ hμ => ?_⟩
  · have := hμ
    exact not_preergodic μ f hf h1 g u hu hc
  · have := hμ
    have hm : Measurable fun a : ℕ → Fin 2 => 1 + ((a 0 : ℕ) : ℝ) :=
      measurable_const.add (((measurable_from_top (f := fun x : Fin 2 => ((x : ℕ) : ℝ))).comp (measurable_pi_apply 0)))
    refine ⟨?_, ?_⟩
    · rintro ⟨c, u, hcu⟩
      have e0 := hcu (fun _ => 0)
      have e1 := hcu (fun _ => 1)
      have s0 : shiftMap (fun _ : ℕ => (0 : Fin 2)) = fun _ => 0 := rfl
      have s1 : shiftMap (fun _ : ℕ => (1 : Fin 2)) = fun _ => 1 := rfl
      rw [s0] at e0
      rw [s1] at e1
      simp at e0 e1
      linarith
    · refine not_preergodic μ _ hm (fun a => ?_) (fun a => 1 + ((a 0 : ℕ) : ℤ)) (fun _ => 0)
        measurable_const (fun a => ?_)
      · have : (0 : ℝ) ≤ ((a 0 : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · push_cast; ring
