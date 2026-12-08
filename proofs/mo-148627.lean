import OMAStatements.S_mo_148627

open OMA.S_mo_148627 MeasureTheory ENNReal

lemma mo148627_real_int (a b : ℝ) (h : a < b) :
    ∫ x in Set.Icc a b, |x - (a + b) / 2| = (b - a) ^ 2 / 4 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.le,
    ← intervalIntegral.integral_add_adjacent_intervals (b := (a + b) / 2)
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  have h1 : ∫ x in a..(a + b) / 2, |x - (a + b) / 2| = ∫ x in a..(a + b) / 2, ((a + b) / 2 - x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp only
    rw [abs_of_nonpos (by linarith [hx.2])]
    ring
  have h2 : ∫ x in (a + b) / 2..b, |x - (a + b) / 2| = ∫ x in (a + b) / 2..b, (x - (a + b) / 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    simp only
    rw [abs_of_nonneg (by linarith [hx.1])]
  rw [h1, h2, intervalIntegral.integral_sub (by simp) (by simp),
    intervalIntegral.integral_sub (by simp) (by simp)]
  simp
  ring

lemma mo148627_phi (a b : ℝ) (h : a < b) :
    ∫⁻ x in Set.Icc a b, ENNReal.ofReal |x - (a + b) / 2| = ENNReal.ofReal ((b - a) ^ 2 / 4) := by
  rw [← mo148627_real_int a b h, ofReal_integral_eq_lintegral_ofReal]
  · exact (by fun_prop : Continuous fun x : ℝ => |x - (a + b) / 2|).integrableOn_Icc
  · exact Filter.Eventually.of_forall (fun x => abs_nonneg _)

lemma mo148627_psi (a b : ℝ) (h : a < b) :
    ∫⁻ x in Set.Icc a b, ENNReal.ofReal ((b - a) / 2 - |x - (a + b) / 2|)
      = ENNReal.ofReal ((b - a) ^ 2 / 4) := by
  have hc : Continuous fun x : ℝ => |x - (a + b) / 2| := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_sub (by simp) (hc.integrableOn_Icc), mo148627_real_int a b h]
    simp [max_eq_left (sub_nonneg.2 h.le)]
    ring
  · exact (continuous_const.sub hc).integrableOn_Icc
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall ?_)
    intro x hx
    simp only [Pi.zero_apply]
    have : |x - (a + b) / 2| ≤ (b - a) / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    linarith

lemma mo148627_half : ENNReal.ofReal (2⁻¹ : ℝ) = 2⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

lemma mo148627_c1 (a b : ℝ) (h : a < b) :
    ENNReal.ofReal (b - a)⁻¹ * ENNReal.ofReal (b - a) = 1 := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (sub_nonneg.2 h.le)),
    inv_mul_cancel₀ (sub_ne_zero.2 h.ne'), ENNReal.ofReal_one]

lemma mo148627_c2 (a b : ℝ) (h : a < b) :
    ENNReal.ofReal (b - a)⁻¹ * ENNReal.ofReal ((b - a) / 2) = 2⁻¹ := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (sub_nonneg.2 h.le)), ← mo148627_half]
  congr 1
  have : b - a ≠ 0 := sub_ne_zero.2 h.ne'
  field_simp

lemma mo148627_c3 (a b : ℝ) (h : a < b) :
    ENNReal.ofReal (b - a)⁻¹ * ENNReal.ofReal ((b - a) ^ 2 / 4) = ENNReal.ofReal ((b - a) / 4) := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (sub_nonneg.2 h.le))]
  congr 1
  have : b - a ≠ 0 := sub_ne_zero.2 h.ne'
  field_simp

lemma mo148627_lower (a b : ℝ) (h : a < b) (π : Measure (ℝ × ℝ))
    (h1 : π.map Prod.fst = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b))
    (h2 : π.map Prod.snd = ENNReal.ofReal (b - a)⁻¹ • (volume.restrict (Set.Icc a b))) :
    ENNReal.ofReal ((b - a) / 4) ≤ ∫⁻ p, edist p.1 p.2 ∂π := by
  have hφ : Measurable fun x : ℝ => ENNReal.ofReal |x - (a + b) / 2| := by fun_prop
  have key : ∀ p : ℝ × ℝ, ENNReal.ofReal |p.1 - (a + b) / 2|
      ≤ ENNReal.ofReal |p.2 - (a + b) / 2| + edist p.1 p.2 := by
    intro p
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have := abs_sub_abs_le_abs_sub (p.1 - (a + b) / 2) (p.2 - (a + b) / 2)
    have e : p.1 - (a + b) / 2 - (p.2 - (a + b) / 2) = p.1 - p.2 := by ring
    rw [e] at this
    have h4 := le_abs_self (|p.1 - (a + b) / 2| - |p.2 - (a + b) / 2|)
    linarith
  have e1 : ∫⁻ p, ENNReal.ofReal |p.1 - (a + b) / 2| ∂π = ENNReal.ofReal ((b - a) / 2) := by
    rw [← lintegral_map hφ measurable_fst, h1, lintegral_smul_measure, lintegral_add_measure,
      lintegral_dirac' _ hφ, lintegral_dirac' _ hφ]
    have ha : |a - (a + b) / 2| = (b - a) / 2 := by
      rw [abs_of_nonpos (by linarith)]; ring
    have hb : |b - (a + b) / 2| = (b - a) / 2 := by
      rw [abs_of_nonneg (by linarith)]; ring
    rw [ha, hb, ← two_mul, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have e2 : ∫⁻ p, ENNReal.ofReal |p.2 - (a + b) / 2| ∂π = ENNReal.ofReal ((b - a) / 4) := by
    rw [← lintegral_map hφ measurable_snd, h2, lintegral_smul_measure, mo148627_phi a b h,
      smul_eq_mul, mo148627_c3 a b h]
  have e3 : ∫⁻ p, ENNReal.ofReal |p.1 - (a + b) / 2| ∂π
      ≤ ∫⁻ p, ENNReal.ofReal |p.2 - (a + b) / 2| ∂π + ∫⁻ p, edist p.1 p.2 ∂π := by
    rw [← lintegral_add_left (by fun_prop)]
    exact lintegral_mono key
  rw [e1, e2] at e3
  have e4 : ENNReal.ofReal ((b - a) / 2) = ENNReal.ofReal ((b - a) / 4) + ENNReal.ofReal ((b - a) / 4) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  rw [e4] at e3
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 e3

lemma mo148627_upper (a b : ℝ) (h : a < b) :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
      π.map Prod.fst = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b) ∧
      π.map Prod.snd = ENNReal.ofReal (b - a)⁻¹ • (volume.restrict (Set.Icc a b)) ∧
      ∫⁻ p, edist p.1 p.2 ∂π ≤ ENNReal.ofReal ((b - a) / 4) := by
  set m : ℝ := (a + b) / 2 with hm
  set ν : Measure ℝ := ENNReal.ofReal (b - a)⁻¹ • (volume.restrict (Set.Icc a b)) with hν
  set g : ℝ → ℝ := fun y => if y ≤ m then a else b with hg_def
  have hg : Measurable g := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hgm : Measurable fun y : ℝ => (g y, y) := hg.prodMk measurable_id
  have hνp : IsProbabilityMeasure ν := by
    constructor
    rw [hν, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, smul_eq_mul, mo148627_c1 a b h]
  have hlam : ∀ y, y ∈ Set.Icc a b → edist (g y) y = ENNReal.ofReal ((b - a) / 2 - |y - m|) := by
    intro y hy
    rw [edist_dist, Real.dist_eq]
    congr 1
    by_cases hy' : y ≤ m
    · simp only [hg_def, if_pos hy']
      rw [abs_of_nonpos (by linarith [hy.1]), abs_of_nonpos (by linarith)]
      rw [hm]; ring
    · simp only [hg_def, if_neg hy']
      push Not at hy'
      rw [abs_of_nonneg (by linarith [hy.2]), abs_of_nonneg (by linarith)]
      rw [hm]; ring
  have vL : volume (Set.Icc a b ∩ Set.Iic m) = ENNReal.ofReal ((b - a) / 2) := by
    have : Set.Icc a b ∩ Set.Iic m = Set.Icc a m := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic, hm]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
    rw [this, Real.volume_Icc, hm]; congr 1; ring
  have vR : volume (Set.Icc a b ∩ Set.Ioi m) = ENNReal.ofReal ((b - a) / 2) := by
    have : Set.Icc a b ∩ Set.Ioi m = Set.Ioc m b := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc, hm]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨by linarith, h3⟩, h1⟩
    rw [this, Real.volume_Ioc, hm]; congr 1; ring
  have hfst : ν.map g = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b) := by
    ext s hs
    rw [Measure.map_apply hg hs, hν, Measure.smul_apply, Measure.restrict_apply (hg hs),
      Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
      smul_eq_mul, smul_eq_mul]
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
    · have : g ⁻¹' s ∩ Set.Icc a b = Set.Icc a b := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, hg_def]
        constructor
        · exact fun x => x.2
        · intro hy
          refine ⟨?_, hy⟩
          split_ifs <;> assumption
      rw [this, Real.volume_Icc, mo148627_c1 a b h]
      simp [ha, hb, Set.indicator]
      rw [one_add_one_eq_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    · have : g ⁻¹' s ∩ Set.Icc a b = Set.Icc a b ∩ Set.Iic m := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Iic, hg_def]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_⟩
          by_contra hc
          rw [if_neg hc] at h1
          exact hb h1
        · rintro ⟨h2, h3⟩
          refine ⟨?_, h2⟩
          rw [if_pos h3]; exact ha
      rw [this, vL, mo148627_c2 a b h]
      simp [ha, hb, Set.indicator]
    · have : g ⁻¹' s ∩ Set.Icc a b = Set.Icc a b ∩ Set.Ioi m := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioi, hg_def]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h2, ?_⟩
          by_contra hc
          rw [if_pos (not_lt.1 hc)] at h1
          exact ha h1
        · rintro ⟨h2, h3⟩
          refine ⟨?_, h2⟩
          rw [if_neg (not_le.2 h3)]; exact hb
      rw [this, vR, mo148627_c2 a b h]
      simp [ha, hb, Set.indicator]
    · have : g ⁻¹' s ∩ Set.Icc a b = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
          hg_def]
        rintro ⟨h1, _⟩
        split_ifs at h1
        · exact ha h1
        · exact hb h1
      rw [this]
      simp [ha, hb, Set.indicator]
  refine ⟨ν.map (fun y => (g y, y)), ?_, ?_, ?_, ?_⟩
  · exact Measure.isProbabilityMeasure_map hgm.aemeasurable
  · rw [Measure.map_map measurable_fst hgm]
    exact hfst
  · rw [Measure.map_map measurable_snd hgm]
    exact Measure.map_id
  · rw [lintegral_map (by fun_prop) hgm, hν, lintegral_smul_measure]
    simp only [smul_eq_mul]
    rw [setLIntegral_congr_fun measurableSet_Icc (fun y hy => hlam y hy), mo148627_psi a b h,
      mo148627_c3 a b h]

theorem OMA.solution : type_of% @OMA.S_mo_148627.main := by
  intro a b h
  apply le_antisymm
  · obtain ⟨π, hp, h1, h2, hc⟩ := mo148627_upper a b h
    exact le_trans (iInf₂_le π ⟨hp, h1, h2⟩) hc
  · refine le_iInf₂ ?_
    rintro π ⟨_, h1, h2⟩
    exact mo148627_lower a b h π h1 h2
