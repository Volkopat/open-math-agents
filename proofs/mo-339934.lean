import OMAStatements.S_mo_339934

open OMA.S_mo_339934 MeasureTheory Metric

lemma cinf : ¬ FiniteDimensional ℝ C(Set.Icc (0:ℝ) 1, ℝ) := by
  intro hfd
  have hinj : Function.Injective (Polynomial.toContinuousMapOnAlgHom (Set.Icc (0:ℝ) 1)).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hs : (Set.Icc (0:ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
    refine hs.mono ?_
    intro x hx
    have := congrArg (fun f : C(Set.Icc (0:ℝ) 1, ℝ) => f ⟨x, hx⟩) hp
    simpa using this
  have : Module.Finite ℝ (Polynomial ℝ) := Module.Finite.of_injective _ hinj
  exact Polynomial.not_finite (R := ℝ) ‹_›

theorem OMA.solution : type_of% @OMA.S_mo_339934.main := by
  intro m hm μ h1 h2
  obtain ⟨R, f, hR, hf, hsep⟩ := exists_seq_norm_le_one_le_norm_sub cinf
  -- a ball of finite measure
  obtain ⟨r, hr, hfin⟩ : ∃ r : ℝ, 0 < r ∧ μ (ball (0 : C(Set.Icc (0:ℝ) 1, ℝ)) r) < ⊤ := by
    have : μ.FiniteAtFilter (nhds (0 : C(Set.Icc (0:ℝ) 1, ℝ))) := μ.finiteAt_nhds 0
    obtain ⟨s, hs, hsf⟩ := this
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨r, hr, lt_of_le_of_lt (measure_mono hrs) hsf⟩
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  set ρ : ℝ := r / (4 * R) with hρ
  have hρ0 : 0 < ρ := by positivity
  -- centers
  set y : ℕ → C(Set.Icc (0:ℝ) 1, ℝ) := fun n => ρ • f n with hy
  have hdist : ∀ a b, a ≠ b → ρ ≤ dist (y a) (y b) := by
    intro a b hab
    rw [dist_eq_norm, hy]
    simp only
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
    have := hsep hab
    nlinarith
  have hsub : ∀ n, ball (y n) (ρ / 2) ⊆ ball (0 : C(Set.Icc (0:ℝ) 1, ℝ)) r := by
    intro n z hz
    rw [mem_ball, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    have h1 : ‖y n‖ ≤ ρ * R := by
      rw [hy]; simp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      exact mul_le_mul_of_nonneg_left (hf n) hρ0.le
    have h2 : ρ * R = r / 4 := by rw [hρ]; field_simp
    have h3 : ‖z‖ ≤ ‖z - y n‖ + ‖y n‖ := by
      have := norm_add_le (z - y n) (y n)
      simpa using this
    have h4 : ρ ≤ r := by
      rw [hρ]
      have : r / (4 * R) ≤ r / 1 := by
        apply div_le_div_of_nonneg_left hr.le one_pos
        nlinarith
      simpa using this
    linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun n => ball (y n) (ρ / 2)) := by
    intro a b hab
    simp only [Function.onFun]
    apply Metric.ball_disjoint_ball
    have := hdist a b hab
    linarith
  have hmeas : ∀ n, MeasurableSet (ball (y n) (ρ / 2)) := fun n => measurableSet_ball
  have hball : ∀ n, μ (ball (y n) (ρ / 2)) = μ (ball (0 : C(Set.Icc (0:ℝ) 1, ℝ)) (ρ / 2)) := by
    intro n
    have := measure_preimage_add μ (-(y n)) (ball (0 : C(Set.Icc (0:ℝ) 1, ℝ)) (ρ / 2))
    rw [← this]
    congr 1
    ext z
    simp [dist_eq_norm, mem_ball]
  have hsum : ∑' n, μ (ball (y n) (ρ / 2)) = μ (⋃ n, ball (y n) (ρ / 2)) :=
    (measure_iUnion hdisj hmeas).symm
  have hle : μ (⋃ n, ball (y n) (ρ / 2)) ≤ μ (ball (0 : C(Set.Icc (0:ℝ) 1, ℝ)) r) :=
    measure_mono (Set.iUnion_subset hsub)
  have hzero : μ (ball (0 : C(Set.Icc (0:ℝ) 1, ℝ)) (ρ / 2)) = 0 := by
    by_contra hne
    simp only [hball] at hsum
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hsum
    rw [← hsum] at hle
    exact absurd (lt_of_le_of_lt hle hfin) (lt_irrefl _)
  -- cover by countably many balls
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense C(Set.Icc (0:ℝ) 1, ℝ)
  have hcov : (Set.univ : Set C(Set.Icc (0:ℝ) 1, ℝ)) ⊆ ⋃ d ∈ D, ball d (ρ / 2) := by
    intro z _
    obtain ⟨d, hdD, hd⟩ := hDd.exists_dist_lt z (by positivity : 0 < ρ / 2)
    simp only [Set.mem_iUnion]
    exact ⟨d, hdD, by rw [mem_ball]; exact hd⟩
  have hnull : ∀ d : C(Set.Icc (0:ℝ) 1, ℝ), μ (ball d (ρ / 2)) = 0 := by
    intro d
    have := measure_preimage_add μ (-d) (ball (0 : C(Set.Icc (0:ℝ) 1, ℝ)) (ρ / 2))
    rw [hzero] at this
    rw [← this]
    congr 1
    ext z
    simp [dist_eq_norm, mem_ball]
  have huniv : μ Set.univ = 0 := by
    apply le_antisymm _ bot_le
    calc μ Set.univ ≤ μ (⋃ d ∈ D, ball d (ρ / 2)) := measure_mono hcov
      _ ≤ ∑' d : D, μ (ball d (ρ / 2)) := by
          exact measure_biUnion_le μ hDc _
      _ = 0 := by simp [hnull]
  exact Measure.measure_univ_eq_zero.mp huniv
