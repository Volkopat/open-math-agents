import OMAStatements.S_mo_69752

open OMA.S_mo_69752

lemma kur_sin_antisym (a b : ℝ) : Real.sin (a - b) = - Real.sin (b - a) := by
  rw [← Real.sin_neg]; ring_nf

lemma kur_double_sum_zero {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, ∑ j, Real.sin (x j - x i) = 0 := by
  have h : ∑ i, ∑ j, Real.sin (x j - x i) = - ∑ i, ∑ j, Real.sin (x j - x i) := by
    calc ∑ i, ∑ j, Real.sin (x j - x i) = ∑ j, ∑ i, Real.sin (x j - x i) := Finset.sum_comm
      _ = ∑ j, ∑ i, - Real.sin (x i - x j) := by
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
          exact kur_sin_antisym _ _
      _ = - ∑ i, ∑ j, Real.sin (x j - x i) := by
          simp [Finset.sum_neg_distrib]
  linarith

lemma kur_conserved {n : ℕ} (c : Fin n → ℝ) (ω₀ K₀ : ℝ) (θ : ℝ → Fin n → ℝ)
    (hc : ∀ i, c i ≠ 0)
    (hd : ∀ t i, HasDerivAt (fun s => θ s i)
        (c i * (ω₀ + K₀ * ∑ j, Real.sin (θ t j - θ t i))) t) (t : ℝ) :
    ∑ i, θ t i / c i = ∑ i, θ 0 i / c i + n * ω₀ * t := by
  have hF : ∀ t, HasDerivAt (fun s => ∑ i, θ s i / c i) ((n : ℝ) * ω₀) t := by
    intro t
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hd t i).div_const (c i))
    refine h.congr_deriv ?_
    have e : ∀ i, c i * (ω₀ + K₀ * ∑ j, Real.sin (θ t j - θ t i)) / c i
        = ω₀ + K₀ * ∑ j, Real.sin (θ t j - θ t i) := fun i => by
      field_simp [hc i]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, ← Finset.mul_sum,
      kur_double_sum_zero]
    simp
  have hG : ∀ t, HasDerivAt (fun s => ∑ i, θ s i / c i - n * ω₀ * s) 0 t := by
    intro t
    have := (hF t).fun_sub ((hasDerivAt_id t).const_mul ((n : ℝ) * ω₀))
    exact this.congr_deriv (by simp)
  have hconst := is_const_of_deriv_eq_zero (f := fun s => ∑ i, θ s i / c i - n * ω₀ * s)
    (fun s => (hG s).differentiableAt) (fun s => (hG s).deriv) t 0
  simp only [mul_zero, sub_zero] at hconst
  linarith

lemma kur_freq {n : ℕ} (c : Fin n → ℝ) (ω₀ K₀ : ℝ) (θ : ℝ → Fin n → ℝ)
    (hc : ∀ i, c i ≠ 0)
    (hd : ∀ t i, HasDerivAt (fun s => θ s i)
        (c i * (ω₀ + K₀ * ∑ j, Real.sin (θ t j - θ t i))) t) (Ω : ℝ)
    (hΩ : ∀ i, Filter.Tendsto (fun t => θ t i / t) Filter.atTop (nhds Ω)) :
    Ω * ∑ i, 1 / c i = n * ω₀ := by
  have h1 : Filter.Tendsto (fun t : ℝ => ∑ i, (θ t i / t) * (1 / c i)) Filter.atTop
      (nhds (∑ i, Ω * (1 / c i))) :=
    tendsto_finsetSum _ (fun i _ => (hΩ i).mul_const _)
  have h2 : Filter.Tendsto (fun t : ℝ => (∑ i, θ 0 i / c i) / t + n * ω₀) Filter.atTop
      (nhds (n * ω₀)) := by
    have := (tendsto_const_nhds (x := ∑ i, θ 0 i / c i)).div_atTop Filter.tendsto_id
    simpa using this.add_const ((n : ℝ) * ω₀)
  have h3 : Filter.Tendsto (fun t : ℝ => ∑ i, (θ t i / t) * (1 / c i)) Filter.atTop
      (nhds (n * ω₀)) := by
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have := kur_conserved c ω₀ K₀ θ hc hd t
    have e : ∑ i, (θ t i / t) * (1 / c i) = (∑ i, θ t i / c i) / t := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      field_simp
    rw [e, this]
    field_simp
  have := tendsto_nhds_unique h1 h3
  rw [← this, Finset.mul_sum]

lemma kur_exists :
    ∃ θ : ℝ → Fin 2 → ℝ,
      (∀ t i, HasDerivAt (fun s => θ s i)
        ((![1, 3] : Fin 2 → ℝ) i * (1 + 1 * ∑ j, Real.sin (θ t j - θ t i))) t) ∧
      (∀ t i, θ t i = 3 / 2 * t + θ 0 i) := by
  refine ⟨fun t i => 3 / 2 * t + (![0, Real.pi / 6] : Fin 2 → ℝ) i, ?_, ?_⟩
  · intro t i
    have hs : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
    have hd : HasDerivAt (fun s : ℝ => 3 / 2 * s + (![0, Real.pi / 6] : Fin 2 → ℝ) i) (3 / 2) t := by
      have := ((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).add_const
        ((![0, Real.pi / 6] : Fin 2 → ℝ) i)
      simpa using this
    convert hd using 1
    fin_cases i
    · simp [Fin.sum_univ_two, hs]
      norm_num
    · simp [Fin.sum_univ_two, hs]
      norm_num
  · intro t i
    simp

theorem OMA.solution : type_of% @OMA.S_mo_69752.main := by
  refine ⟨?_, kur_exists⟩
  intro n c ω₀ K₀ θ hc hd
  exact ⟨kur_conserved c ω₀ K₀ θ hc hd, fun Ω hΩ => kur_freq c ω₀ K₀ θ hc hd Ω hΩ⟩
