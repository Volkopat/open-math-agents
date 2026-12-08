import OMAStatements.S_mo_345048

open OMA.S_mo_345048

lemma mo345048_unit (u v : ℂ → ℂ)
    (hu : DifferentiableOn ℂ u {z : ℂ | 0 < z.im})
    (hv : DifferentiableOn ℂ v {z : ℂ | 0 < z.im})
    (hn : ∀ z : ℂ, 0 < z.im → ‖u z‖ = ‖v z‖)
    (hne : ∃ z : ℂ, 0 < z.im ∧ v z ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : ℂ, 0 < z.im → u z = c * v z := by
  obtain ⟨z₀, hz₀, hvz₀⟩ := hne
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hvc : ContinuousOn v {z : ℂ | 0 < z.im} := hv.continuousOn
  have hnb : {z : ℂ | 0 < z.im} ∈ nhds z₀ := hopen.mem_nhds hz₀
  have hvne : ∀ᶠ z in nhds z₀, v z ≠ 0 := by
    have : ContinuousAt v z₀ := hvc.continuousAt hnb
    exact this.eventually_ne hvz₀
  have hdiff : ∀ᶠ z in nhds z₀, DifferentiableAt ℂ (fun w => u w / v w) z := by
    filter_upwards [hopen.eventually_mem hz₀, hvne] with z hz hvz
    exact ((hu.differentiableAt (hopen.mem_nhds hz)).div (hv.differentiableAt (hopen.mem_nhds hz)) hvz)
  have hnorm : ∀ᶠ z in nhds z₀, ‖u z / v z‖ = 1 := by
    filter_upwards [hopen.eventually_mem hz₀, hvne] with z hz hvz
    rw [norm_div, hn z hz, div_self (norm_ne_zero_iff.mpr hvz)]
  have hmax : IsLocalMax (norm ∘ fun w => u w / v w) z₀ := by
    filter_upwards [hnorm] with z hz
    simp only [Function.comp]
    rw [hz, hnorm.self_of_nhds]
  have hconst := Complex.eventually_eq_of_isLocalMax_norm hdiff hmax
  set c := u z₀ / v z₀ with hc
  have hcn : ‖c‖ = 1 := hnorm.self_of_nhds
  refine ⟨c, hcn, ?_⟩
  have hev : u =ᶠ[nhds z₀] fun z => c * v z := by
    filter_upwards [hconst, hvne] with z hz hvz
    rw [← hz]
    field_simp
  have hana1 : AnalyticOnNhd ℂ u {z : ℂ | 0 < z.im} := hu.analyticOnNhd hopen
  have hana2 : AnalyticOnNhd ℂ (fun z => c * v z) {z : ℂ | 0 < z.im} :=
    (analyticOnNhd_const.mul (hv.analyticOnNhd hopen))
  have hpre : IsPreconnected {z : ℂ | 0 < z.im} := by
    have : Convex ℝ {z : ℂ | 0 < z.im} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.smul_im, smul_eq_mul] at *
      rcases ha.eq_or_lt with h | h
      · subst h
        have : b = 1 := by linarith
        subst this
        simpa using hy
      · have := mul_pos h hx
        have := mul_nonneg hb hy.le
        linarith
    exact this.isPreconnected
  intro z hz
  exact hana1.eqOn_of_preconnected_of_eventuallyEq hana2 hpre hz₀ hev hz

theorem OMA.solution : type_of% @OMA.S_mo_345048.main := by
  intro k Z f hf hne hZ hT hS
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hnorm : ∀ z : ℂ, 0 < z.im → ∀ w : ℂ, 0 < w.im → Z z = ‖f z‖ ^ 2 → Z w = ‖f w‖ ^ 2 →
      Z z = Z w → ‖f z‖ = ‖f w‖ := by
    intro z _ w _ h1 h2 h
    rw [h1, h2] at h
    have := sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp h
    exact this
  -- translation
  have hshift : DifferentiableOn ℂ (fun z => f (z + 1)) {z : ℂ | 0 < z.im} := by
    refine hf.comp (differentiable_id.add_const 1).differentiableOn ?_
    intro z hz
    simpa using hz
  obtain ⟨c₁, hc₁, hc₁'⟩ := mo345048_unit (fun z => f (z + 1)) f hshift hf
    (fun z hz => by
      have hz1 : 0 < (z + 1).im := by simpa using hz
      exact hnorm (z + 1) hz1 z hz (hZ _ hz1) (hZ _ hz) (hT z hz)) hne
  -- inversion
  have himinv : ∀ z : ℂ, 0 < z.im → 0 < (-1 / z).im := by
    intro z hz
    have : (-1 / z) = -(z⁻¹) := by ring
    rw [this, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr (fun h => by simp [h] at hz))
  have hz0 : ∀ z : ℂ, 0 < z.im → z ≠ 0 := fun z hz h => by simp [h] at hz
  have hinvd : DifferentiableOn ℂ (fun z => f (-1 / z)) {z : ℂ | 0 < z.im} := by
    refine hf.comp ?_ (fun z hz => himinv z hz)
    intro z hz
    exact ((differentiableAt_const _).div differentiableAt_id (hz0 z hz)).differentiableWithinAt
  have hslit : ∀ z : ℂ, 0 < z.im → z ∈ Complex.slitPlane := fun z hz =>
    Or.inr (ne_of_gt hz)
  have hpowd : DifferentiableOn ℂ (fun z : ℂ => z ^ ((k / 2 : ℝ) : ℂ) * f z) {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.mul ?_ hf
    intro z hz
    exact (differentiableAt_id.cpow (differentiableAt_const _) (hslit z hz)).differentiableWithinAt
  have hne2 : ∃ z : ℂ, 0 < z.im ∧ z ^ ((k / 2 : ℝ) : ℂ) * f z ≠ 0 := by
    obtain ⟨z, hz, hfz⟩ := hne
    refine ⟨z, hz, mul_ne_zero ?_ hfz⟩
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h
    exact absurd h (hz0 z hz)
  obtain ⟨c₂, hc₂, hc₂'⟩ := mo345048_unit (fun z => f (-1 / z)) (fun z : ℂ => z ^ ((k / 2 : ℝ) : ℂ) * f z)
    hinvd hpowd
    (fun z hz => by
      have h1 := hZ _ (himinv z hz)
      have h2 := hZ _ hz
      have h3 := hS z hz
      rw [h1, h2] at h3
      have hz' := hz0 z hz
      have hpw : ‖z ^ ((k / 2 : ℝ) : ℂ)‖ = ‖z‖ ^ (k / 2) := by
        rw [Complex.norm_cpow_of_ne_zero hz']
        simp
      simp only [norm_mul, hpw]
      have hp : 0 ≤ ‖z‖ ^ (k / 2) := Real.rpow_nonneg (norm_nonneg _) _
      have hk : ‖z‖ ^ k = (‖z‖ ^ (k / 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      rw [hk, ← mul_pow] at h3
      exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hp (norm_nonneg _))).mp h3) hne2
  refine ⟨c₁, c₂, hc₁, hc₂, fun z hz => ⟨hc₁' z hz, ?_⟩⟩
  rw [hc₂' z hz]
  ring
