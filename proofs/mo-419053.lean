import OMAStatements.S_mo_419053

open OMA.S_mo_419053 MeasureTheory Set

lemma norm_omega_sub_sq (a b : ℝ) : ‖omega a - omega b‖ ^ 2 = 2 - 2 * Real.cos (a - b) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [omega, Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

lemma two_sub_two_cos_ge (u : ℝ) (hu : u ∈ Icc (-Real.pi) Real.pi) :
    4 * u ^ 2 / Real.pi ^ 2 ≤ 2 - 2 * Real.cos u := by
  have hpi := Real.pi_pos
  have hab : |u| ≤ Real.pi := abs_le.mpr ⟨hu.1, hu.2⟩
  have h1 : Real.cos u = 1 - 2 * Real.sin (|u| / 2) ^ 2 := by
    have h := Real.cos_two_mul (|u| / 2)
    rw [show 2 * (|u| / 2) = |u| by ring, Real.cos_abs] at h
    rw [h]
    nlinarith [Real.sin_sq_add_cos_sq (|u| / 2)]
  have h2 : 2 / Real.pi * (|u| / 2) ≤ Real.sin (|u| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h3 : (|u| / Real.pi) ^ 2 ≤ Real.sin (|u| / 2) ^ 2 := by
    have : |u| / Real.pi = 2 / Real.pi * (|u| / 2) := by field_simp
    rw [this]
    exact pow_le_pow_left₀ (by positivity) h2 2
  rw [h1]
  have : 4 * u ^ 2 / Real.pi ^ 2 = 4 * (|u| / Real.pi) ^ 2 := by
    rw [div_pow, sq_abs]; ring
  rw [this]
  nlinarith

lemma kernel_periodic (τ : ℝ) : Function.Periodic
    (fun u : ℝ => Real.exp (-(Real.pi ^ 2 * (2 - 2 * Real.cos u) / τ))) (2 * Real.pi) := by
  intro u
  simp [Real.cos_add_two_pi]

lemma kernel_int_le (τ : ℝ) (hτ : 0 < τ) :
    ∫ u in (-Real.pi)..Real.pi, Real.exp (-(Real.pi ^ 2 * (2 - 2 * Real.cos u) / τ))
      ≤ Real.sqrt Real.pi / 2 * Real.sqrt τ := by
  have hpi := Real.pi_pos
  have hle : ∫ u in (-Real.pi)..Real.pi, Real.exp (-(Real.pi ^ 2 * (2 - 2 * Real.cos u) / τ))
      ≤ ∫ u in (-Real.pi)..Real.pi, Real.exp (-(4 / τ) * u ^ 2) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · apply Continuous.intervalIntegrable; fun_prop
    · apply Continuous.intervalIntegrable; fun_prop
    · intro u hu
      apply Real.exp_le_exp.mpr
      have := two_sub_two_cos_ge u hu
      have h5 : 4 * u ^ 2 / τ ≤ Real.pi ^ 2 * (2 - 2 * Real.cos u) / τ := by
        apply div_le_div_of_nonneg_right _ hτ.le
        have : 4 * u ^ 2 = (4 * u ^ 2 / Real.pi ^ 2) * Real.pi ^ 2 := by field_simp
        rw [this, mul_comm (Real.pi ^ 2)]
        exact mul_le_mul_of_nonneg_right ‹_› (by positivity)
      have : -(4 / τ) * u ^ 2 = -(4 * u ^ 2 / τ) := by ring
      rw [this]; linarith
  refine hle.trans ?_
  have hint : ∫ u in (-Real.pi)..Real.pi, Real.exp (-(4 / τ) * u ^ 2)
      ≤ ∫ u : ℝ, Real.exp (-(4 / τ) * u ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply setIntegral_le_integral
    · exact integrable_exp_neg_mul_sq (by positivity)
    · exact Filter.Eventually.of_forall (fun u => (Real.exp_pos _).le)
  refine hint.trans (le_of_eq ?_)
  rw [integral_gaussian]
  have h4 : Real.pi / (4 / τ) = (Real.sqrt Real.pi / 2 * Real.sqrt τ) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hpi.le, Real.sq_sqrt hτ.le]; field_simp; norm_num
  rw [h4, Real.sqrt_sq (by positivity)]

lemma continuous_omega : Continuous omega := by
  unfold omega
  fun_prop

lemma kernel_bound (τ : ℝ) (hτ : 0 < τ) (θ : ℝ) :
    ∫ θ' in Ioc 0 (2 * Real.pi), Real.exp (-(Real.pi ^ 2 * ‖omega θ - omega θ'‖ ^ 2 / τ))
      ≤ Real.sqrt Real.pi / 2 * Real.sqrt τ := by
  have hpi := Real.pi_pos
  simp_rw [norm_omega_sub_sq]
  have h1 : ∫ θ' in Ioc 0 (2 * Real.pi),
      Real.exp (-(Real.pi ^ 2 * (2 - 2 * Real.cos (θ - θ')) / τ)) =
      ∫ u in (-Real.pi)..Real.pi, Real.exp (-(Real.pi ^ 2 * (2 - 2 * Real.cos u) / τ)) := by
    rw [← intervalIntegral.integral_of_le (by positivity)]
    have h2 : ∀ θ' : ℝ, Real.exp (-(Real.pi ^ 2 * (2 - 2 * Real.cos (θ - θ')) / τ)) =
        (fun u : ℝ => Real.exp (-(Real.pi ^ 2 * (2 - 2 * Real.cos u) / τ))) (θ' - θ) := by
      intro θ'
      simp only [← Real.cos_neg (θ - θ'), neg_sub]
    simp_rw [h2]
    rw [intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => Real.exp (-(Real.pi ^ 2 * (2 - 2 * Real.cos u) / τ))) θ]
    have hper := kernel_periodic τ
    have := hper.intervalIntegral_add_eq (-θ) (-Real.pi)
    simp only [zero_sub] at *
    rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, this]
    congr 1
    ring
  rw [h1]
  exact kernel_int_le τ hτ

noncomputable abbrev mu : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))

noncomputable def ph (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I * ((inner ℝ x (omega θ) : ℝ) : ℂ)))

lemma norm_ph (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ‖ph x θ‖ = 1 := by
  have : ph x θ = Complex.exp (((-(2 * Real.pi * (inner ℝ x (omega θ) : ℝ)) : ℝ) : ℂ) * Complex.I) := by
    unfold ph; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma continuous_ph : Continuous (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => ph z.1 z.2) := by
  have hc := continuous_omega
  unfold ph
  fun_prop

lemma integrable_gauss (τ : ℝ) (hτ : 0 < τ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) => Real.exp (-τ * ‖x‖ ^ 2)) := by
  have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin 2))
    (b := (τ : ℂ)) (by simpa using hτ) 0 0
  refine this.norm.congr (Filter.Eventually.of_forall fun x => ?_)
  show ‖Complex.exp _‖ = _
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, sq]

lemma ext_eq (f : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    ext f x = ∫ θ, f θ * ph x θ ∂mu := rfl

noncomputable def Phi (f : ℝ → ℂ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : ℂ :=
  ((Real.exp (-τ * ‖x‖ ^ 2) : ℝ) : ℂ) *
      ((f p.1 * ph x p.1) * (starRingEnd ℂ) (f p.2 * ph x p.2))

lemma integrable_Phi (f : ℝ → ℂ) (hf : Measurable f) (hi : Integrable f mu) (τ : ℝ)
    (hτ : 0 < τ) :
    Integrable (Function.uncurry (Phi f τ)) (volume.prod (mu.prod mu)) := by
  have hc := continuous_ph
  have hn : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ * ‖f p.2‖) (mu.prod mu) := by
    have := Integrable.mul_prod (μ := mu) (ν := mu) hi.norm hi.norm
    exact this
  have hg : Integrable (fun z : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) =>
      Real.exp (-τ * ‖z.1‖ ^ 2) * (‖f z.2.1‖ * ‖f z.2.2‖)) (volume.prod (mu.prod mu)) :=
    Integrable.mul_prod (f := fun x : EuclideanSpace ℝ (Fin 2) => Real.exp (-τ * ‖x‖ ^ 2))
      (g := fun p : ℝ × ℝ => ‖f p.1‖ * ‖f p.2‖) (integrable_gauss τ hτ) hn
  refine hg.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    have h1 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) => ph z.1 z.2.1) :=
      (hc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).measurable
    have h2 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) => ph z.1 z.2.2) :=
      (hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).measurable
    have h3 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) => f z.2.1) :=
      hf.comp (measurable_fst.comp measurable_snd)
    have h4 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) => f z.2.2) :=
      hf.comp (measurable_snd.comp measurable_snd)
    have h5 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) =>
        ((Real.exp (-τ * ‖z.1‖ ^ 2) : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp (by fun_prop)
    exact h5.mul ((h3.mul h1).mul (Complex.continuous_conj.measurable.comp (h4.mul h2)))
  · refine Filter.Eventually.of_forall (fun z => ?_)
    simp only [Function.uncurry, Phi, norm_mul, Complex.norm_real, norm_ph, mul_one,
      RCLike.norm_conj, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact le_rfl

lemma Phi_step1 (f : ℝ → ℂ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∫ p, Phi f τ x p ∂(mu.prod mu) = ((Real.exp (-τ * ‖x‖ ^ 2) * ‖ext f x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Phi]
  rw [integral_const_mul]
  have := integral_prod_mul (μ := mu) (ν := mu) (fun θ => f θ * ph x θ)
    (fun θ => (starRingEnd ℂ) (f θ * ph x θ))
  rw [this, integral_conj, ← ext_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

lemma Phi_step3 (f : ℝ → ℂ) (τ : ℝ) (hτ : 0 < τ) (p : ℝ × ℝ) :
    ∫ x, Phi f τ x p = f p.1 * (starRingEnd ℂ) (f p.2) * ((Real.pi / τ : ℝ) : ℂ) *
        ((Real.exp (-(Real.pi ^ 2 * ‖omega p.1 - omega p.2‖ ^ 2 / τ)) : ℝ) : ℂ) := by
  have key : ∀ x : EuclideanSpace ℝ (Fin 2), Phi f τ x p = (f p.1 * (starRingEnd ℂ) (f p.2)) *
      Complex.exp (-(τ : ℂ) * ((‖x‖ : ℝ) : ℂ) ^ 2 +
        (-(2 * Real.pi * Complex.I)) * ((inner ℝ (omega p.1 - omega p.2) x : ℝ) : ℂ)) := by
    intro x
    simp only [Phi, ph, map_mul]
    rw [← Complex.exp_conj, Complex.ofReal_exp, Complex.exp_add]
    have e1 : (-(2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ x (omega p.1) : ℝ) : ℂ))) =
        (-(2 * Real.pi * Complex.I)) * ((inner ℝ (omega p.1) x : ℝ) : ℂ) := by
      rw [real_inner_comm]; ring
    have e2 : (starRingEnd ℂ) (-(2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ x (omega p.2) : ℝ) : ℂ))) =
        (2 * Real.pi * Complex.I) * ((inner ℝ (omega p.2) x : ℝ) : ℂ) := by
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      rw [real_inner_comm]; ring
    rw [e1, e2, inner_sub_left]
    push_cast
    have e5 : -(2 * (Real.pi : ℂ) * Complex.I) * (((inner ℝ (omega p.1) x : ℝ) : ℂ) -
        ((inner ℝ (omega p.2) x : ℝ) : ℂ)) =
        -(2 * (Real.pi : ℂ) * Complex.I) * ((inner ℝ (omega p.1) x : ℝ) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ (omega p.2) x : ℝ) : ℂ) := by ring
    rw [e5, Complex.exp_add]
    ring
  simp_rw [key]
  rw [integral_const_mul]
  have hb : 0 < ((τ : ℂ)).re := by simpa using hτ
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb (-(2 * Real.pi * Complex.I))
    (omega p.1 - omega p.2)]
  rw [finrank_euclideanSpace_fin]
  have hτ0 : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have e3 : ((Real.pi : ℂ) / τ) ^ (((2 : ℕ) : ℂ) / 2) = ((Real.pi / τ : ℝ) : ℂ) := by
    rw [show (((2 : ℕ) : ℂ) / 2) = 1 by norm_num, Complex.cpow_one]; push_cast; rfl
  have e4 : (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2 * ((‖omega p.1 - omega p.2‖ : ℝ) : ℂ) ^ 2 /
      (4 * τ) = (((-(Real.pi ^ 2 * ‖omega p.1 - omega p.2‖ ^ 2 / τ)) : ℝ) : ℂ) := by
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  rw [e3, e4, Complex.ofReal_exp]
  ring

lemma core (f : ℝ → ℂ) (hf : Measurable f) (hi : Integrable f mu) (τ : ℝ) (hτ : 0 < τ) :
    (((∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-τ * ‖x‖ ^ 2) * ‖ext f x‖ ^ 2 : ℝ)) : ℂ) =
      ∫ p : ℝ × ℝ, f p.1 * (starRingEnd ℂ) (f p.2) * ((Real.pi / τ : ℝ) : ℂ) *
        ((Real.exp (-(Real.pi ^ 2 * ‖omega p.1 - omega p.2‖ ^ 2 / τ)) : ℝ) : ℂ) ∂(mu.prod mu) := by
  calc (((∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-τ * ‖x‖ ^ 2) * ‖ext f x‖ ^ 2 : ℝ)) : ℂ)
      = ∫ x, ((Real.exp (-τ * ‖x‖ ^ 2) * ‖ext f x‖ ^ 2 : ℝ) : ℂ) := integral_ofReal.symm
    _ = ∫ x, ∫ p, Phi f τ x p ∂(mu.prod mu) := by simp_rw [Phi_step1]
    _ = ∫ p, (∫ x, Phi f τ x p) ∂(mu.prod mu) := integral_integral_swap (integrable_Phi f hf hi τ hτ)
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun p => Phi_step3 f τ hτ p))

noncomputable def kf (τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(Real.pi ^ 2 * ‖omega p.1 - omega p.2‖ ^ 2 / τ))

lemma kf_nonneg (τ : ℝ) (p : ℝ × ℝ) : 0 ≤ kf τ p := (Real.exp_pos _).le

lemma kf_le_one (τ : ℝ) (hτ : 0 < τ) (p : ℝ × ℝ) : kf τ p ≤ 1 := by
  unfold kf
  rw [Real.exp_le_one_iff]
  have : 0 ≤ Real.pi ^ 2 * ‖omega p.1 - omega p.2‖ ^ 2 / τ := by positivity
  linarith

lemma kf_cont (τ : ℝ) : Continuous (kf τ) := by
  have := continuous_omega
  unfold kf
  fun_prop

lemma kf_symm (τ : ℝ) (a b : ℝ) : kf τ (a, b) = kf τ (b, a) := by
  unfold kf
  simp only [norm_sub_rev (omega a)]

lemma integrable_part1 (f : ℝ → ℂ) (hf : Measurable f)
    (hL2 : Integrable (fun θ => ‖f θ‖ ^ 2) mu) (τ : ℝ) (hτ : 0 < τ) :
    Integrable (fun p : ℝ × ℝ => ‖f p.1‖ ^ 2 * kf τ p) (mu.prod mu) := by
  have h1 : Integrable (fun p : ℝ × ℝ => ‖f p.1‖ ^ 2 * (1 : ℝ)) (mu.prod mu) :=
    Integrable.mul_prod (f := fun θ => ‖f θ‖ ^ 2) (g := fun _ : ℝ => (1 : ℝ)) hL2
      (integrable_const 1)
  refine h1.mono' ?_ ?_
  · exact (((hf.norm.pow_const 2).comp measurable_fst).mul
      (kf_cont τ).measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (kf_nonneg τ p))]
    exact mul_le_mul_of_nonneg_left (kf_le_one τ hτ p) (sq_nonneg _)

lemma integrable_part2 (f : ℝ → ℂ) (hf : Measurable f)
    (hL2 : Integrable (fun θ => ‖f θ‖ ^ 2) mu) (τ : ℝ) (hτ : 0 < τ) :
    Integrable (fun p : ℝ × ℝ => ‖f p.2‖ ^ 2 * kf τ p) (mu.prod mu) := by
  have h1 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * ‖f p.2‖ ^ 2) (mu.prod mu) :=
    Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (g := fun θ => ‖f θ‖ ^ 2)
      (integrable_const 1) hL2
  refine h1.mono' ?_ ?_
  · exact (((hf.norm.pow_const 2).comp measurable_snd).mul
      (kf_cont τ).measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (kf_nonneg τ p)), one_mul]
    calc ‖f p.2‖ ^ 2 * kf τ p ≤ ‖f p.2‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (kf_le_one τ hτ p) (sq_nonneg _)
      _ = ‖f p.2‖ ^ 2 := mul_one _

lemma part1 (f : ℝ → ℂ) (hf : Measurable f)
    (hL2 : Integrable (fun θ => ‖f θ‖ ^ 2) mu) (τ : ℝ) (hτ : 0 < τ) :
    ∫ p : ℝ × ℝ, ‖f p.1‖ ^ 2 * kf τ p ∂(mu.prod mu) ≤
      (Real.sqrt Real.pi / 2 * Real.sqrt τ) * ∫ θ, ‖f θ‖ ^ 2 ∂mu := by
  rw [integral_prod _ (integrable_part1 f hf hL2 τ hτ)]
  have inner : ∀ θ : ℝ, ∫ θ', ‖f (θ, θ').1‖ ^ 2 * kf τ (θ, θ') ∂mu =
      ‖f θ‖ ^ 2 * ∫ θ', kf τ (θ, θ') ∂mu := fun θ =>
    integral_const_mul (‖f θ‖ ^ 2) (fun θ' => kf τ (θ, θ'))
  simp_rw [inner]
  calc ∫ θ, ‖f θ‖ ^ 2 * ∫ θ', kf τ (θ, θ') ∂mu ∂mu
      ≤ ∫ θ, ‖f θ‖ ^ 2 * (Real.sqrt Real.pi / 2 * Real.sqrt τ) ∂mu := by
        refine integral_mono_of_nonneg ?_ (hL2.mul_const _) ?_
        · exact Filter.Eventually.of_forall (fun θ => mul_nonneg (sq_nonneg _)
            (integral_nonneg (fun θ' => kf_nonneg τ _)))
        · exact Filter.Eventually.of_forall (fun θ =>
            mul_le_mul_of_nonneg_left (kernel_bound τ hτ θ) (sq_nonneg _))
    _ = _ := by rw [integral_mul_const, mul_comm]

lemma part2 (f : ℝ → ℂ) (hf : Measurable f)
    (hL2 : Integrable (fun θ => ‖f θ‖ ^ 2) mu) (τ : ℝ) (hτ : 0 < τ) :
    ∫ p : ℝ × ℝ, ‖f p.2‖ ^ 2 * kf τ p ∂(mu.prod mu) ≤
      (Real.sqrt Real.pi / 2 * Real.sqrt τ) * ∫ θ, ‖f θ‖ ^ 2 ∂mu := by
  rw [integral_prod_symm _ (integrable_part2 f hf hL2 τ hτ)]
  have inner : ∀ θ' : ℝ, ∫ θ, ‖f (θ, θ').2‖ ^ 2 * kf τ (θ, θ') ∂mu =
      ‖f θ'‖ ^ 2 * ∫ θ, kf τ (θ', θ) ∂mu := by
    intro θ'
    rw [← integral_const_mul]
    simp_rw [kf_symm τ _ θ']
  simp_rw [inner]
  calc ∫ θ', ‖f θ'‖ ^ 2 * ∫ θ, kf τ (θ', θ) ∂mu ∂mu
      ≤ ∫ θ', ‖f θ'‖ ^ 2 * (Real.sqrt Real.pi / 2 * Real.sqrt τ) ∂mu := by
        refine integral_mono_of_nonneg ?_ (hL2.mul_const _) ?_
        · exact Filter.Eventually.of_forall (fun θ => mul_nonneg (sq_nonneg _)
            (integral_nonneg (fun θ' => kf_nonneg τ _)))
        · exact Filter.Eventually.of_forall (fun θ =>
            mul_le_mul_of_nonneg_left (kernel_bound τ hτ θ) (sq_nonneg _))
    _ = _ := by rw [integral_mul_const, mul_comm]

lemma gauss_bound (f : ℝ → ℂ) (hf : Measurable f) (hi : Integrable f mu)
    (hL2 : Integrable (fun θ => ‖f θ‖ ^ 2) mu) (τ : ℝ) (hτ : 0 < τ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-τ * ‖x‖ ^ 2) * ‖ext f x‖ ^ 2 ≤
      Real.pi / τ * ((Real.sqrt Real.pi / 2 * Real.sqrt τ) * ∫ θ, ‖f θ‖ ^ 2 ∂mu) := by
  have hR0 : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-τ * ‖x‖ ^ 2) * ‖ext f x‖ ^ 2 :=
    integral_nonneg (fun x => by positivity)
  have hπτ : 0 ≤ Real.pi / τ := by positivity
  have h := core f hf hi τ hτ
  have e : (∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-τ * ‖x‖ ^ 2) * ‖ext f x‖ ^ 2) =
      ‖(((∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-τ * ‖x‖ ^ 2) * ‖ext f x‖ ^ 2 : ℝ)) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR0]
  rw [e, h]
  refine (norm_integral_le_integral_norm _).trans ?_
  have p1 := part1 f hf hL2 τ hτ
  have p2 := part2 f hf hL2 τ hτ
  have i1 := integrable_part1 f hf hL2 τ hτ
  have i2 := integrable_part2 f hf hL2 τ hτ
  calc ∫ p : ℝ × ℝ, ‖f p.1 * (starRingEnd ℂ) (f p.2) * ((Real.pi / τ : ℝ) : ℂ) *
          ((Real.exp (-(Real.pi ^ 2 * ‖omega p.1 - omega p.2‖ ^ 2 / τ)) : ℝ) : ℂ)‖ ∂(mu.prod mu)
      ≤ ∫ p : ℝ × ℝ, (Real.pi / τ / 2) * (‖f p.1‖ ^ 2 * kf τ p + ‖f p.2‖ ^ 2 * kf τ p)
          ∂(mu.prod mu) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun p => norm_nonneg _))
          ((i1.add i2).const_mul _) (Filter.Eventually.of_forall (fun p => ?_))
        simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hπτ, abs_of_nonneg (Real.exp_pos _).le]
        have hk := kf_nonneg τ p
        unfold kf at hk ⊢
        nlinarith [mul_nonneg hπτ hk, mul_nonneg (mul_nonneg hπτ hk) (sq_nonneg (‖f p.1‖ - ‖f p.2‖))]
    _ = Real.pi / τ / 2 * ((∫ p : ℝ × ℝ, ‖f p.1‖ ^ 2 * kf τ p ∂(mu.prod mu)) +
          ∫ p : ℝ × ℝ, ‖f p.2‖ ^ 2 * kf τ p ∂(mu.prod mu)) := by
        rw [integral_const_mul, integral_add i1 i2]
    _ ≤ Real.pi / τ / 2 * ((Real.sqrt Real.pi / 2 * Real.sqrt τ) * ∫ θ, ‖f θ‖ ^ 2 ∂mu +
          (Real.sqrt Real.pi / 2 * Real.sqrt τ) * ∫ θ, ‖f θ‖ ^ 2 ∂mu) :=
        mul_le_mul_of_nonneg_left (add_le_add p1 p2) (by positivity)
    _ = _ := by ring

lemma lint_gamma (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ (a - 1) * Real.exp (-(r * τ))) =
      ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := r)
      (by linarith) one_pos hr
    have h2 : IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-(r * x))) (Ioi 0) := by
      simpa [Real.rpow_one] using this
    exact h2
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall
      (fun τ hτ => mul_nonneg (Real.rpow_nonneg (le_of_lt hτ) _) (Real.exp_pos _).le))

lemma weight_eq (s : ℝ) (hs : 0 < s) (a F2 : ℝ) (ha : 0 ≤ a) (hF : 0 ≤ F2) :
    ENNReal.ofReal (F2 * (1 + a) ^ (-s)) =
      ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((Real.Gamma s)⁻¹ * F2 *
        (τ ^ (s - 1) * Real.exp (-τ) * Real.exp (-(τ * a)))) := by
  have hc : 0 ≤ (Real.Gamma s)⁻¹ * F2 := mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hs).le) hF
  have h1 : ∀ τ : ℝ, τ ^ (s - 1) * Real.exp (-τ) * Real.exp (-(τ * a)) =
      τ ^ (s - 1) * Real.exp (-((1 + a) * τ)) := by
    intro τ
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h2 : ∀ τ : ℝ, (Real.Gamma s)⁻¹ * F2 * (τ ^ (s - 1) * Real.exp (-τ) * Real.exp (-(τ * a))) =
      ((Real.Gamma s)⁻¹ * F2) * (τ ^ (s - 1) * Real.exp (-((1 + a) * τ))) := by
    intro τ; rw [h1]
  simp_rw [h2]
  have h3 : ∀ τ : ℝ, ENNReal.ofReal (((Real.Gamma s)⁻¹ * F2) * (τ ^ (s - 1) * Real.exp (-((1 + a) * τ)))) =
      ENNReal.ofReal ((Real.Gamma s)⁻¹ * F2) * ENNReal.ofReal (τ ^ (s - 1) * Real.exp (-((1 + a) * τ))) :=
    fun τ => ENNReal.ofReal_mul hc
  simp_rw [h3]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_gamma s (1 + a) hs (by linarith),
    ← ENNReal.ofReal_mul hc]
  congr 1
  rw [one_div, Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
  have : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  field_simp

lemma ext_meas (f : ℝ → ℂ) (hf : Measurable f) : Measurable (ext f) := by
  have hc := continuous_ph
  have h : StronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => f z.2 * ph z.1 z.2) :=
    ((hf.comp measurable_snd).mul hc.measurable).stronglyMeasurable
  exact (h.integral_prod_right' (ν := mu)).measurable

lemma ext_norm_le (f : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖ext f x‖ ≤ ∫ θ, ‖f θ‖ ∂mu := by
  rw [ext_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp [norm_ph]

lemma integrable_I (f : ℝ → ℂ) (hf : Measurable f) (τ : ℝ) (hτ : 0 < τ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) => Real.exp (-τ * ‖x‖ ^ 2) * ‖ext f x‖ ^ 2) := by
  refine ((integrable_gauss τ hτ).mul_const ((∫ θ, ‖f θ‖ ∂mu) ^ 2)).mono' ?_ ?_
  · exact ((by fun_prop : Measurable (fun x : EuclideanSpace ℝ (Fin 2) =>
      Real.exp (-τ * ‖x‖ ^ 2))).mul ((ext_meas f hf).norm.pow_const 2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ext_norm_le f x) 2)
      (Real.exp_pos _).le

theorem OMA.solution : type_of% @OMA.S_mo_419053.main := by
  intro s hs
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 / 2 := by linarith
  have hG := Real.Gamma_pos_of_pos hs0
  have hG1 := Real.Gamma_pos_of_pos hs1
  have hpi := Real.pi_pos
  set K : ℝ := Real.pi * (Real.sqrt Real.pi / 2) with hK
  have hKpos : 0 < K := by positivity
  refine ⟨K * Real.Gamma (s - 1 / 2) / Real.Gamma s, by positivity, ?_⟩
  intro f hf
  by_cases hfin : ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f θ‖ₑ ^ 2 < ⊤
  swap
  · rw [not_lt, top_le_iff] at hfin
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hL2 : Integrable (fun θ => ‖f θ‖ ^ 2) mu := by
    refine ⟨(hf.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simpa [enorm_pow] using hfin
  have hi : Integrable f mu := by
    have : MemLp f 2 mu := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hL2
    exact this.integrable one_le_two
  set A := ∫ θ, ‖f θ‖ ^ 2 ∂mu with hA
  have hA0 : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  have hAe : ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖f θ‖ₑ ^ 2 = ENNReal.ofReal A := by
    rw [hA, ofReal_integral_eq_lintegral_ofReal hL2 (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr (fun θ => ?_)
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hAe]
  have hFm : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => ‖ext f z.1‖) :=
    (ext_meas f hf).norm.comp measurable_fst
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => ENNReal.ofReal
      ((Real.Gamma s)⁻¹ * ‖ext f z.1‖ ^ 2 *
        (z.2 ^ (s - 1) * Real.exp (-z.2) * Real.exp (-(z.2 * ‖z.1‖ ^ 2))))) := by
    refine Measurable.ennreal_ofReal ?_
    refine (measurable_const.mul (hFm.pow_const 2)).mul ?_
    refine ((measurable_snd.pow_const _).mul (measurable_snd.neg.exp)).mul ?_
    exact (measurable_snd.mul (measurable_fst.norm.pow_const 2)).neg.exp
  calc ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖ext f x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (-s))
      = ∫⁻ x : EuclideanSpace ℝ (Fin 2), ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal
          ((Real.Gamma s)⁻¹ * ‖ext f x‖ ^ 2 *
            (τ ^ (s - 1) * Real.exp (-τ) * Real.exp (-(τ * ‖x‖ ^ 2)))) :=
        lintegral_congr (fun x => weight_eq s hs0 (‖x‖ ^ 2) _ (by positivity) (by positivity))
    _ = ∫⁻ τ in Ioi (0 : ℝ), ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal
          ((Real.Gamma s)⁻¹ * ‖ext f x‖ ^ 2 *
            (τ ^ (s - 1) * Real.exp (-τ) * Real.exp (-(τ * ‖x‖ ^ 2)))) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((Real.Gamma s)⁻¹ * K * A *
          (τ ^ ((s - 1 / 2) - 1) * Real.exp (-(1 * τ)))) := by
        refine setLIntegral_mono' measurableSet_Ioi (fun τ hτ => ?_)
        have hτ0 : 0 < τ := hτ
        have e : ∀ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal
            ((Real.Gamma s)⁻¹ * ‖ext f x‖ ^ 2 *
              (τ ^ (s - 1) * Real.exp (-τ) * Real.exp (-(τ * ‖x‖ ^ 2)))) =
            ENNReal.ofReal ((Real.Gamma s)⁻¹ * (τ ^ (s - 1) * Real.exp (-τ))) *
              ENNReal.ofReal (Real.exp (-τ * ‖x‖ ^ 2) * ‖ext f x‖ ^ 2) := by
          intro x
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [neg_mul]
          ring
        simp_rw [e]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ← ofReal_integral_eq_lintegral_ofReal (integrable_I f hf τ hτ0)
            (Filter.Eventually.of_forall (fun x => by positivity)),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc (Real.Gamma s)⁻¹ * (τ ^ (s - 1) * Real.exp (-τ)) *
              ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-τ * ‖x‖ ^ 2) * ‖ext f x‖ ^ 2
            ≤ (Real.Gamma s)⁻¹ * (τ ^ (s - 1) * Real.exp (-τ)) *
              (Real.pi / τ * ((Real.sqrt Real.pi / 2 * Real.sqrt τ) * A)) :=
              mul_le_mul_of_nonneg_left (gauss_bound f hf hi hL2 τ hτ0) (by positivity)
          _ = (Real.Gamma s)⁻¹ * K * A * (τ ^ ((s - 1 / 2) - 1) * Real.exp (-(1 * τ))) := by
              have hp : τ ^ (s - 1 / 2 - 1) = τ ^ (s - 1) * τ ^ (1 / 2 : ℝ) * τ ^ (-1 : ℝ) := by
                rw [← Real.rpow_add hτ0, ← Real.rpow_add hτ0]
                congr 1
                ring
              rw [hp, ← Real.sqrt_eq_rpow, Real.rpow_neg_one, hK, one_mul]
              field_simp
    _ = ENNReal.ofReal ((Real.Gamma s)⁻¹ * K * A) *
          ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (τ ^ ((s - 1 / 2) - 1) * Real.exp (-(1 * τ))) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr (fun τ => ?_)
        rw [ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (K * Real.Gamma (s - 1 / 2) / Real.Gamma s) * ENNReal.ofReal A := by
        rw [lint_gamma _ 1 hs1 one_pos, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_one, Real.one_rpow, one_mul]
        field_simp
