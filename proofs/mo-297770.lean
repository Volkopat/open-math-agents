import OMAStatements.S_mo_297770

open MeasureTheory Polynomial.Chebyshev Real

lemma mT_finite : IsFiniteMeasure measureT := by
  have h : Integrable (fun _ : ℝ => (1 : ℝ)) measureT :=
    integrable_measureT (continuousOn_const)
  exact (integrable_const_iff.mp h).resolve_left (by simp)

lemma mT_univ : measureT Set.univ = ENNReal.ofReal π := by
  have := mT_finite
  have h := integral_eval_T_real_measureT_zero
  simp only [Polynomial.Chebyshev.T_zero, Polynomial.eval_one] at h
  simp only [integral_const, smul_eq_mul, mul_one] at h
  rw [Measure.real] at h
  rw [← h, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma mT_ac : measureT ≪ volume := by
  unfold measureT
  exact (Measure.restrict_le_self.absolutelyContinuous).trans
    (withDensity_absolutelyContinuous _ _)

lemma mT_support : measureT (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  unfold measureT
  rw [Measure.restrict_apply (measurableSet_Icc.compl)]
  have : (Set.Icc (-1 : ℝ) 1)ᶜ ∩ Set.Ioc (-1) 1 = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc,
      Set.mem_empty_iff_false, iff_false]
    intro ⟨h1, h2, h3⟩
    exact h1 ⟨h2.le, h3⟩
  rw [this]
  simp

noncomputable def mu : Measure ℝ := ENNReal.ofReal (1 / π) • measureT

noncomputable def nrm (n : ℕ) : ℝ := if n = 0 then 1 else √2

noncomputable def phi (n : ℕ) : Polynomial ℝ := Polynomial.C (nrm n) * T ℝ n

lemma integral_mu (f : ℝ → ℝ) : ∫ x, f x ∂mu = (1 / π) * ∫ x, f x ∂measureT := by
  unfold mu
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma mu_prob : IsProbabilityMeasure mu := by
  refine ⟨?_⟩
  unfold mu
  rw [Measure.smul_apply, mT_univ, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
  have : 1 / π * π = 1 := by field_simp
  rw [this]
  simp

lemma mu_ac : mu ≪ volume := by
  intro s hs
  unfold mu
  rw [Measure.smul_apply, mT_ac hs, smul_zero]

lemma mu_support : mu (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  unfold mu
  rw [Measure.smul_apply, mT_support, smul_zero]

lemma phi_natDegree (n : ℕ) : (phi n).natDegree = n := by
  unfold phi
  have hn : nrm n ≠ 0 := by
    unfold nrm
    split_ifs
    · norm_num
    · positivity
  rw [Polynomial.natDegree_C_mul hn, natDegree_T]
  simp

lemma phi_orth (i j : ℕ) :
    ∫ x, (phi i).eval x * (phi j).eval x ∂mu = if i = j then 1 else 0 := by
  rw [integral_mu]
  have key : ∀ x : ℝ, (phi i).eval x * (phi j).eval x =
      (nrm i * nrm j) * ((T ℝ (i : ℤ)).eval x * (T ℝ (j : ℤ)).eval x) := by
    intro x
    simp only [phi, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  simp_rw [key]
  rw [integral_const_mul]
  by_cases hij : i = j
  · subst hij
    by_cases h0 : i = 0
    · subst h0
      have := integral_eval_T_real_mul_self_measureT_zero
      simp only [Nat.cast_zero, nrm, if_true]
      rw [this]
      field_simp
    · have := integral_T_real_mul_self_measureT_of_ne_zero h0
      have h2 : nrm i * nrm i = 2 := by
        simp only [nrm, h0, if_false]
        exact Real.mul_self_sqrt (by norm_num)
      rw [this, h2]
      simp
      field_simp
  · rw [integral_eval_T_real_mul_eval_T_real_measureT_of_ne hij]
    simp [hij]


lemma fourier_integral_even (F : ℝ → ℝ) (hc : Continuous F) (he : ∀ x, F (-x) = F x) (n : ℤ) :
    ∫ x in (-π)..π, Complex.exp (-(n : ℂ) * Complex.I * x) * (F x : ℂ)
      = 2 * ((∫ x in (0:ℝ)..π, F x * Real.cos (n * x) : ℝ) : ℂ) := by
  set h : ℝ → ℂ := fun x => Complex.exp (-(n : ℂ) * Complex.I * x) * (F x : ℂ) with hh
  have hcont : Continuous h := by
    rw [hh]
    have : Continuous fun x : ℝ => (F x : ℂ) := Complex.continuous_ofReal.comp hc
    fun_prop
  have hsplit : ∫ x in (-π)..π, h x = (∫ x in (-π)..0, h x) + ∫ x in (0:ℝ)..π, h x :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) (-π) 0)
      (hcont.intervalIntegrable (μ := volume) 0 π)).symm
  have hneg : ∫ x in (-π)..0, h x = ∫ x in (0:ℝ)..π, h (-x) := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  have hpt : ∀ x, h (-x) + h x = 2 * ((F x * Real.cos (n * x) : ℝ) : ℂ) := by
    intro x
    simp only [hh, he]
    have h1 : Complex.exp (-(n : ℂ) * Complex.I * (-(x : ℂ))) + Complex.exp (-(n : ℂ) * Complex.I * (x : ℂ))
        = 2 * Complex.cos ((n : ℂ) * (x : ℂ)) := by
      rw [Complex.two_cos]
      have e1 : -(n : ℂ) * Complex.I * (-(x : ℂ)) = (n : ℂ) * (x : ℂ) * Complex.I := by ring
      have e2 : -(n : ℂ) * Complex.I * (x : ℂ) = -((n : ℂ) * (x : ℂ)) * Complex.I := by ring
      rw [e1, e2]
    have h2 : Complex.cos ((n : ℂ) * (x : ℂ)) = ((Real.cos (n * x) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [Complex.ofReal_neg, ← add_mul, h1, h2]
    push_cast
    ring
  have i1 : IntervalIntegrable (fun x => h (-x)) volume 0 π :=
    (hcont.comp continuous_neg).intervalIntegrable 0 π
  have i2 : IntervalIntegrable h volume 0 π := hcont.intervalIntegrable 0 π
  rw [hsplit, hneg, ← intervalIntegral.integral_add i1 i2]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

lemma coeff_formula (F : ℝ → ℝ) (hc : Continuous F) (he : ∀ x, F (-x) = F x)
    [Fact (0 < 2 * π)] (n : ℤ) :
    fourierCoeff (AddCircle.liftIoc (2 * π) (-π) (fun x : ℝ => (F x : ℂ))) n
      = ((1 / π * ∫ x in (0:ℝ)..π, F x * Real.cos (n * x) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ n (-π)]
  have hint : -π + 2 * π = π := by ring
  rw [hint]
  have hcongr : ∫ x in (-π)..π, fourier (-n) (x : AddCircle (2 * π)) •
        AddCircle.liftIoc (2 * π) (-π) (fun x : ℝ => (F x : ℂ)) (x : AddCircle (2 * π))
      = ∫ x in (-π)..π, Complex.exp (-(n : ℂ) * Complex.I * x) * (F x : ℂ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
    have hx' : x ∈ Set.Ioc (-π) π := by
      rwa [Set.uIoc_of_le (by linarith [pi_pos])] at hx
    rw [AddCircle.liftIoc_coe_apply (by rw [hint]; exact hx'), fourier_coe_apply, smul_eq_mul]
    congr 2
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    push_cast
    field_simp
  rw [hcongr, fourier_integral_even F hc he n, Complex.real_smul]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  push_cast
  field_simp


lemma cos_natAbs (n : ℤ) (x : ℝ) : Real.cos ((n : ℝ) * x) = Real.cos ((n.natAbs : ℝ) * x) := by
  rcases Int.natAbs_eq n with h | h
  · have h' : (n : ℝ) = (((n.natAbs : ℕ) : ℤ) : ℝ) := congrArg _ h
    rw [Int.cast_natCast] at h'
    rw [h']
  · have h' : (n : ℝ) = ((-((n.natAbs : ℕ) : ℤ) : ℤ) : ℝ) := congrArg _ h
    rw [Int.cast_neg, Int.cast_natCast] at h'
    rw [h', neg_mul, Real.cos_neg]

lemma exp_decay_contra (F : ℝ → ℝ) (hc : Continuous F) (he : ∀ x, F (-x) = F x)
    (hz : ∀ x, |x| < π / 3 → F x = 0) (h1 : F (π / 2) ≠ 0) (C ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1)
    (hb : ∀ k : ℕ, |∫ x in (0:ℝ)..π, F x * Real.cos (k * x)| ≤ C * ρ ^ k) : False := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hfc : Continuous (AddCircle.liftIoc (2 * π) (-π) (fun x : ℝ => (F x : ℂ))) := by
    refine AddCircle.liftIoc_continuous ?_ ?_
    · show (F (-π) : ℂ) = (F (-π + 2 * π) : ℂ)
      rw [show -π + 2 * π = π by ring]
      exact_mod_cast he π
    · exact (Complex.continuous_ofReal.comp hc).continuousOn
  let f : C(AddCircle (2 * π), ℂ) := ⟨_, hfc⟩
  have hcoef : ∀ n : ℤ, fourierCoeff f n = ((1 / π * ∫ x in (0:ℝ)..π, F x * Real.cos (n * x) : ℝ) : ℂ) :=
    coeff_formula F hc he
  have hC : 0 ≤ C := by
    have := hb 0
    simp only [pow_zero, mul_one] at this
    exact le_trans (abs_nonneg _) this
  set ρ₁ : ℝ := (1 + ρ) / 2 with hρ₁
  have hρ₁0 : 0 < ρ₁ := by rw [hρ₁]; linarith
  have hρ₁1 : ρ₁ < 1 := by rw [hρ₁]; linarith
  have hρρ₁ : ρ ≤ ρ₁ := by rw [hρ₁]; linarith
  have hbound : ∀ n : ℤ, ‖fourierCoeff f n‖ ≤ C / π * ρ₁ ^ n.natAbs := by
    intro n
    rw [hcoef n, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / π)]
    have hI : |∫ x in (0:ℝ)..π, F x * Real.cos (n * x)| ≤ C * ρ₁ ^ n.natAbs := by
      have e : ∫ x in (0:ℝ)..π, F x * Real.cos (n * x)
          = ∫ x in (0:ℝ)..π, F x * Real.cos ((n.natAbs : ℝ) * x) := by
        simp_rw [cos_natAbs n]
      rw [e]
      refine (hb n.natAbs).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ0 hρρ₁ _) hC
    calc 1 / π * |∫ x in (0:ℝ)..π, F x * Real.cos (n * x)| ≤ 1 / π * (C * ρ₁ ^ n.natAbs) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = C / π * ρ₁ ^ n.natAbs := by ring
  have hlog : Real.log ρ₁ < 0 := Real.log_neg hρ₁0 hρ₁1
  set η : ℝ := -Real.log ρ₁ / 2 with hηdef
  have hη : 0 < η := by rw [hηdef]; linarith
  set σ : ℝ := Real.exp (Real.log ρ₁ / 2) with hσ
  have hσ0 : 0 < σ := Real.exp_pos _
  have hσ1 : σ < 1 := by
    rw [hσ, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by linarith)
  have hsumσ : Summable (fun n : ℤ => σ ^ n.natAbs) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using summable_geometric_of_lt_one hσ0.le hσ1
    · simpa using summable_geometric_of_lt_one hσ0.le hσ1
  have hsumρ : Summable (fun n : ℤ => ρ₁ ^ n.natAbs) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using summable_geometric_of_lt_one hρ₁0.le hρ₁1
    · simpa using summable_geometric_of_lt_one hρ₁0.le hρ₁1
  have hsum : Summable (fourierCoeff f) :=
    Summable.of_norm_bounded (hsumρ.mul_left (C / π)) hbound
  set H : ℂ → ℂ := fun z => ∑' n : ℤ, fourierCoeff f n * Complex.exp (n * Complex.I * z) with hH
  have hHreal : ∀ θ ∈ Set.Ioc (-π) π, H θ = F θ := by
    intro θ hθ
    have hs := has_pointwise_sum_fourier_series_of_summable (f := f) hsum (θ : AddCircle (2 * π))
    have hfθ : f (θ : AddCircle (2 * π)) = (F θ : ℂ) := by
      show AddCircle.liftIoc (2 * π) (-π) (fun x : ℝ => (F x : ℂ)) (θ : AddCircle (2 * π)) = _
      exact AddCircle.liftIoc_coe_apply (by rw [show -π + 2 * π = π by ring]; exact hθ)
    rw [hfθ] at hs
    have e : (fun i : ℤ => fourierCoeff f i • fourier i (θ : AddCircle (2 * π)))
        = fun n : ℤ => fourierCoeff f n * Complex.exp (n * Complex.I * θ) := by
      funext n
      rw [fourier_coe_apply, smul_eq_mul]
      congr 2
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
      push_cast
      field_simp
    rw [e] at hs
    exact_mod_cast hs.tsum_eq
  set U : Set ℂ := {z | |z.im| < η} with hU
  have hUopen : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hHd : DifferentiableOn ℂ H U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun n : ℤ => C / π * σ ^ n.natAbs)
      (hsumσ.mul_left _) ?_ hUopen ?_
    · intro n
      exact ((differentiable_const _).mul (by fun_prop)).differentiableOn
    · intro n w hw
      rw [norm_mul]
      have hk : |(n : ℝ)| = (n.natAbs : ℝ) := by simp
      have hkey : ρ₁ ^ n.natAbs * Real.exp (n.natAbs * η) = σ ^ n.natAbs := by
        have e1 : ρ₁ ^ n.natAbs = Real.exp (n.natAbs * Real.log ρ₁) := by
          rw [Real.exp_nat_mul, Real.exp_log hρ₁0]
        have e2 : σ ^ n.natAbs = Real.exp (n.natAbs * (Real.log ρ₁ / 2)) := by
          rw [hσ, Real.exp_nat_mul]
        rw [e1, e2, ← Real.exp_add]
        congr 1
        rw [hηdef]
        ring
      have h1 : ‖Complex.exp (n * Complex.I * w)‖ ≤ Real.exp (n.natAbs * η) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.2
        have hre : ((n : ℂ) * Complex.I * w).re = -(n : ℝ) * w.im := by
          simp [Complex.mul_re]
        rw [hre]
        have hw' : |w.im| < η := hw
        calc -(n : ℝ) * w.im ≤ |-(n : ℝ) * w.im| := le_abs_self _
          _ = |(n : ℝ)| * |w.im| := by rw [abs_mul, abs_neg]
          _ ≤ n.natAbs * η := by
            rw [hk]
            exact mul_le_mul_of_nonneg_left hw'.le (Nat.cast_nonneg _)
      calc ‖fourierCoeff f n‖ * ‖Complex.exp (n * Complex.I * w)‖
          ≤ (C / π * ρ₁ ^ n.natAbs) * Real.exp (n.natAbs * η) :=
            mul_le_mul (hbound n) h1 (norm_nonneg _) (by positivity)
        _ = C / π * σ ^ n.natAbs := by rw [mul_assoc, hkey]
  have hUconv : Convex ℝ U := by
    have : U = Complex.imLm ⁻¹' Set.Ioo (-η) η := by
      ext z
      simp [hU, abs_lt]
    rw [this]
    exact (convex_Ioo (-η) η).linear_preimage _
  have hana : AnalyticOnNhd ℂ H U := hHd.analyticOnNhd hUopen
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, H z = 0 := by
    have hev : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) {0}ᶜ, H (x : ℂ) = 0 := by
      have hn : ∀ᶠ x : ℝ in nhds (0 : ℝ), |x| < π / 3 := by
        have := Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < π / 3)
        filter_upwards [this] with x hx
        simpa [Real.dist_eq] using hx
      filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with x hx
      have hx' := abs_lt.1 hx
      rw [hHreal x ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]
      simp [hz x hx]
    have htend : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin (0 : ℝ) {0}ᶜ)
        (nhdsWithin (0 : ℂ) {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using hx
    exact htend.frequently hev.frequently
  have h0U : (0 : ℂ) ∈ U := by simp [hU, hη]
  have hzero := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hUconv.isPreconnected h0U hfreq
  have hmem : ((π / 2 : ℝ) : ℂ) ∈ U := by simp [hU, hη]
  have := hzero hmem
  rw [Pi.zero_apply, hHreal (π / 2) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩] at this
  exact h1 (by exact_mod_cast this)

lemma mu_integrable (u : ℝ → ℝ) (hu : Continuous u) : Integrable u mu := by
  unfold mu
  exact (integrable_measureT hu.continuousOn).smul_measure ENNReal.ofReal_ne_top

lemma phi_cont (i : ℕ) : Continuous fun x : ℝ => (phi i).eval x := (phi i).continuous

lemma coeff_eq (g : ℝ → ℝ) (p : ℕ) :
    ∫ y, g y * (phi p).eval y ∂mu
      = (1 / π) * nrm p * ∫ θ in (0:ℝ)..π, g (Real.cos θ) * Real.cos (p * θ) := by
  rw [integral_mu]
  have h1 : ∀ y, g y * (phi p).eval y = nrm p * (g y * (T ℝ (p : ℤ)).eval y) := by
    intro y
    simp only [phi, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  simp_rw [h1]
  rw [integral_const_mul,
    integral_measureT_eq_integral_cos (f := fun y => g y * (T ℝ (p : ℤ)).eval y)]
  simp_rw [T_real_cos]
  simp only [Int.cast_natCast]
  ring

lemma bessel (g : ℝ → ℝ) (hg : Continuous g) (p : ℕ) :
    (∫ y, g y * (phi p).eval y ∂mu) ^ 2 ≤
      ∫ x, (g x - ∑ i ∈ Finset.range p,
        (∫ y, g y * (phi i).eval y ∂mu) * (phi i).eval x) ^ 2 ∂mu := by
  set a : ℕ → ℝ := fun i => ∫ y, g y * (phi i).eval y ∂mu with ha
  set h : ℝ → ℝ := fun x => g x - ∑ i ∈ Finset.range p, a i * (phi i).eval x with hh
  have hcont : Continuous h := by
    rw [hh]
    refine hg.sub (continuous_finsetSum _ fun i _ => ?_)
    exact continuous_const.mul (phi_cont i)
  have hI1 : ∫ x, h x * (phi p).eval x ∂mu = a p := by
    have e : ∀ x, h x * (phi p).eval x
        = g x * (phi p).eval x - ∑ i ∈ Finset.range p, a i * ((phi i).eval x * (phi p).eval x) := by
      intro x
      simp only [hh]
      rw [sub_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp_rw [e]
    have hi1 : Integrable (fun x => g x * (phi p).eval x) mu :=
      mu_integrable _ (hg.mul (phi_cont p))
    have hi2 : ∀ i ∈ Finset.range p,
        Integrable (fun x => a i * ((phi i).eval x * (phi p).eval x)) mu := fun i _ =>
      (mu_integrable _ ((phi_cont i).mul (phi_cont p))).const_mul _
    rw [integral_sub hi1 (integrable_finsetSum _ hi2), integral_finsetSum _ hi2]
    have hz : ∀ i ∈ Finset.range p,
        ∫ x, a i * ((phi i).eval x * (phi p).eval x) ∂mu = 0 := by
      intro i hi
      rw [integral_const_mul, phi_orth]
      have : i ≠ p := (Finset.mem_range.1 hi).ne
      simp [this]
    rw [Finset.sum_eq_zero hz]
    simp [ha]
  have hφφ : ∫ x, (phi p).eval x * (phi p).eval x ∂mu = 1 := by
    rw [phi_orth]
    simp
  have hpt : ∀ x, h x ^ 2 = (h x - a p * (phi p).eval x) ^ 2
      + (2 * a p) * (h x * (phi p).eval x) - a p ^ 2 * ((phi p).eval x * (phi p).eval x) := by
    intro x
    ring
  have hi3 : Integrable (fun x => (h x - a p * (phi p).eval x) ^ 2) mu :=
    mu_integrable _ ((hcont.sub (continuous_const.mul (phi_cont p))).pow 2)
  have hi4 : Integrable (fun x => (2 * a p) * (h x * (phi p).eval x)) mu :=
    (mu_integrable _ (hcont.mul (phi_cont p))).const_mul _
  have hi5 : Integrable (fun x => a p ^ 2 * ((phi p).eval x * (phi p).eval x)) mu :=
    (mu_integrable _ ((phi_cont p).mul (phi_cont p))).const_mul _
  have hnn : 0 ≤ ∫ x, (h x - a p * (phi p).eval x) ^ 2 ∂mu :=
    integral_nonneg fun x => sq_nonneg _
  have key : ∫ x, h x ^ 2 ∂mu = ∫ x, (h x - a p * (phi p).eval x) ^ 2 ∂mu + a p ^ 2 := by
    simp_rw [hpt]
    have hi34 : Integrable (fun x => (h x - a p * (phi p).eval x) ^ 2
        + (2 * a p) * (h x * (phi p).eval x)) mu := hi3.add hi4
    rw [integral_sub hi34 hi5, integral_add hi3 hi4, integral_const_mul,
      integral_const_mul, hI1, hφφ]
    ring
  show a p ^ 2 ≤ ∫ x, h x ^ 2 ∂mu
  rw [key]
  linarith

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

lemma bump_zero (x : ℝ) (hx : 1 / 2 ≤ |x|) : bump x = 0 := by
  apply ContDiffBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  exact hx

lemma bump_at_zero : bump 0 = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by norm_num [bump]))

lemma nrm_ge (p : ℕ) : 1 ≤ nrm p := by
  unfold nrm
  split_ifs
  · exact le_rfl
  · calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_297770.main := by
  refine ⟨mu, phi, mu_prob, mu_ac, mu_support, phi_natDegree, phi_orth, (bump : ℝ → ℝ),
    fun m => bump.contDiff, ?_⟩
  intro C r hr hall
  set g : ℝ → ℝ := (bump : ℝ → ℝ) with hg
  have hgc : Continuous g := bump.continuous
  set F : ℝ → ℝ := fun θ => g (Real.cos θ) with hF
  have hFc : Continuous F := hgc.comp Real.continuous_cos
  have hFe : ∀ x, F (-x) = F x := fun x => by simp [hF]
  have hFz : ∀ x, |x| < π / 3 → F x = 0 := by
    intro x hx
    have h1 : Real.cos (π / 3) < Real.cos |x| :=
      Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [pi_pos]) hx
    rw [Real.cos_pi_div_three, Real.cos_abs] at h1
    simp only [hF]
    apply bump_zero
    rw [abs_of_pos (by linarith)]
    exact h1.le
  have hF1 : F (π / 2) ≠ 0 := by
    simp [hF, hg, bump_at_zero]
  have hr0 : 0 < r := by linarith
  have hr1 : 1 / r < 1 := by
    rw [div_lt_one hr0]
    exact hr
  set ρ : ℝ := Real.sqrt (1 / r) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.sqrt_lt' one_pos]
    simpa using hr1
  have hρsq : ρ ^ 2 = 1 / r := Real.sq_sqrt (by positivity)
  have hbes : ∀ p : ℕ, (∫ y, g y * (phi p).eval y ∂mu) ^ 2 ≤ C * (1 / r) ^ p :=
    fun p => (bessel g hgc p).trans (hall p)
  have hC : 0 ≤ C := by
    have := hbes 0
    simp only [pow_zero, mul_one] at this
    exact le_trans (sq_nonneg _) this
  have hcoef : ∀ p : ℕ, |∫ y, g y * (phi p).eval y ∂mu| ≤ Real.sqrt C * ρ ^ p := by
    intro p
    have h2 : (∫ y, g y * (phi p).eval y ∂mu) ^ 2 ≤ (Real.sqrt C * ρ ^ p) ^ 2 := by
      calc (∫ y, g y * (phi p).eval y ∂mu) ^ 2 ≤ C * (1 / r) ^ p := hbes p
        _ = (Real.sqrt C * ρ ^ p) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC, ← pow_mul, mul_comm p 2, pow_mul, hρsq]
    exact (sq_le_sq.mp h2).trans (le_of_eq (abs_of_nonneg (by positivity)))
  refine exp_decay_contra F hFc hFe hFz hF1 (π * Real.sqrt C) ρ hρ0 hρ1 ?_
  intro k
  have hk := coeff_eq g k
  have hnk := nrm_ge k
  have hpi := pi_pos
  set I : ℝ := ∫ θ in (0:ℝ)..π, g (Real.cos θ) * Real.cos (k * θ) with hI
  have hI' : I = π / nrm k * ∫ y, g y * (phi k).eval y ∂mu := by
    rw [hk]
    field_simp
  have : |I| ≤ π * |∫ y, g y * (phi k).eval y ∂mu| := by
    rw [hI', abs_mul, abs_of_pos (by positivity : 0 < π / nrm k)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact div_le_self hpi.le hnk
  calc |∫ x in (0:ℝ)..π, F x * Real.cos (k * x)| = |I| := rfl
    _ ≤ π * |∫ y, g y * (phi k).eval y ∂mu| := this
    _ ≤ π * (Real.sqrt C * ρ ^ k) := mul_le_mul_of_nonneg_left (hcoef k) hpi.le
    _ = π * Real.sqrt C * ρ ^ k := by ring
