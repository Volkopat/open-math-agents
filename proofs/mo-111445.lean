import OMAStatements.S_mo_111445

open OMA.S_mo_111445 MeasureTheory Set
open scoped FourierTransform SchwartzMap

open scoped FourierTransform SchwartzMap


lemma ae_zero_of_fourier_zero {u : ℝ → ℂ} (hu : Integrable u)
    (h : ∀ w : ℝ, 𝓕 u w = 0) : u =ᵐ[volume] 0 := by
  suffices H : ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → HasCompactSupport g → ∫ x, g x • u x = 0 by
    have key := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure ℝ)) hu.locallyIntegrable H
    filter_upwards [key] with x hx using hx
  intro g hg hgc
  have hgc' : HasCompactSupport (fun x => (g x : ℂ)) := hgc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : 𝓢(ℝ, ℂ), (ψ : ℝ → ℂ) = fun x => (g x : ℂ) :=
    ⟨hgc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg), rfl⟩
  obtain ⟨φ, hφ'⟩ : ∃ φ : 𝓢(ℝ, ℂ), φ = 𝓕⁻ ψ := ⟨_, rfl⟩
  have hφ : 𝓕 (φ : ℝ → ℂ) = (ψ : ℝ → ℂ) := by
    have := FourierInvPair.fourier_fourierInv_eq (E := 𝓢(ℝ, ℂ)) (F := 𝓢(ℝ, ℂ)) ψ
    rw [← hφ'] at this
    rw [← this]
    rfl
  have hsw := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (L := innerₗ ℝ)
    (f := (φ : ℝ → ℂ)) (g := u) Real.continuous_fourierChar
    (by exact continuous_inner) φ.integrable hu
  have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    ext; simp
  rw [hflip] at hsw
  have h0 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) u x = 0 := h
  have h1 : ∫ ξ, (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (φ : ℝ → ℂ) ξ) • u ξ
      = ∫ ξ, (g ξ : ℂ) • u ξ := by
    have : (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) (φ : ℝ → ℂ)) = fun ξ => (g ξ : ℂ) := by
      rw [← hψ, ← hφ]; rfl
    rw [this]
  rw [h1] at hsw
  simp only [h0, smul_zero, integral_zero] at hsw
  simpa [Complex.real_smul] using hsw


noncomputable def muE : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (Real.exp (-t)))

lemma integral_muE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E) :
    ∫ t, F t ∂muE = ∫ t in Ioi (0 : ℝ), Real.exp (-t) • F t := by
  unfold muE
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp [ENNReal.toReal_ofReal, Real.exp_nonneg]

instance : IsFiniteMeasure muE := by
  unfold muE
  apply isFiniteMeasure_withDensity_ofReal
  have := integrableOn_exp_neg_Ioi (0 : ℝ)
  exact this.2

lemma muE_ac : muE ≪ volume.restrict (Ioi (0 : ℝ)) := withDensity_absolutelyContinuous _ _

noncomputable def Psi (g : ℝ → ℂ) (t : ℝ) : ℂ := ∫ s, g s * Complex.exp (-(Complex.I * s * t))

lemma Psi_cont {g : ℝ → ℂ} (hg : Integrable g) : Continuous (Psi g) := by
  unfold Psi
  apply continuous_of_dominated (bound := fun s => ‖g s‖)
  · intro t
    exact (hg.aestronglyMeasurable.mul (by fun_prop))
  · intro t
    refine Filter.Eventually.of_forall (fun s => ?_)
    rw [norm_mul]
    have : ‖Complex.exp (-(Complex.I * s * t))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [this, mul_one]
  · exact hg.norm
  · refine Filter.Eventually.of_forall (fun s => ?_)
    fun_prop

lemma Psi_bound (g : ℝ → ℂ) (t : ℝ) : ‖Psi g t‖ ≤ ∫ s, ‖g s‖ := by
  unfold Psi
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  ext s
  rw [norm_mul]
  have : ‖Complex.exp (-(Complex.I * s * t))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [this, mul_one]

lemma norm_kern (s t : ℝ) : ‖Complex.exp (-(Complex.I * s * t))‖ = 1 := by
  rw [Complex.norm_exp]; simp

lemma integrable_kern {g : ℝ → ℂ} (hg : Integrable g) (t : ℝ) :
    Integrable (fun s => g s * Complex.exp (-(Complex.I * s * t))) := by
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul (by fun_prop)) ?_
  refine Filter.Eventually.of_forall (fun s => ?_)
  rw [norm_mul, norm_kern, mul_one]

lemma Psi_memLp {g : ℝ → ℂ} (hg : Integrable g) : MemLp (Psi g) 2 muE :=
  MemLp.of_bound (Psi_cont hg).aestronglyMeasurable (∫ s, ‖g s‖)
    (Filter.Eventually.of_forall (Psi_bound g))

lemma Psi_add {g h : ℝ → ℂ} (hg : Integrable g) (hh : Integrable h) :
    Psi (g + h) = Psi g + Psi h := by
  funext t
  simp only [Psi, Pi.add_apply, add_mul]
  exact integral_add (integrable_kern hg t) (integrable_kern hh t)

lemma Psi_smul (c : ℂ) (g : ℝ → ℂ) : Psi (c • g) = c • Psi g := by
  funext t
  simp only [Psi, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

lemma Psi_zero : Psi 0 = 0 := by
  funext t
  simp [Psi]

def Adm (R : ℝ) (g : ℝ → ℂ) : Prop := Integrable g ∧ ∀ s : ℝ, s ∉ Icc (-R) R → g s = 0

noncomputable def Wsub (R : ℝ) : Submodule ℂ (Lp ℂ 2 muE) where
  carrier := {x | ∃ g, Adm R g ∧ (x : ℝ → ℂ) =ᵐ[muE] Psi g}
  add_mem' := by
    rintro x y ⟨g, ⟨hg1, hg2⟩, hxg⟩ ⟨h, ⟨hh1, hh2⟩, hyh⟩
    refine ⟨g + h, ⟨hg1.add hh1, fun s hs => ?_⟩, ?_⟩
    · simp [hg2 s hs, hh2 s hs]
    · rw [Psi_add hg1 hh1]
      filter_upwards [Lp.coeFn_add x y, hxg, hyh] with t h1 h2 h3
      rw [h1]
      simp [h2, h3]
  zero_mem' := by
    refine ⟨0, ⟨integrable_zero _ _ _, fun s _ => rfl⟩, ?_⟩
    rw [Psi_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 muE] with t h1
    simpa using h1
  smul_mem' := by
    rintro c x ⟨g, ⟨hg1, hg2⟩, hxg⟩
    refine ⟨c • g, ⟨hg1.smul c, fun s hs => ?_⟩, ?_⟩
    · simp [hg2 s hs]
    · rw [Psi_smul]
      filter_upwards [Lp.coeFn_smul c x, hxg] with t h1 h2
      rw [h1]
      simp [h2]

lemma exists_mem_Wsub {R : ℝ} {g : ℝ → ℂ} (hg : Adm R g) :
    ∃ x ∈ Wsub R, (x : ℝ → ℂ) =ᵐ[muE] Psi g := by
  refine ⟨(Psi_memLp hg.1).toLp (Psi g), ⟨g, hg, (Psi_memLp hg.1).coeFn_toLp⟩, ?_⟩
  exact (Psi_memLp hg.1).coeFn_toLp

lemma norm_sq_eq_integral (d : Lp ℂ 2 muE) : ‖d‖ ^ 2 = ∫ t, ‖d t‖ ^ 2 ∂muE := by
  have h := L2.inner_def (𝕜 := ℂ) d d
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖d‖ ^ 2 : ℝ) : ℂ) = ((∫ t, ‖d t‖ ^ 2 ∂muE : ℝ) : ℂ) := by
    have h4 := integral_ofReal (𝕜 := ℂ) (μ := muE) (f := fun t => ‖d t‖ ^ 2)
    push_cast at h4 ⊢
    exact h.trans h4
  exact_mod_cast h2

lemma approx_of_dense {R : ℝ} (hd : (Wsub R).topologicalClosure = ⊤) {F : ℝ → ℂ}
    (hF : MemLp F 2 muE) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, Adm R g ∧ ∫ t, ‖F t - Psi g t‖ ^ 2 ∂muE < ε ^ 2 := by
  have hmem : hF.toLp F ∈ (Wsub R).topologicalClosure := by rw [hd]; trivial
  have hmem' : hF.toLp F ∈ closure ((Wsub R : Submodule ℂ (Lp ℂ 2 muE)) : Set (Lp ℂ 2 muE)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hmem
  rw [Metric.mem_closure_iff] at hmem'
  obtain ⟨w, ⟨g, hg, hwg⟩, hdist⟩ := hmem' ε hε
  refine ⟨g, hg, ?_⟩
  rw [dist_eq_norm] at hdist
  have h1 := norm_sq_eq_integral (hF.toLp F - w)
  have h3 : (fun t => ‖(hF.toLp F - w : Lp ℂ 2 muE) t‖ ^ 2) =ᵐ[muE] fun t => ‖F t - Psi g t‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub (hF.toLp F) w, hF.coeFn_toLp, hwg] with t h1 h2 h3
    rw [h1]
    simp [h2, h3]
  rw [integral_congr_ae h3] at h1
  rw [← h1]
  exact pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero

noncomputable def Kf (h : Lp ℂ 2 muE) (s : ℝ) : ℂ :=
  ∫ t, (starRingEnd ℂ) (h t) * Complex.exp (-(Complex.I * s * t)) ∂muE

lemma Lp_integrable (h : Lp ℂ 2 muE) : Integrable (fun t => h t) muE :=
  (Lp.memLp h).integrable (by norm_num)

lemma Kf_cont (h : Lp ℂ 2 muE) : Continuous (Kf h) := by
  unfold Kf
  apply continuous_of_dominated (bound := fun t => ‖h t‖)
  · intro s
    exact ((Lp.aestronglyMeasurable h).star).mul (by fun_prop)
  · intro s
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_mul, norm_kern, mul_one]
    simp
  · exact (Lp_integrable h).norm
  · refine Filter.Eventually.of_forall (fun t => ?_)
    fun_prop

lemma orth_integral {R : ℝ} {h : Lp ℂ 2 muE} (hh : h ∈ (Wsub R)ᗮ) {g : ℝ → ℂ} (hg : Adm R g) :
    ∫ s, g s * Kf h s = 0 := by
  obtain ⟨x, hxW, hx⟩ := exists_mem_Wsub hg
  have h1 : inner ℂ x h = 0 := (Submodule.mem_orthogonal _ _).1 hh x hxW
  rw [L2.inner_def] at h1
  have h2 : ∫ t, (starRingEnd ℂ) (h t) * Psi g t ∂muE = 0 := by
    have h3 : (fun t => inner ℂ ((x : ℝ → ℂ) t) (h t)) =ᵐ[muE]
        fun t => (starRingEnd ℂ) ((starRingEnd ℂ) (h t) * Psi g t) := by
      filter_upwards [hx] with t ht
      rw [ht]
      simp [RCLike.inner_apply, mul_comm]
    rw [integral_congr_ae h3, integral_conj] at h1
    simpa using h1
  have hint : Integrable (Function.uncurry fun (t s : ℝ) =>
      (starRingEnd ℂ) (h t) * (g s * Complex.exp (-(Complex.I * s * t)))) (muE.prod volume) := by
    have hb : Integrable (fun z : ℝ × ℝ => ‖h z.1‖ * ‖g z.2‖) (muE.prod volume) :=
      Integrable.mul_prod (Lp_integrable h).norm hg.1.norm
    refine hb.mono' ?_ ?_
    · have a1 : AEStronglyMeasurable (fun z : ℝ × ℝ => (starRingEnd ℂ) (h z.1)) (muE.prod volume) :=
        ((Lp.aestronglyMeasurable h).star).comp_fst
      have a2 : AEStronglyMeasurable (fun z : ℝ × ℝ => g z.2) (muE.prod volume) :=
        hg.1.aestronglyMeasurable.comp_snd
      exact a1.mul (a2.mul (by fun_prop))
    · filter_upwards with z
      simp [Function.uncurry, norm_kern]
  have hswap := integral_integral_swap hint
  calc ∫ s, g s * Kf h s
      = ∫ s, ∫ t, (starRingEnd ℂ) (h t) * (g s * Complex.exp (-(Complex.I * s * t))) ∂muE := by
        congr 1
        ext s
        unfold Kf
        rw [← integral_const_mul]
        congr 1
        ext t
        ring
    _ = ∫ t, ∫ s, (starRingEnd ℂ) (h t) * (g s * Complex.exp (-(Complex.I * s * t))) ∂volume ∂muE :=
        hswap.symm
    _ = ∫ t, (starRingEnd ℂ) (h t) * Psi g t ∂muE := by
        congr 1
        ext t
        unfold Psi
        rw [integral_const_mul]
    _ = 0 := h2

lemma Kf_zero_Icc {R : ℝ} (hR : 0 < R) {h : Lp ℂ 2 muE} (hh : h ∈ (Wsub R)ᗮ) :
    ∀ s ∈ Icc (-R) R, Kf h s = 0 := by
  have hcont := Kf_cont h
  have hcc : Continuous (fun s => (starRingEnd ℂ) (Kf h s)) := Complex.continuous_conj.comp hcont
  have hadm : Adm R ((Icc (-R) R).indicator (fun s => (starRingEnd ℂ) (Kf h s))) :=
    ⟨(integrable_indicator_iff measurableSet_Icc).2 hcc.continuousOn.integrableOn_Icc,
      fun s hs => indicator_of_notMem hs _⟩
  have h1 := orth_integral hh hadm
  have h2 : ∫ s in Icc (-R) R, ((‖Kf h s‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [← h1, ← integral_indicator measurableSet_Icc]
    congr 1
    ext s
    by_cases hs : s ∈ Icc (-R) R
    · simp [indicator_of_mem hs, Complex.conj_mul']
    · simp [indicator_of_notMem hs]
  have h3 : ∫ s in Icc (-R) R, ‖Kf h s‖ ^ 2 = 0 := by
    have := integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Icc (-R) R)) (f := fun s => ‖Kf h s‖ ^ 2)
    have h6 : ((∫ s in Icc (-R) R, ‖Kf h s‖ ^ 2 : ℝ) : ℂ) = 0 := this.symm.trans h2
    exact_mod_cast h6
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (-R) R)] fun s => ‖Kf h s‖ ^ 2 :=
    Filter.Eventually.of_forall (fun s => by positivity)
  have hii : IntegrableOn (fun s => ‖Kf h s‖ ^ 2) (Icc (-R) R) :=
    (hcont.norm.pow 2).continuousOn.integrableOn_Icc
  have h4 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn hii).1 h3
  have h5 : Kf h =ᵐ[volume.restrict (Icc (-R) R)] fun _ => 0 := by
    filter_upwards [h4] with s hs
    simpa using hs
  intro s hs
  have hne : (-R) ≠ R := by linarith
  exact Measure.eqOn_Icc_of_ae_eq (μ := volume) hne h5 hcont.continuousOn continuousOn_const hs

lemma integrable_muE_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E) :
    Integrable F muE ↔ Integrable (fun t => Real.exp (-t) • F t) (volume.restrict (Ioi (0 : ℝ))) := by
  unfold muE
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  simp [ENNReal.toReal_ofReal, Real.exp_nonneg]

lemma memLp_psi : MemLp (fun a : ℝ => a * Real.exp (a / 4)) 2 muE := by
  have hm : AEStronglyMeasurable (fun a : ℝ => a * Real.exp (a / 4)) muE :=
    (by fun_prop : Continuous fun a : ℝ => a * Real.exp (a / 4)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm, integrable_muE_iff]
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine h1.congr_fun (fun a ha => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast, mul_pow, ← Real.exp_nat_mul]
  rw [← mul_assoc, mul_comm (Real.exp (-a)), mul_assoc, ← Real.exp_add]
  ring_nf

noncomputable def Kc (h : Lp ℂ 2 muE) (z : ℂ) : ℂ :=
  ∫ t, (starRingEnd ℂ) (h t) * Complex.exp (-(Complex.I * z * t)) ∂muE

lemma ae_pos_muE : ∀ᵐ t ∂muE, t ∈ Ioi (0 : ℝ) :=
  muE_ac.ae_le (ae_restrict_mem measurableSet_Ioi)

lemma memLp_exp4 : MemLp (fun a : ℝ => Real.exp (a / 4)) 2 muE := by
  have hm : AEStronglyMeasurable (fun a : ℝ => Real.exp (a / 4)) muE :=
    (by fun_prop : Continuous fun a : ℝ => Real.exp (a / 4)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm, integrable_muE_iff]
  have h1 := exp_neg_integrableOn_Ioi (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  refine h1.congr_fun (fun a ha => ?_) measurableSet_Ioi
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  ring_nf

lemma Kc_hasDerivAt (h : Lp ℂ 2 muE) {z0 : ℂ} (hz0 : |z0.im| < 1 / 4) :
    HasDerivAt (Kc h) (∫ t, (starRingEnd ℂ) (h t) * (-(Complex.I * t) * Complex.exp (-(Complex.I * z0 * t))) ∂muE) z0 := by
  have hU : {z : ℂ | |z.im| < 1 / 4} ∈ nhds z0 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds hz0
  have hbd : Integrable (fun a : ℝ => ‖h a‖ * (a * Real.exp (a / 4))) muE :=
    MemLp.integrable_mul (p := 2) (q := 2) (Lp.memLp h).norm memLp_psi
  have hbd2 : Integrable (fun a : ℝ => ‖h a‖ * Real.exp (a / 4)) muE :=
    MemLp.integrable_mul (p := 2) (q := 2) (Lp.memLp h).norm memLp_exp4
  have hnorm : ∀ (x : ℂ) (a : ℝ), ‖Complex.exp (-(Complex.I * x * a))‖ = Real.exp (a * x.im) := by
    intro x a
    rw [Complex.norm_exp]
    congr 1
    simp [mul_comm]
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := muE)
    (F := fun (z : ℂ) (t : ℝ) => (starRingEnd ℂ) (h t) * Complex.exp (-(Complex.I * z * t)))
    (F' := fun (z : ℂ) (t : ℝ) => (starRingEnd ℂ) (h t) * (-(Complex.I * t) * Complex.exp (-(Complex.I * z * t))))
    (bound := fun a => ‖h a‖ * (a * Real.exp (a / 4))) (s := {z : ℂ | |z.im| < 1 / 4}) (x₀ := z0) hU
    ?_ ?_ ?_ ?_ hbd ?_
  · exact this.2
  · exact Filter.Eventually.of_forall (fun z =>
      ((Lp.aestronglyMeasurable h).star).mul (by fun_prop))
  · refine hbd2.mono' (((Lp.aestronglyMeasurable h).star).mul (by fun_prop)) ?_
    filter_upwards [ae_pos_muE] with a ha
    rw [norm_mul, hnorm, Complex.norm_conj]
    gcongr
    have h1 : z0.im < 1 / 4 := (abs_lt.1 hz0).2
    have h2 : 0 < a := ha
    nlinarith
  · exact ((Lp.aestronglyMeasurable h).star).mul (by fun_prop)
  · filter_upwards [ae_pos_muE] with a ha x hx
    rw [norm_mul, norm_mul, hnorm, Complex.norm_conj]
    have h2 : 0 < a := ha
    have h3 : ‖-(Complex.I * (a : ℂ))‖ = a := by
      simp [abs_of_pos h2]
    rw [h3]
    have h1 : x.im < 1 / 4 := (abs_lt.1 hx).2
    gcongr
    nlinarith
  · refine Filter.Eventually.of_forall (fun a x _ => ?_)
    have h1 : HasDerivAt (fun z : ℂ => -(Complex.I * z * (a : ℂ))) (-(Complex.I * a)) x := by
      have h0 : HasDerivAt (fun z : ℂ => Complex.I * z * (a : ℂ)) (Complex.I * a) x := by
        have := ((hasDerivAt_id x).const_mul Complex.I).mul_const (a : ℂ)
        simpa using this
      exact h0.neg
    exact (h1.cexp.const_mul ((starRingEnd ℂ) (h a))).congr_deriv (by ring)

lemma Kf_zero_all {R : ℝ} (hR : 0 < R) {h : Lp ℂ 2 muE} (hh : h ∈ (Wsub R)ᗮ) (s : ℝ) :
    Kf h s = 0 := by
  set U : Set ℂ := Complex.im ⁻¹' Ioo (-(1 / 4) : ℝ) (1 / 4) with hUdef
  have hUo : IsOpen U := isOpen_Ioo.preimage Complex.continuous_im
  have hUc : Convex ℝ U := (convex_Ioo _ _).linear_preimage Complex.imLm
  have hmem : ∀ z : ℂ, z ∈ U ↔ |z.im| < 1 / 4 := by
    intro z
    simp [hUdef, abs_lt]
  have hd : DifferentiableOn ℂ (Kc h) U := fun z hz =>
    (Kc_hasDerivAt h ((hmem z).1 hz)).differentiableAt.differentiableWithinAt
  have han := hd.analyticOnNhd hUo
  have h0U : (0 : ℂ) ∈ U := (hmem 0).2 (by simp)
  have hfr : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, Kc h z = 0 := by
    have ht : Filter.Tendsto (fun n : ℕ => ((R * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) Filter.atTop
        (nhdsWithin (0 : ℂ) {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Filter.Eventually.of_forall (fun n => ?_)⟩
      · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
        rw [mul_zero] at this
        have h2 := (Complex.continuous_ofReal.tendsto 0).comp this
        simp only [Complex.ofReal_zero] at h2
        exact h2
      · have : 0 < R * (1 / ((n : ℝ) + 1)) := by positivity
        simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
        exact this.ne'
    refine ht.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall (fun n => ?_)))
    have hn : 0 < R * (1 / ((n : ℝ) + 1)) := by positivity
    have hle : R * (1 / ((n : ℝ) + 1)) ≤ R := by
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    exact Kf_zero_Icc hR hh _ ⟨by linarith, hle⟩
  have hz := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hUc.isPreconnected h0U hfr
  have hsU : (s : ℂ) ∈ U := (hmem _).2 (by simp)
  exact hz hsU

lemma orth_zero {R : ℝ} (hR : 0 < R) {h : Lp ℂ 2 muE} (hh : h ∈ (Wsub R)ᗮ) : h = 0 := by
  have hc : Integrable (fun t => (starRingEnd ℂ) (h t)) muE := (Lp_integrable h).norm.mono' ((Lp.aestronglyMeasurable h).star)
      (Filter.Eventually.of_forall (fun t => by simp))
  have hc' := (integrable_muE_iff _).1 hc
  set u : ℝ → ℂ := (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t) • (starRingEnd ℂ) (h t)) with hu
  have hui : Integrable u := (integrable_indicator_iff measurableSet_Ioi).2 hc'
  have hF : ∀ w : ℝ, 𝓕 u w = 0 := by
    intro w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 := Kf_zero_all hR hh (2 * Real.pi * w)
    unfold Kf at h1
    rw [integral_muE] at h1
    rw [← h1, hu, ← integral_indicator measurableSet_Ioi]
    congr 1
    ext v
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hv, indicator_of_mem hv]
      have e : ((-2 * Real.pi * v * w : ℝ) : ℂ) * Complex.I
          = -(Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (v : ℂ)) := by
        push_cast; ring
      rw [e, Complex.real_smul, Complex.real_smul, smul_eq_mul]
      ring
    · simp [indicator_of_notMem hv]
  have hu0 := ae_zero_of_fourier_zero hui hF
  have h2 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), (h : ℝ → ℂ) t = 0 := by
    filter_upwards [ae_restrict_of_ae hu0, ae_restrict_mem measurableSet_Ioi] with t ht1 ht2
    rw [hu, indicator_of_mem ht2] at ht1
    simpa [Real.exp_ne_zero] using ht1
  exact (Lp.eq_zero_iff_ae_eq_zero).2 (muE_ac.ae_le h2)

lemma dense_Wsub (R : ℝ) (hR : 0 < R) : (Wsub R).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  exact fun h hh => orth_zero hR hh

lemma main_aux : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f → ∀ R : ℝ, 0 < R →
    ∀ ε : ℝ, 0 < ε →
    ∃ g : ℝ → ℂ, MeasureTheory.Integrable g ∧ (∀ s : ℝ, s ∉ Set.Icc (-R) R → g s = 0) ∧
      MeasureTheory.IntegrableOn
        (fun t : ℝ => ‖(f t : ℂ) - ∫ s, g s * Complex.exp (-(Complex.I * s * t))‖ ^ 2 * Real.exp (-t))
        (Set.Ioi (0 : ℝ)) ∧
      ∫ t in Set.Ioi (0 : ℝ),
        ‖(f t : ℂ) - ∫ s, g s * Complex.exp (-(Complex.I * s * t))‖ ^ 2 * Real.exp (-t) < ε ^ 2 := by
  intro f hf hc R hR ε hε
  have hfc : Continuous f := hf.continuous
  obtain ⟨C, hC⟩ := hfc.bounded_above_of_compact_support hc
  have hFc : Continuous (fun t : ℝ => (f t : ℂ)) := Complex.continuous_ofReal.comp hfc
  have hF : MemLp (fun t : ℝ => (f t : ℂ)) 2 muE :=
    MemLp.of_bound hFc.aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun t => by simpa using hC t))
  obtain ⟨g, hg, hlt⟩ := approx_of_dense (dense_Wsub R hR) hF hε
  have hPc := Psi_cont hg.1
  have hcont : Continuous (fun t : ℝ => ‖(f t : ℂ) - Psi g t‖ ^ 2) := by fun_prop
  have hint : IntegrableOn (fun t : ℝ => ‖(f t : ℂ) - Psi g t‖ ^ 2 * Real.exp (-t)) (Ioi (0 : ℝ)) := by
    refine Integrable.mono' (((integrableOn_exp_neg_Ioi (0 : ℝ)).const_mul ((C + ∫ s, ‖g s‖) ^ 2)))
      (hcont.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖(f t : ℂ) - Psi g t‖ ≤ C + ∫ s, ‖g s‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (Psi_bound g t))
      simpa using hC t
    gcongr
  refine ⟨g, hg.1, hg.2, hint, ?_⟩
  rw [integral_muE] at hlt
  simp only [smul_eq_mul] at hlt
  simp_rw [mul_comm (Real.exp _)] at hlt
  exact hlt

theorem OMA.solution : type_of% @OMA.S_mo_111445.main := main_aux
