import OMAStatements.S_mo_312310

open OMA.S_mo_312310

lemma holo_aux (ψ : ℝ → ℝ → ℂ) (hψ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ψ))
    (heq : ∀ t x, deriv (fun s => ψ s x) t = Complex.I * deriv (ψ t) x) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => ψ w.im w.re) z := by
  set G : ℝ × ℝ → ℂ := Function.uncurry ψ with hG
  set p : ℝ × ℝ := (z.im, z.re) with hp
  have hGd : DifferentiableAt ℝ G p := hψ.differentiable (by simp) p
  set L : ℝ × ℝ →L[ℝ] ℂ := fderiv ℝ G p with hL
  have hLd : HasFDerivAt G L p := hGd.hasFDerivAt
  let φ : ℂ →L[ℝ] ℝ × ℝ := Complex.imCLM.prod Complex.reCLM
  have hφ : HasFDerivAt φ φ z := φ.hasFDerivAt
  have hFd : HasFDerivAt (fun w : ℂ => ψ w.im w.re) (L.comp φ) z := by
    have := HasFDerivAt.comp z (g := G) (f := φ) hLd hφ
    exact this
  have h1 : L (1, 0) = Complex.I * L (0, 1) := by
    have e1 : HasDerivAt (fun s : ℝ => (s, z.re)) ((1 : ℝ), (0 : ℝ)) z.im :=
      (hasDerivAt_id z.im).prodMk (hasDerivAt_const _ _)
    have e2 : HasDerivAt (fun s : ℝ => ψ s z.re) (L (1, 0)) z.im :=
      HasFDerivAt.comp_hasDerivAt (l := G) z.im hLd e1
    have e3 : HasDerivAt (fun y : ℝ => ψ z.im y) (L (0, 1)) z.re := by
      have e4 : HasDerivAt (fun s : ℝ => (z.im, s)) ((0 : ℝ), (1 : ℝ)) z.re :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id z.re)
      exact HasFDerivAt.comp_hasDerivAt (l := G) z.re hLd e4
    rw [← e2.deriv, ← e3.deriv]
    exact heq z.im z.re
  have hdiff : DifferentiableAt ℝ (fun w : ℂ => ψ w.im w.re) z := hFd.differentiableAt
  rw [differentiableAt_iff_restrictScalars ℝ hdiff]
  refine ⟨(1 : ℂ →L[ℂ] ℂ).smulRight (L (0, 1)), ?_⟩
  rw [hFd.fderiv]
  ext h
  have hh : ((h.im, h.re) : ℝ × ℝ) = h.im • ((1 : ℝ), (0 : ℝ)) + h.re • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self, φ,
    ContinuousLinearMap.prod_apply, Complex.imCLM_apply, Complex.reCLM_apply, smul_eq_mul]
  rw [hh, map_add, map_smul, map_smul, h1, Complex.real_smul, Complex.real_smul]
  linear_combination (L (0, 1)) * (Complex.re_add_im h).symm

theorem OMA.solution : type_of% @OMA.S_mo_312310.main := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x => ((b x : ℝ) : ℂ), ?_, ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp b.contDiff
  · exact b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  · intro ψ hψ h0 heq
    have hd : Differentiable ℂ (fun w : ℂ => ψ w.im w.re) := fun z => holo_aux ψ hψ heq z
    have han : AnalyticOnNhd ℂ (fun w : ℂ => ψ w.im w.re) Set.univ :=
      hd.differentiableOn.analyticOnNhd isOpen_univ
    have hfr : ∃ᶠ w in nhdsWithin (3 : ℂ) {3}ᶜ, ψ w.im w.re = 0 := by
      have hev : ∀ᶠ x : ℝ in nhdsWithin (3 : ℝ) {3}ᶜ, ψ ((x : ℂ).im) ((x : ℂ).re) = 0 := by
        have hmem : Set.Ioo (5 / 2 : ℝ) (7 / 2) ∈ nhds (3 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
        filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with x hx
        have h1 := h0 x
        simp only [Complex.ofReal_im, Complex.ofReal_re]
        rw [h1]
        have : b x = 0 := by
          apply Function.notMem_support.mp
          rw [b.support_eq]
          simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, not_lt]
          show (2 : ℝ) ≤ |x|
          rw [abs_of_pos (by linarith [hx.1])]
          linarith [hx.1]
        simp [this]
      have ht : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin (3 : ℝ) {3}ᶜ) (nhdsWithin (3 : ℂ) {3}ᶜ) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhds (3 : ℝ)) (nhds ((3 : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto
          simpa using this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx
          intro hx2
          apply hx
          have : (x : ℂ) = ((3 : ℝ) : ℂ) := by simpa using hx2
          exact_mod_cast this
      exact ht.frequently hev.frequently
    have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (3 : ℂ)) hfr
    have h00 := hzero (Set.mem_univ (0 : ℂ))
    simp only [Pi.zero_apply, Complex.zero_im, Complex.zero_re, h0] at h00
    have : b 0 = 1 := b.one_of_mem_closedBall (by simp [b])
    simp [this] at h00
