import OMAStatements.S_mo_3522

open OMA.S_mo_3522 MeasureTheory ENNReal NNReal
open scoped FourierTransform ComplexConjugate ContDiff

section helpers

abbrev V2 := EuclideanSpace ℝ (Fin 2)

lemma holder_int {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {w u : V2 → ℂ}
    (hw : AEStronglyMeasurable w volume) (hu : AEStronglyMeasurable u volume)
    (hwf : eLpNorm w q volume ≠ ⊤) (huf : eLpNorm u p volume ≠ ⊤) :
    ‖∫ x, w x * u x‖ ≤ (eLpNorm w q volume).toReal * (eLpNorm u p volume).toReal := by
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p) (r := 1) hu hw
  rw [eLpNorm_one_eq_lintegral_enorm] at h1
  have hfin : eLpNorm w q volume * eLpNorm u p volume ≠ ⊤ := ENNReal.mul_ne_top hwf huf
  calc ‖∫ x, w x * u x‖ ≤ ∫ x, ‖w x * u x‖ := norm_integral_le_integral_norm _
    _ = (∫⁻ x, ‖w x * u x‖ₑ).toReal := integral_norm_eq_lintegral_enorm (hw.mul hu)
    _ ≤ (eLpNorm w q volume * eLpNorm u p volume).toReal := by
        apply ENNReal.toReal_mono hfin
        simpa using h1
    _ = _ := ENNReal.toReal_mul

lemma pair_A (E : Set V2) (hE : MeasurableSet E) (f g : SchwartzMap V2 ℂ) :
    ∫ x, (𝓕⁻ (E.indicator (𝓕 (f : V2 → ℂ)))) x * conj (g x)
      = ∫ ξ in E, 𝓕 (f : V2 → ℂ) ξ * conj (𝓕 (g : V2 → ℂ) ξ) := by
  have hf1 : Integrable (𝓕 (f : V2 → ℂ)) volume := by
    have := SchwartzMap.integrable (μ := volume) (𝓕 f)
    simpa [SchwartzMap.fourier_coe] using this
  have hφ : Integrable (E.indicator (𝓕 (f : V2 → ℂ))) volume := hf1.indicator hE
  have key := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
    (L := innerₗ V2) (μ := volume) (ν := volume) Real.continuous_fourierChar
    continuous_inner (SchwartzMap.integrable (μ := volume) g) hφ
  have e1 : ∀ ξ, VectorFourier.fourierIntegral 𝐞 volume (innerₗ V2) (g : V2 → ℂ) ξ
      = 𝓕 (g : V2 → ℂ) ξ := fun ξ => rfl
  have e2 : ∀ x, VectorFourier.fourierIntegral 𝐞 volume (-(innerₗ V2).flip)
      (E.indicator (𝓕 (f : V2 → ℂ))) x = 𝓕⁻ (E.indicator (𝓕 (f : V2 → ℂ))) x := by
    intro x
    simp [Real.fourierInv_eq, VectorFourier.fourierIntegral]
  simp only [e1, e2] at key
  simp only [innerSL_apply_apply, RCLike.inner_apply] at key
  rw [← integral_indicator hE]
  rw [← key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ E <;> simp [Set.indicator, hx]

noncomputable def Tm (E : Set V2) (f : SchwartzMap V2 ℂ) : V2 → ℂ :=
  𝓕⁻ (E.indicator (𝓕 (f : V2 → ℂ)))

lemma pair_B (E : Set V2) (hE : MeasurableSet E) (f g : SchwartzMap V2 ℂ) :
    ∫ x, f x * conj (Tm E g x) = ∫ x, Tm E f x * conj (g x) := by
  have hA := pair_A E hE f g
  have hA' := pair_A E hE g f
  have h1 : ∫ x, f x * conj (Tm E g x) = conj (∫ x, Tm E g x * conj (f x)) := by
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  rw [h1]
  unfold Tm
  rw [hA, hA', ← integral_conj]
  refine setIntegral_congr_fun hE (fun x _ => ?_)
  simp [mul_comm]

lemma holder_integrable {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] {w u : V2 → ℂ}
    (hw : AEStronglyMeasurable w volume) (hu : AEStronglyMeasurable u volume)
    (hwf : eLpNorm w q volume ≠ ⊤) (huf : eLpNorm u p volume ≠ ⊤) :
    Integrable (fun x => w x * u x) volume := by
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p) (r := 1) hu hw
  rw [eLpNorm_one_eq_lintegral_enorm] at h1
  have hfin : eLpNorm w q volume * eLpNorm u p volume ≠ ⊤ := ENNReal.mul_ne_top hwf huf
  refine ⟨hw.mul hu, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt ?_ hfin.lt_top
  simpa using h1

lemma memLp_of_bdd_supp (r : ℝ≥0∞) {f : V2 → ℂ} (hf : Measurable f) (M R : ℝ)
    (hM : ∀ x, ‖f x‖ ≤ M) (hs : ∀ x, x ∉ Metric.closedBall (0 : V2) R → f x = 0) :
    MemLp f r volume := by
  have h1 : f = (Metric.closedBall (0 : V2) R).indicator f := by
    ext x
    by_cases hx : x ∈ Metric.closedBall (0 : V2) R
    · simp [hx]
    · simp [hx, hs x hx]
  rw [h1, memLp_indicator_iff_restrict Metric.isClosed_closedBall.measurableSet]
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : V2) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

lemma extend_test {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : p ≠ ⊤)
    (h : V2 → ℂ) (hc : Continuous h) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ g : SchwartzMap V2 ℂ, ‖∫ x, h x * conj (g x)‖ ≤ K * (eLpNorm g p volume).toReal)
    (R M : ℝ) (g0 : V2 → ℂ) (hg0m : Measurable g0) (hM : ∀ x, ‖g0 x‖ ≤ M)
    (hs : ∀ x, x ∉ Metric.closedBall (0 : V2) R → g0 x = 0) :
    ‖∫ x, h x * conj (g0 x)‖ ≤ K * (eLpNorm g0 p volume).toReal := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := ENNReal.HolderConjugate.one_le p q
  have hg0mem : MemLp g0 p volume := memLp_of_bdd_supp p hg0m M R hM hs
  set R' := max R 1 with hR'def
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let ψ : ContDiffBump (0 : V2) := ⟨R', R' + 1, hR', by linarith⟩
  have hψ1 : ∀ x, (ψ x : ℂ) * g0 x = g0 x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : V2) R
    · have : x ∈ Metric.closedBall (0 : V2) ψ.rIn :=
        Metric.closedBall_subset_closedBall (le_max_left _ _) hx
      rw [ψ.one_of_mem_closedBall this]
      simp
    · rw [hs x hx, mul_zero]
  set S : Set V2 := Metric.closedBall (0 : V2) (R' + 1) with hS
  have hψS : ∀ x, x ∉ S → ψ x = 0 := by
    intro x hx
    apply ψ.zero_of_le_dist
    simp only [hS, Metric.mem_closedBall, not_le, dist_zero_right] at hx
    simp only [dist_zero_right]
    exact hx.le
  have hRS : Metric.closedBall (0 : V2) R ⊆ S :=
    Metric.closedBall_subset_closedBall (by have := le_max_left R 1; linarith)
  set w : V2 → ℂ := S.indicator h with hw
  have hwm : Measurable w := hc.measurable.indicator Metric.isClosed_closedBall.measurableSet
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V2) (R' + 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hwb : ∀ x, ‖w x‖ ≤ |C| := by
    intro x
    by_cases hx : x ∈ S
    · simp only [hw, Set.indicator_of_mem hx]
      exact (hC x hx).trans (le_abs_self C)
    · simp only [hw, Set.indicator_of_notMem hx, norm_zero]
      exact abs_nonneg C
  have hwind : ∀ x, x ∉ S → w x = 0 := fun x hx => by
    simp only [hw]; exact Set.indicator_of_notMem hx _
  have hwL : MemLp w q volume := memLp_of_bdd_supp q hwm |C| (R' + 1) hwb hwind
  have key : ∀ ε : ℝ, 0 < ε → ‖∫ x, h x * conj (g0 x)‖
      ≤ K * ((eLpNorm g0 p volume).toReal + ε) + (eLpNorm w q volume).toReal * ε := by
    intro ε hε
    obtain ⟨g, hgc, hgd, hgn⟩ := hg0mem.exist_eLpNorm_sub_le hp hp1 hε
    have hGc : HasCompactSupport (fun x => (ψ x : ℂ) * g x) := hgc.mul_left
    have hGd : ContDiff ℝ ∞ (fun x => (ψ x : ℂ) * g x) :=
      (Complex.ofRealCLM.contDiff.comp ψ.contDiff).mul hgd
    set Gs : SchwartzMap V2 ℂ := hGc.toSchwartzMap hGd with hGs
    have hGsx : ∀ x, Gs x = (ψ x : ℂ) * g x := fun x => rfl
    have hGL : MemLp (fun x => (ψ x : ℂ) * g x) p volume :=
      hGd.continuous.memLp_of_hasCompactSupport hGc
    have hgL : MemLp g p volume := hgd.continuous.memLp_of_hasCompactSupport hgc
    have hd1 : eLpNorm ((fun x => (ψ x : ℂ) * g x) - g0) p volume ≤ ENNReal.ofReal ε := by
      refine le_trans (eLpNorm_mono (g := g0 - g) (fun x => ?_)) hgn
      have e1 : ((fun x => (ψ x : ℂ) * g x) - g0) x = (ψ x : ℂ) * (g x - g0 x) := by
        simp only [Pi.sub_apply]
        have := hψ1 x
        rw [mul_sub, this]
      rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ψ.nonneg]
      simp only [Pi.sub_apply]
      rw [norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) ψ.le_one
    have hd1' : eLpNorm (g0 - fun x => (ψ x : ℂ) * g x) p volume ≤ ENNReal.ofReal ε := by
      rw [eLpNorm_sub_comm]; exact hd1
    have hd2 : eLpNorm (fun x => (ψ x : ℂ) * g x) p volume
        ≤ eLpNorm g0 p volume + ENNReal.ofReal ε := by
      have : (fun x => (ψ x : ℂ) * g x) = g0 + ((fun x => (ψ x : ℂ) * g x) - g0) := by
        ext x; simp
      rw [this]
      refine (eLpNorm_add_le hg0mem.1 (hGL.1.sub hg0mem.1) hp1).trans ?_
      gcongr
    have hfin1 : eLpNorm g0 p volume ≠ ⊤ := hg0mem.eLpNorm_lt_top.ne
    have hfinG : eLpNorm (fun x => (ψ x : ℂ) * g x) p volume ≠ ⊤ := hGL.eLpNorm_lt_top.ne
    have hd3 : (eLpNorm (fun x => (ψ x : ℂ) * g x) p volume).toReal
        ≤ (eLpNorm g0 p volume).toReal + ε := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin1, ENNReal.ofReal_ne_top⟩) hd2
      rwa [ENNReal.toReal_add hfin1 ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hε.le] at this
    -- the two pairings
    have hg0s' : ∀ x, x ∉ S → g0 x = 0 := fun x hx => hs x (fun hx' => hx (hRS hx'))
    have hGs' : ∀ x, x ∉ S → (ψ x : ℂ) * g x = 0 := fun x hx => by simp [hψS x hx]
    have hh0 : ∀ x, h x * conj (g0 x) = w x * conj (g0 x) := by
      intro x
      by_cases hx : x ∈ S
      · simp [hw, hx]
      · simp [hg0s' x hx]
    have hhG : ∀ x, h x * conj ((ψ x : ℂ) * g x) = w x * conj ((ψ x : ℂ) * g x) := by
      intro x
      by_cases hx : x ∈ S
      · simp [hw, hx]
      · simp [hGs' x hx]
    have hcg0 : MemLp (fun x => conj (g0 x)) p volume := hg0mem.star
    have hcG : MemLp (fun x => conj ((ψ x : ℂ) * g x)) p volume := hGL.star
    have hI0 : Integrable (fun x => w x * conj (g0 x)) volume :=
      holder_integrable hwL.1 hcg0.1 hwL.eLpNorm_lt_top.ne hcg0.eLpNorm_lt_top.ne
    have hIG : Integrable (fun x => w x * conj ((ψ x : ℂ) * g x)) volume :=
      holder_integrable hwL.1 hcG.1 hwL.eLpNorm_lt_top.ne hcG.eLpNorm_lt_top.ne
    have hdiff : (∫ x, h x * conj (g0 x)) - (∫ x, h x * conj ((ψ x : ℂ) * g x))
        = ∫ x, w x * conj (g0 x - (ψ x : ℂ) * g x) := by
      simp_rw [hh0, hhG]
      rw [← integral_sub hI0 hIG]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [mul_sub]
    have hcd : MemLp (fun x => conj (g0 x - (ψ x : ℂ) * g x)) p volume :=
      (hg0mem.sub hGL).star
    have hH := holder_int (p := p) (q := q) hwL.1 hcd.1 hwL.eLpNorm_lt_top.ne
      hcd.eLpNorm_lt_top.ne
    have hnorm : (eLpNorm (fun x => conj (g0 x - (ψ x : ℂ) * g x)) p volume).toReal ≤ ε := by
      have e : eLpNorm (fun x => conj (g0 x - (ψ x : ℂ) * g x)) p volume
          = eLpNorm (g0 - fun x => (ψ x : ℂ) * g x) p volume := eLpNorm_conj _ _ _
      rw [e]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd1'
      rwa [ENNReal.toReal_ofReal hε.le] at this
    have hK' := hK Gs
    have hGsfun : ∀ x, h x * conj (Gs x) = h x * conj ((ψ x : ℂ) * g x) := fun x => rfl
    simp_rw [hGsfun] at hK'
    have hGLs : (eLpNorm (⇑Gs) p volume) = eLpNorm (fun x => (ψ x : ℂ) * g x) p volume := rfl
    rw [hGLs] at hK'
    have hA : ‖∫ x, h x * conj (g0 x)‖ ≤ ‖∫ x, h x * conj ((ψ x : ℂ) * g x)‖
        + ‖∫ x, w x * conj (g0 x - (ψ x : ℂ) * g x)‖ := by
      rw [← hdiff]
      exact norm_le_norm_add_norm_sub' _ _
    have hB : ‖∫ x, w x * conj (g0 x - (ψ x : ℂ) * g x)‖
        ≤ (eLpNorm w q volume).toReal * ε :=
      hH.trans (mul_le_mul_of_nonneg_left hnorm ENNReal.toReal_nonneg)
    have hC' : K * (eLpNorm (fun x => (ψ x : ℂ) * g x) p volume).toReal
        ≤ K * ((eLpNorm g0 p volume).toReal + ε) := mul_le_mul_of_nonneg_left hd3 hK0
    linarith
  have hfin : ∀ ε : ℝ, 0 < ε → ‖∫ x, h x * conj (g0 x)‖
      ≤ K * (eLpNorm g0 p volume).toReal + ε := by
    intro ε hε
    have hpos : 0 < K + (eLpNorm w q volume).toReal + 1 := by
      have := ENNReal.toReal_nonneg (a := eLpNorm w q volume)
      linarith
    have := key (ε / (K + (eLpNorm w q volume).toReal + 1)) (by positivity)
    refine this.trans ?_
    have e : K * ((eLpNorm g0 p volume).toReal + ε / (K + (eLpNorm w q volume).toReal + 1))
        + (eLpNorm w q volume).toReal * (ε / (K + (eLpNorm w q volume).toReal + 1))
        = K * (eLpNorm g0 p volume).toReal
          + (K + (eLpNorm w q volume).toReal) * (ε / (K + (eLpNorm w q volume).toReal + 1)) := by
      ring
    rw [e]
    have : (K + (eLpNorm w q volume).toReal) * (ε / (K + (eLpNorm w q volume).toReal + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      nlinarith
    linarith
  exact le_of_forall_pos_le_add hfin

lemma real_conj {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    1 < p.toReal ∧ 1 < q.toReal ∧ p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
  have hp1 : p ≠ 1 := fun h1 => hq ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).2 h1)
  have hq1 : q ≠ 1 := fun h1 => hp ((ENNReal.HolderConjugate.eq_top_iff_eq_one p q).2 h1)
  have hp1' : 1 < p := lt_of_le_of_ne (ENNReal.HolderConjugate.one_le p q) (Ne.symm hp1)
  have hq1' : 1 < q := lt_of_le_of_ne (ENNReal.HolderConjugate.one_le q p) (Ne.symm hq1)
  refine ⟨?_, ?_, ?_⟩
  · exact (ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hp hp1')
  · exact (ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hq hq1')
  · have h := ENNReal.HolderConjugate.inv_add_inv_eq_one p q
    have h2 := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 (ENNReal.HolderConjugate.ne_zero p q))
      (ENNReal.inv_ne_top.2 (ENNReal.HolderConjugate.ne_zero q p)), ENNReal.toReal_inv,
      ENNReal.toReal_inv] at h2
    simpa using h2

lemma local_bound {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (h : V2 → ℂ) (hc : Continuous h) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ g : SchwartzMap V2 ℂ, ‖∫ x, h x * conj (g x)‖ ≤ K * (eLpNorm g p volume).toReal)
    (R : ℝ) :
    ∫ x in Metric.closedBall (0 : V2) R, ‖h x‖ ^ q.toReal ≤ K ^ q.toReal := by
  obtain ⟨hP, hQ, hPQ⟩ := real_conj (p := p) (q := q) hp hq
  set P := p.toReal with hPdef
  set Q := q.toReal with hQdef
  set B := Metric.closedBall (0 : V2) R with hB
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : V2) R).exists_bound_of_continuousOn hc.continuousOn
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set g0 : V2 → ℂ := B.indicator (fun x => ((‖h x‖ ^ (Q - 2) : ℝ) : ℂ) * h x) with hg0
  have hg0n : ∀ x, ‖g0 x‖ = B.indicator (fun x => ‖h x‖ ^ (Q - 1)) x := by
    intro x
    by_cases hx : x ∈ B
    · simp only [hg0, Set.indicator_of_mem hx]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases h0 : ‖h x‖ = 0
      · rw [h0, mul_zero, Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_add_one h0]
        congr 1; ring
    · simp [hg0, hx]
  have hg0p : ∀ x, h x * conj (g0 x) = ((B.indicator (fun x => ‖h x‖ ^ Q) x : ℝ) : ℂ) := by
    intro x
    by_cases hx : x ∈ B
    · simp only [hg0, Set.indicator_of_mem hx]
      by_cases h0 : ‖h x‖ = 0
      · have : h x = 0 := norm_eq_zero.1 h0
        rw [this]; simp [Real.zero_rpow (show Q ≠ 0 by linarith)]
      · have hpos : 0 < ‖h x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_add hpos]
        congr 1; push_cast; ring
    · simp [hg0, hx]
  have hg0m : Measurable g0 := by
    refine Measurable.indicator ?_ hBm
    exact (Complex.measurable_ofReal.comp (hc.norm.measurable.pow_const _)).mul hc.measurable
  have hg0b : ∀ x, ‖g0 x‖ ≤ |C| ^ (Q - 1) := by
    intro x
    rw [hg0n x]
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx]
      exact Real.rpow_le_rpow (norm_nonneg _) ((hC x hx).trans (le_abs_self C)) (by linarith)
    · simp only [Set.indicator_of_notMem hx]
      exact Real.rpow_nonneg (abs_nonneg _) _
  have hg0s : ∀ x, x ∉ Metric.closedBall (0 : V2) R → g0 x = 0 := fun x hx => by
    simp only [hg0]; exact Set.indicator_of_notMem hx _
  have hext := extend_test (q := q) hp h hc K hK0 hK R _ g0 hg0m hg0b hg0s
  have hg0mem : MemLp g0 p volume := memLp_of_bdd_supp p hg0m _ R hg0b hg0s
  -- the left side is the local integral
  set J : ℝ := ∫ x in B, ‖h x‖ ^ Q with hJ
  have hJ0 : 0 ≤ J := setIntegral_nonneg hBm (fun x _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hlhs : ‖∫ x, h x * conj (g0 x)‖ = J := by
    simp_rw [hg0p]
    rw [integral_complex_ofReal, Complex.norm_real, integral_indicator hBm,
      Real.norm_of_nonneg hJ0]
  have hrhs : (eLpNorm g0 p volume).toReal = J ^ P⁻¹ := by
    rw [hg0mem.eLpNorm_eq_integral_rpow_norm (ENNReal.HolderConjugate.ne_zero p q) hp,
      ENNReal.toReal_ofReal]
    · congr 1
      rw [hJ, ← integral_indicator hBm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [hg0n]
      by_cases hx : x ∈ B
      · simp only [Set.indicator_of_mem hx]
        rw [← Real.rpow_mul (norm_nonneg _)]
        congr 1
        have : P⁻¹ + Q⁻¹ = 1 := hPQ
        field_simp at this
        nlinarith
      · simp only [Set.indicator_of_notMem hx]
        exact Real.zero_rpow (by linarith)
    · refine Real.rpow_nonneg (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) _
  rw [hlhs, hrhs] at hext
  -- algebra
  by_cases hJz : J = 0
  · rw [hJz]; exact Real.rpow_nonneg hK0 _
  · have hJpos : 0 < J := lt_of_le_of_ne hJ0 (Ne.symm hJz)
    have h1 : J ^ P⁻¹ * J ^ Q⁻¹ = J := by
      rw [← Real.rpow_add hJpos, hPQ, Real.rpow_one]
    have hpp : 0 < J ^ P⁻¹ := Real.rpow_pos_of_pos hJpos _
    have h2 : J ^ Q⁻¹ ≤ K := by
      have : J ^ P⁻¹ * J ^ Q⁻¹ ≤ J ^ P⁻¹ * K := by
        rw [h1]; linarith
      exact le_of_mul_le_mul_left this hpp
    calc J = (J ^ Q⁻¹) ^ Q := (Real.rpow_inv_rpow hJ0 (by linarith)).symm
      _ ≤ K ^ Q := Real.rpow_le_rpow (Real.rpow_nonneg hJ0 _) h2 (by linarith)

lemma norming {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (h : V2 → ℂ) (hc : Continuous h) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ g : SchwartzMap V2 ℂ, ‖∫ x, h x * conj (g x)‖ ≤ K * (eLpNorm g p volume).toReal) :
    eLpNorm h q volume ≤ ENNReal.ofReal K := by
  obtain ⟨hP, hQ, hPQ⟩ := real_conj (p := p) (q := q) hp hq
  have hQ0 : 0 < q.toReal := by linarith
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hloc := local_bound hp hq h hc K hK0 hK
  have hBm : ∀ n : ℕ, MeasurableSet (Metric.closedBall (0 : V2) (n : ℝ)) := fun n =>
    Metric.isClosed_closedBall.measurableSet
  have hint : ∫⁻ x, ‖h x‖ₑ ^ q.toReal ∂volume ≤ ENNReal.ofReal (K ^ q.toReal) := by
    have hmeas : Measurable fun x => ‖h x‖ₑ ^ q.toReal :=
      (hc.measurable.enorm).pow_const _
    have e1 : ∫⁻ x, ‖h x‖ₑ ^ q.toReal ∂volume
        = ⨆ n : ℕ, ∫⁻ x, (Metric.closedBall (0 : V2) (n : ℝ)).indicator
            (fun x => ‖h x‖ₑ ^ q.toReal) x ∂volume := by
      rw [← lintegral_iSup (fun n => hmeas.indicator (hBm n))]
      · congr 1; ext x
        apply le_antisymm
        · obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
          refine le_iSup_of_le n ?_
          rw [Set.indicator_of_mem (by simpa using hn)]
        · exact iSup_le fun n => Set.indicator_le_self _ _ x
      · intro m n hmn x
        exact Set.indicator_le_indicator_of_subset
          (Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)) (fun _ => bot_le) x
    rw [e1]
    refine iSup_le fun n => ?_
    rw [lintegral_indicator (hBm n)]
    have hcont : Continuous fun x => ‖h x‖ ^ q.toReal :=
      hc.norm.rpow_const (fun _ => Or.inr hQ0.le)
    have hI : IntegrableOn (fun x => ‖h x‖ ^ q.toReal) (Metric.closedBall (0 : V2) (n : ℝ))
        volume := hcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have e2 : ∫⁻ x in Metric.closedBall (0 : V2) (n : ℝ), ‖h x‖ₑ ^ q.toReal
        = ENNReal.ofReal (∫ x in Metric.closedBall (0 : V2) (n : ℝ), ‖h x‖ ^ q.toReal) := by
      rw [ofReal_integral_eq_lintegral_ofReal hI
        (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hQ0.le]
    rw [e2]
    exact ENNReal.ofReal_le_ofReal (hloc n)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hq]
  calc (∫⁻ x, ‖h x‖ₑ ^ q.toReal ∂volume) ^ (1 / q.toReal)
      ≤ (ENNReal.ofReal (K ^ q.toReal)) ^ (1 / q.toReal) :=
        ENNReal.rpow_le_rpow hint (by positivity)
    _ = ENNReal.ofReal K := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hK0 _) (by positivity),
          ← Real.rpow_mul hK0, mul_one_div_cancel hQ0.ne', Real.rpow_one]

lemma Tm_cont (E : Set V2) (hE : MeasurableSet E) (f : SchwartzMap V2 ℂ) :
    Continuous (Tm E f) := by
  have hf1 : Integrable (𝓕 (f : V2 → ℂ)) volume := by
    have := SchwartzMap.integrable (μ := volume) (𝓕 f)
    simpa [SchwartzMap.fourier_coe] using this
  have hφ : Integrable (E.indicator (𝓕 (f : V2 → ℂ))) volume := hf1.indicator hE
  have hL : Continuous fun p : V2 × V2 => (-(innerₗ V2).flip) p.1 p.2 := by
    simp only [LinearMap.neg_apply, LinearMap.flip_apply, innerₗ_apply_apply]
    exact (continuous_inner.comp continuous_swap).neg
  have := VectorFourier.fourierIntegral_continuous (e := 𝐞) (μ := volume)
    (L := -(innerₗ V2).flip) Real.continuous_fourierChar hL hφ
  convert this using 1
  ext x
  simp [Tm, Real.fourierInv_eq, VectorFourier.fourierIntegral]

lemma dual {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp : p ≠ ⊤) (hq : q ≠ ⊤)
    (E : Set V2) (hE : MeasurableSet E) (hmult : IsLpMultiplier p E) : IsLpMultiplier q E := by
  obtain ⟨C, hC⟩ := hmult
  refine ⟨C, fun f => ?_⟩
  have hfq : MemLp (f : V2 → ℂ) q volume := f.memLp q volume
  have hTf : Continuous (Tm E f) := Tm_cont E hE f
  have hK : ∀ g : SchwartzMap V2 ℂ, ‖∫ x, Tm E f x * conj (g x)‖
      ≤ (C * (eLpNorm (f : V2 → ℂ) q volume).toReal) * (eLpNorm g p volume).toReal := by
    intro g
    rw [← pair_B E hE f g]
    have hTg : Continuous (Tm E g) := Tm_cont E hE g
    have hb : eLpNorm (Tm E g) p volume ≤ C * eLpNorm (g : V2 → ℂ) p volume := hC g
    have hgp : MemLp (g : V2 → ℂ) p volume := g.memLp p volume
    have hfin : eLpNorm (Tm E g) p volume ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hgp.eLpNorm_lt_top.ne) hb
    have hcu : MemLp (fun x => conj (Tm E g x)) p volume :=
      ⟨(hTg.aestronglyMeasurable).star, by
        have e : eLpNorm (fun x => conj (Tm E g x)) p volume = eLpNorm (Tm E g) p volume :=
          eLpNorm_conj _ _ _
        rw [e]; exact hfin.lt_top⟩
    have hH := holder_int (p := p) (q := q) hfq.1 hcu.1 hfq.eLpNorm_lt_top.ne
      hcu.eLpNorm_lt_top.ne
    refine hH.trans ?_
    have e : eLpNorm (fun x => conj (Tm E g x)) p volume = eLpNorm (Tm E g) p volume :=
      eLpNorm_conj _ _ _
    rw [e]
    have h2 : (eLpNorm (Tm E g) p volume).toReal
        ≤ C * (eLpNorm (g : V2 → ℂ) p volume).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hgp.eLpNorm_lt_top.ne) hb
      rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at this
    calc (eLpNorm (f : V2 → ℂ) q volume).toReal * (eLpNorm (Tm E g) p volume).toReal
        ≤ (eLpNorm (f : V2 → ℂ) q volume).toReal
          * (C * (eLpNorm (g : V2 → ℂ) p volume).toReal) :=
          mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
      _ = _ := by ring
  have hn := norming (p := p) (q := q) hp hq (Tm E f) hTf
    (C * (eLpNorm (f : V2 → ℂ) q volume).toReal)
    (mul_nonneg C.2 ENNReal.toReal_nonneg) hK
  refine hn.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal
    hfq.eLpNorm_lt_top.ne]

end helpers

theorem OMA.solution : type_of% @OMA.S_mo_3522.main := by
  intro E hE p q h1 hpt hpq
  have hq : q ≠ ⊤ := fun hq =>
    absurd ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 hq) (ne_of_gt h1)
  have : q.HolderConjugate p := inferInstance
  exact ⟨fun hm => dual hpt.ne hq E hE hm, fun hm => dual (p := q) (q := p) hq hpt.ne E hE hm⟩
