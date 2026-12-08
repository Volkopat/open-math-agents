import OMAStatements.S_mo_344880

open MeasureTheory Filter Topology InnerProductSpace

namespace MO344880


lemma clm_harmonic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ℓ : E →L[ℝ] ℝ) (D : Set E) :
    HarmonicOnNhd (fun z => ℓ z) D := by
  intro x _
  refine ⟨ℓ.contDiff.contDiffAt, Filter.Eventually.of_forall fun z => ?_⟩
  have h1 : iteratedFDeriv ℝ 2 (fun z => ℓ z) z = 0 := by
    have : (fun y => fderiv ℝ (fun z : E => ℓ z) y) = fun _ => ℓ := by
      ext w; simp
    have h2 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := 1) (f := fun z : E => ℓ z) (x := z)
    rw [this] at h2
    have h3 : iteratedFDeriv ℝ (0 + 1) (fun _ : E => ℓ) z = 0 := by
      rw [iteratedFDeriv_succ_const]; rfl
    rw [show (2 : ℕ) = 1 + 1 from rfl, h2]
    simp only [Function.comp_apply]
    rw [show (iteratedFDeriv ℝ 1 fun _ : E => ℓ) z = 0 from h3]
    exact LinearIsometryEquiv.map_zero _
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [h1]

lemma integrable_of_supp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] (K : Set E) (hK : IsCompact K)
    (hν : ν Kᶜ = 0) (g : E → ℝ) (hg : ContinuousOn g K) : Integrable g ν := by
  have h1 : IntegrableOn g K ν := hg.integrableOn_compact hK
  have h2 : ν.restrict K = ν :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hν)
  rwa [IntegrableOn, h2] at h1

lemma est {E : Type*} [NormedAddCommGroup E] [ProperSpace E] (K : Set E) (hK : IsCompact K) (g : E → ℝ) (hg : Continuous g)
    (hg0 : ∀ z ∈ K, 0 ≤ g z) (y : E) (hgy : ∀ z ∈ K, g z = 0 → z = y) (f : E → ℝ)
    (hf : ContinuousOn f K) (hyK : y ∈ K) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ K, |f z - f y| ≤ ε + A * g z := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.1 hf y hyK ε hε
  set L : Set E := K ∩ {z | δ ≤ dist z y} with hL
  have hLc : IsCompact L := hK.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨η, hη, hηL⟩ : ∃ η : ℝ, 0 < η ∧ ∀ z ∈ L, η ≤ g z := by
    rcases L.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z0, hz0, hmin⟩ := hLc.exists_isMinOn h hg.continuousOn
      refine ⟨g z0, ?_, fun z hz => hmin hz⟩
      rcases (hg0 z0 hz0.1).lt_or_eq with h' | h'
      · exact h'
      · exfalso
        have := hgy z0 hz0.1 h'.symm
        have h3 : δ ≤ dist z0 y := hz0.2
        rw [this, dist_self] at h3
        linarith
  refine ⟨2 * C / η, by
    have : 0 ≤ C := le_trans (norm_nonneg _) (hC y hyK)
    positivity, fun z hz => ?_⟩
  by_cases hd : dist z y < δ
  · have := hδ' z hz hd
    rw [Real.dist_eq] at this
    have h5 : 0 ≤ 2 * C / η * g z := by
      have : 0 ≤ C := le_trans (norm_nonneg _) (hC y hyK)
      have := hg0 z hz
      positivity
    linarith
  · push Not at hd
    have hzL : z ∈ L := ⟨hz, hd⟩
    have h6 := hηL z hzL
    have h7 : |f z - f y| ≤ 2 * C := by
      have a := hC z hz
      have b := hC y hyK
      rw [Real.norm_eq_abs] at a b
      calc |f z - f y| ≤ |f z| + |f y| := abs_sub _ _
        _ ≤ 2 * C := by linarith
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC y hyK)
    have h8 : 2 * C ≤ 2 * C / η * g z := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      nlinarith
    linarith

end MO344880

open MO344880 in
theorem OMA.solution : type_of% @OMA.S_mo_344880.main := by
  intro m D hD hb ω hprob hsupp hrep y hy hexp xs hxs hlim f hf
  obtain ⟨ℓ, hℓ⟩ := hexp
  have hKc : IsCompact (frontier D) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hKg : ∀ z ∈ frontier D, z ∈ closure D := fun z hz => frontier_subset_closure hz
  set c : ℝ := ℓ y with hc
  have hg0 : ∀ z ∈ frontier D, 0 ≤ c - ℓ z := by
    intro z hz
    by_cases h : z = y
    · simp [h, hc]
    · have := hℓ z (hKg z hz) h
      linarith
  have hgy : ∀ z ∈ frontier D, c - ℓ z = 0 → z = y := by
    intro z hz h
    by_contra hne
    have := hℓ z (hKg z hz) hne
    linarith
  have hgc : Continuous (fun z => c - ℓ z) := continuous_const.sub ℓ.continuous
  have hae : ∀ n, ∀ᵐ z ∂(ω (xs n)), z ∈ frontier D := by
    intro n
    rw [ae_iff]
    exact hsupp (xs n) (hxs n)
  have hint : ∀ n, ∫ z, (c - ℓ z) ∂(ω (xs n)) = c - ℓ (xs n) := by
    intro n
    have := hprob (xs n) (hxs n)
    have hI : Integrable (fun z => ℓ z) (ω (xs n)) :=
      integrable_of_supp _ _ hKc (hsupp (xs n) (hxs n)) _ ℓ.continuous.continuousOn
    rw [integral_sub (integrable_const _) hI]
    have := hrep (xs n) (hxs n) (fun z => ℓ z) ℓ.continuous.continuousOn (clm_harmonic ℓ D)
    rw [this]
    simp
  have hg_tend : Tendsto (fun n => c - ℓ (xs n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ℓ (xs n)) atTop (𝓝 (ℓ y)) := (ℓ.continuous.tendsto y).comp hlim
    have := (tendsto_const_nhds (x := c)).sub h1
    simpa [hc] using this
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA0, hA⟩ := est (frontier D) hKc (fun z => c - ℓ z) hgc hg0 y hgy f hf hy (ε / 2)
    (by positivity)
  have hev : ∀ᶠ n in atTop, A * (c - ℓ (xs n)) < ε / 2 := by
    have := (hg_tend.const_mul A)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev] with n hn
  have := hprob (xs n) (hxs n)
  have hfI : Integrable f (ω (xs n)) :=
    integrable_of_supp _ _ hKc (hsupp (xs n) (hxs n)) _ hf
  have hgI : Integrable (fun z => c - ℓ z) (ω (xs n)) :=
    integrable_of_supp _ _ hKc (hsupp (xs n) (hxs n)) _ hgc.continuousOn
  have h1 : ∫ z, f z ∂(ω (xs n)) - f y = ∫ z, (f z - f y) ∂(ω (xs n)) := by
    rw [integral_sub hfI (integrable_const _)]
    simp
  have h2 : |∫ z, (f z - f y) ∂(ω (xs n))| ≤ ∫ z, |f z - f y| ∂(ω (xs n)) := by
    have := abs_integral_le_integral_abs (μ := ω (xs n)) (f := fun z => f z - f y)
    simpa using this
  have h3 : ∫ z, |f z - f y| ∂(ω (xs n)) ≤ ∫ z, (ε / 2 + A * (c - ℓ z)) ∂(ω (xs n)) := by
    refine integral_mono_ae (hfI.sub (integrable_const _)).abs
      ((integrable_const _).add (hgI.const_mul A)) ?_
    filter_upwards [hae n] with z hz
    exact hA z hz
  have h4 : ∫ z, (ε / 2 + A * (c - ℓ z)) ∂(ω (xs n)) = ε / 2 + A * (c - ℓ (xs n)) := by
    rw [integral_add (integrable_const _) (hgI.const_mul A), integral_const_mul, hint n]
    simp
  rw [Real.dist_eq, ← h1] at *
  linarith
