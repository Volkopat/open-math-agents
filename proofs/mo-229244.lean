import OMAStatements.S_mo_229244

open MeasureTheory Filter Topology

lemma cont_aux {X : Type*} [TopologicalSpace X] (y : X → ℝ) (hy : Continuous y) (k : ℤ)
    (G : X → ℝ) (hG : Continuous G) (δ : ℝ) (h0 : ∀ p, y p < δ → G p = 0)
    (hδ : 0 < δ) : Continuous (fun p => y p ^ k * G p) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : 0 < y p
  · exact (hy.continuousAt.zpow₀ k (Or.inl hp.ne')).mul hG.continuousAt
  · have hlt : y p < δ := lt_of_le_of_lt (not_lt.1 hp) hδ
    have hev : ∀ᶠ q in 𝓝 p, y q < δ := hy.continuousAt.eventually (Iio_mem_nhds hlt)
    have : (fun q => y q ^ k * G q) =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
      hev.mono fun q hq => by simp [h0 q hq]
    exact continuousAt_const.congr this.symm

lemma integrable_aux {m : ℕ} (K : Set ((Fin m → ℝ) × ℝ)) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ)
    (hKδ : ∀ p ∈ K, δ ≤ p.2) (k : ℤ) (G : (Fin m → ℝ) × ℝ → ℝ) (hG : Continuous G)
    (hG0 : ∀ p, p ∉ K → G p = 0) :
    Integrable (fun p : (Fin m → ℝ) × ℝ => p.2 ^ k * G p) := by
  apply Continuous.integrable_of_hasCompactSupport
  · refine cont_aux (fun p => p.2) continuous_snd k G hG δ ?_ hδ
    intro p hp
    apply hG0
    intro hpK
    exact absurd (hKδ p hpK) (not_le.2 hp)
  · apply HasCompactSupport.intro hK
    intro p hp
    simp [hG0 p hp]

lemma alg_id (y t m uy u : ℝ) (hy : y ≠ 0) :
    y * t * uy ^ 2 - (m ^ 2 / 4) * (t * y⁻¹) * u ^ 2 =
      y * t * (uy - (m / 2) * y⁻¹ * u) ^ 2 + (m / 2) * (-m * (t * y⁻¹) * u ^ 2 + 2 * t * u * uy) := by
  field_simp
  ring

lemma ftc_aux {m : ℕ} (u : (Fin m → ℝ) × ℝ → ℝ) (hu : ContDiff ℝ 1 u) (δ R : ℝ) (hδ : 0 < δ)
    (hu0 : ∀ p : (Fin m → ℝ) × ℝ, p.2 < δ → u p = 0)
    (hR : ∀ p : (Fin m → ℝ) × ℝ, R < p.2 → u p = 0) (x : Fin m → ℝ)
    (hint : Integrable (fun y : ℝ => -(m : ℝ) * (y ^ (-((m : ℤ) + 1)) * u (x, y) ^ 2)
      + 2 * (y ^ (-(m : ℤ)) * (u (x, y) * fderiv ℝ u (x, y) (0, 1))))) :
    ∫ y : ℝ, (-(m : ℝ) * (y ^ (-((m : ℤ) + 1)) * u (x, y) ^ 2)
      + 2 * (y ^ (-(m : ℤ)) * (u (x, y) * fderiv ℝ u (x, y) (0, 1)))) = 0 := by
  have hdu : ∀ y : ℝ, HasDerivAt (fun y : ℝ => u (x, y)) (fderiv ℝ u (x, y) (0, 1)) y := by
    intro y
    have h1 : HasFDerivAt u (fderiv ℝ u (x, y)) (x, y) :=
      (hu.differentiable one_ne_zero (x, y)).hasFDerivAt
    have h2 : HasDerivAt (fun y : ℝ => (x, y)) ((0 : Fin m → ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact h1.comp_hasDerivAt y h2
  have key := integral_of_hasDerivAt_of_tendsto
    (f := fun y : ℝ => y ^ (-(m : ℤ)) * u (x, y) ^ 2)
    (f' := fun y : ℝ => (-(m : ℝ) * (y ^ (-((m : ℤ) + 1)) * u (x, y) ^ 2)
      + 2 * (y ^ (-(m : ℤ)) * (u (x, y) * fderiv ℝ u (x, y) (0, 1)))))
    (m := 0) (n := 0) ?_ hint ?_ ?_
  · simpa using key
  · intro y
    by_cases hy : 0 < y
    · have h1 : HasDerivAt (fun y : ℝ => y ^ (-(m : ℤ))) (((-(m : ℤ) : ℤ) : ℝ) * y ^ (-(m : ℤ) - 1)) y :=
        hasDerivAt_zpow (-(m : ℤ)) y (Or.inl hy.ne')
      refine HasDerivAt.congr_deriv (h1.mul ((hdu y).pow 2)) ?_
      have e : -(m : ℤ) - 1 = -((m : ℤ) + 1) := by ring
      rw [e]
      simp only [Int.cast_neg, Int.cast_natCast, Nat.cast_ofNat]
      ring
    · have hy' : y < δ := lt_of_le_of_lt (not_lt.1 hy) hδ
      have hev : ∀ᶠ z in 𝓝 y, z < δ := Iio_mem_nhds hy'
      have hz : (fun z : ℝ => z ^ (-(m : ℤ)) * u (x, z) ^ 2) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        hev.mono fun z hz => by simp [hu0 (x, z) hz]
      have h0 := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hz
      have e1 : u (x, y) = 0 := hu0 (x, y) hy'
      simp only [e1] at h0 ⊢
      simpa using h0
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot δ] with z hz
    simp [hu0 (x, z) hz]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop R] with z hz
    simp [hR (x, z) hz]

theorem OMA.solution : type_of% @OMA.S_mo_229244.main := by
  intro m hm u hu hcs hsub
  have hK : IsCompact (tsupport u) := hcs
  -- uniform bounds on the support
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ tsupport u, δ ≤ p.2 := by
    by_cases hne : (tsupport u).Nonempty
    · obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn hne (continuous_snd.continuousOn)
      exact ⟨p0.2, hsub hp0, fun p hp => hmin hp⟩
    · refine ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ p ∈ tsupport u, p.2 ≤ R := by
    by_cases hne : (tsupport u).Nonempty
    · obtain ⟨p0, hp0, hmax⟩ := hK.exists_isMaxOn hne (continuous_snd.continuousOn)
      exact ⟨p0.2, fun p hp => hmax hp⟩
    · exact ⟨0, fun p hp => absurd ⟨p, hp⟩ hne⟩
  have hfc : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have huc : Continuous u := hu.continuous
  have hu0' : ∀ p, p ∉ tsupport u → u p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport hp
  have hfd0' : ∀ p, p ∉ tsupport u → fderiv ℝ u p = 0 := fun p hp => fderiv_of_notMem_tsupport ℝ hp
  have hlt : ∀ p : (Fin m → ℝ) × ℝ, p.2 < δ → p ∉ tsupport u := by
    intro p hp hpK
    exact absurd (hδK p hpK) (not_le.2 hp)
  have hgt : ∀ p : (Fin m → ℝ) × ℝ, R < p.2 → p ∉ tsupport u := by
    intro p hp hpK
    exact absurd (hR p hpK) (not_le.2 hp)
  -- notation for the pieces
  have hCu : Continuous (fun p : (Fin m → ℝ) × ℝ => u p ^ 2) := huc.pow 2
  have hCuy : Continuous (fun p : (Fin m → ℝ) × ℝ => (fderiv ℝ u p (0, 1)) ^ 2) :=
    (hfc.clm_apply continuous_const).pow 2
  have hCuu : Continuous (fun p : (Fin m → ℝ) × ℝ => u p * fderiv ℝ u p (0, 1)) :=
    huc.mul (hfc.clm_apply continuous_const)
  have hCux : Continuous (fun p : (Fin m → ℝ) × ℝ =>
      ∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2) :=
    continuous_finsetSum _ fun i _ => (hfc.clm_apply continuous_const).pow 2
  have hIB : Integrable (fun p : (Fin m → ℝ) × ℝ => p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2) :=
    integrable_aux _ hK δ hδ hδK _ _ hCu (fun p hp => by simp [hu0' p hp])
  have hIA : Integrable (fun p : (Fin m → ℝ) × ℝ => p.2 ^ (1 - (m : ℤ)) * (fderiv ℝ u p (0, 1)) ^ 2) :=
    integrable_aux _ hK δ hδ hδK _ _ hCuy (fun p hp => by simp [hfd0' p hp])
  have hIC : Integrable (fun p : (Fin m → ℝ) × ℝ =>
      p.2 ^ (-(m : ℤ)) * (u p * fderiv ℝ u p (0, 1))) :=
    integrable_aux _ hK δ hδ hδK _ _ hCuu (fun p hp => by simp [hu0' p hp])
  have hIX : Integrable (fun p : (Fin m → ℝ) × ℝ =>
      p.2 ^ (1 - (m : ℤ)) * ∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2) :=
    integrable_aux _ hK δ hδ hδK _ _ hCux (fun p hp => by simp [hfd0' p hp])
  have hIW : Integrable (fun p : (Fin m → ℝ) × ℝ => -(m : ℝ) * (p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2)
      + 2 * (p.2 ^ (-(m : ℤ)) * (u p * fderiv ℝ u p (0, 1)))) :=
    (hIB.const_mul _).add (hIC.const_mul _)
  have hW0 : ∫ p : (Fin m → ℝ) × ℝ, (-(m : ℝ) * (p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2)
      + 2 * (p.2 ^ (-(m : ℤ)) * (u p * fderiv ℝ u p (0, 1)))) = 0 := by
    rw [Measure.volume_eq_prod, integral_prod _ hIW]
    apply integral_eq_zero_of_ae
    filter_upwards [hIW.prod_right_ae] with x hx
    exact ftc_aux u hu δ R hδ (fun p hp => hu0' p (hlt p hp)) (fun p hp => hu0' p (hgt p hp)) x hx
  -- the completed square
  have hid : ∀ p : (Fin m → ℝ) × ℝ, p.2 ^ (1 - (m : ℤ)) * (fderiv ℝ u p (0, 1)) ^ 2
      - ((m : ℝ) ^ 2 / 4) * (p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2)
      = p.2 ^ (1 - (m : ℤ)) * (fderiv ℝ u p (0, 1) - ((m : ℝ) / 2) * p.2⁻¹ * u p) ^ 2
        + ((m : ℝ) / 2) * (-(m : ℝ) * (p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2)
          + 2 * (p.2 ^ (-(m : ℤ)) * (u p * fderiv ℝ u p (0, 1)))) := by
    intro p
    by_cases hy : 0 < p.2
    · have h1 : p.2 ^ (1 - (m : ℤ)) = p.2 * p.2 ^ (-(m : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ hy.ne', zpow_one]
      have h2 : p.2 ^ (-((m : ℤ) + 1)) = p.2 ^ (-(m : ℤ)) * p.2⁻¹ := by
        rw [neg_add, zpow_add₀ hy.ne', zpow_neg_one]
      rw [h1, h2]
      have := alg_id p.2 (p.2 ^ (-(m : ℤ))) m (fderiv ℝ u p (0, 1)) (u p) hy.ne'
      linear_combination this
    · have hp : p ∉ tsupport u := hlt p (lt_of_le_of_lt (not_lt.1 hy) hδ)
      simp [hu0' p hp, hfd0' p hp]
  have hsq0 : ∀ p : (Fin m → ℝ) × ℝ,
      0 ≤ p.2 ^ (1 - (m : ℤ)) * (fderiv ℝ u p (0, 1) - ((m : ℝ) / 2) * p.2⁻¹ * u p) ^ 2 := by
    intro p
    by_cases hy : 0 < p.2
    · exact mul_nonneg (zpow_pos hy _).le (sq_nonneg _)
    · have hp : p ∉ tsupport u := hlt p (lt_of_le_of_lt (not_lt.1 hy) hδ)
      simp [hu0' p hp, hfd0' p hp]
  have hIsq : Integrable (fun p : (Fin m → ℝ) × ℝ =>
      p.2 ^ (1 - (m : ℤ)) * (fderiv ℝ u p (0, 1) - ((m : ℝ) / 2) * p.2⁻¹ * u p) ^ 2) := by
    have := (hIA.sub (hIB.const_mul ((m : ℝ) ^ 2 / 4))).sub (hIW.const_mul ((m : ℝ) / 2))
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply]
    linarith [hid p]
  have hQ : 0 ≤ ∫ p : (Fin m → ℝ) × ℝ, (p.2 ^ (1 - (m : ℤ)) * (fderiv ℝ u p (0, 1)) ^ 2
      - ((m : ℝ) ^ 2 / 4) * (p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2)) := by
    have e : (fun p : (Fin m → ℝ) × ℝ => p.2 ^ (1 - (m : ℤ)) * (fderiv ℝ u p (0, 1)) ^ 2
      - ((m : ℝ) ^ 2 / 4) * (p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2)) = fun p =>
        p.2 ^ (1 - (m : ℤ)) * (fderiv ℝ u p (0, 1) - ((m : ℝ) / 2) * p.2⁻¹ * u p) ^ 2
        + ((m : ℝ) / 2) * (-(m : ℝ) * (p.2 ^ (-((m : ℤ) + 1)) * u p ^ 2)
          + 2 * (p.2 ^ (-(m : ℤ)) * (u p * fderiv ℝ u p (0, 1)))) := funext hid
    rw [e, integral_add hIsq (hIW.const_mul _), integral_const_mul, hW0, mul_zero, add_zero]
    exact integral_nonneg hsq0
  have hX0 : 0 ≤ ∫ p : (Fin m → ℝ) × ℝ,
      p.2 ^ (1 - (m : ℤ)) * ∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2 := by
    apply integral_nonneg
    intro p
    by_cases hy : 0 < p.2
    · exact mul_nonneg (zpow_pos hy _).le (Finset.sum_nonneg fun i _ => sq_nonneg _)
    · have hp : p ∉ tsupport u := hlt p (lt_of_le_of_lt (not_lt.1 hy) hδ)
      simp [hfd0' p hp]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · have e : (fun p : (Fin m → ℝ) × ℝ => p.2 ^ (1 - (m : ℤ)) *
        ((∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2) + (fderiv ℝ u p (0, 1)) ^ 2)) = fun p =>
        p.2 ^ (1 - (m : ℤ)) * ∑ i : Fin m, (fderiv ℝ u p (Pi.single i 1, 0)) ^ 2
        + p.2 ^ (1 - (m : ℤ)) * (fderiv ℝ u p (0, 1)) ^ 2 := funext fun p => mul_add _ _ _
    rw [e, integral_add hIX hIA]
    rw [integral_sub hIA (hIB.const_mul _), integral_const_mul] at hQ
    linarith
  · intro p hp
    have hp' : p ∉ tsupport u := fun h => hp (hsub h)
    simp [hfd0' p hp']
  · intro p hp
    have hp' : p ∉ tsupport u := fun h => hp (hsub h)
    simp [hu0' p hp']
