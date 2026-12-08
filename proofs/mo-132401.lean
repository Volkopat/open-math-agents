import OMAStatements.S_mo_132401

open OMA.S_mo_132401

theorem mo132401_pair_re_im {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (x a b : V) (h : periodPair B x a b = 0) :
    B x a = 0 ∧ B x b = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [periodPair] at h1 h2
  exact ⟨h1, h2⟩

theorem mo132401_conj2 {L : Type*} [AddCommGroup L]
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ι : L →+ V) (q : L →+ L →+ ℤ) (B : LinearMap.BilinForm ℝ V)
    (r : ℕ) (b : Fin r → L) (ω : V)
    (hq : ∀ x y : L, B (ι x) (ι y) = (q x y : ℝ))
    (hsymm : ∀ x y : V, B x y = B y x)
    (hdet : (Matrix.of (fun i j => q (b i) (b j))).det ≠ 0)
    (hω : ω ∈ Submodule.span ℝ (Set.range (fun i => ι (b i))))
    (hker : ∀ x : L, x ∈ polarization b → B (ι x) ω = 0 → x = 0) :
    ∀ x : L, B (ι x) ω = 0 ↔ ∀ m : L, m ∈ polarization b → q x m = 0 := by
  have hspan : ∀ φ : V →ₗ[ℝ] ℝ, (∀ i, φ (ι (b i)) = 0) → φ ω = 0 := by
    intro φ hφ
    have : Submodule.span ℝ (Set.range (fun i => ι (b i))) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hφ i
    exact this hω
  intro x
  constructor
  · intro hx
    set Gz : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i j => q (b i) (b j)) with hGz
    set D : ℤ := Gz.det with hD
    set c : Fin r → ℤ := fun i => q x (b i) with hc
    set y : Fin r → ℤ := (Matrix.adjugate Gz).mulVec c with hy
    have hGy : ∀ i, ∑ j, Gz i j * y j = D * c i := by
      intro i
      have h1 : Gz.mulVec y = D • c := by
        rw [hy, Matrix.mulVec_mulVec, Matrix.mul_adjugate]
        simp
        rfl
      have := congrFun h1 i
      simpa [Matrix.mulVec, dotProduct] using this
    set x' : L := ∑ j, y j • b j with hx'
    have hx'pol : x' ∈ polarization b := by
      refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨j, rfl⟩
    have hqs : ∀ j i, q (b j) (b i) = q (b i) (b j) := by
      intro j i
      have h1 : ((q (b j) (b i) : ℤ) : ℝ) = ((q (b i) (b j) : ℤ) : ℝ) := by
        rw [← hq, ← hq, hsymm]
      exact_mod_cast h1
    have hqx' : ∀ i, q x' (b i) = D * q x (b i) := by
      intro i
      rw [← hGy i]
      rw [hx', map_sum]
      rw [AddMonoidHom.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_zsmul, AddMonoidHom.smul_apply]
      simp [hGz, hqs j i, mul_comm]
    have hφ : (B (ι x') - (D : ℝ) • B (ι x)) ω = 0 := by
      apply hspan
      intro i
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hq, hq, hqx' i]
      push_cast
      ring
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero,
      sub_zero] at hφ
    have hx'0 : x' = 0 := hker x' hx'pol hφ
    intro m hm
    have hcz : ∀ i, q x (b i) = 0 := by
      intro i
      have h2 := hqx' i
      rw [hx'0] at h2
      simp only [map_zero, AddMonoidHom.zero_apply] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact absurd h3 hdet
      · exact h3
    have : Submodule.span ℤ (Set.range b) ≤
        (AddMonoidHom.toIntLinearMap (q x)).ker := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hcz i
    exact this hm
  · intro h
    have hφ : (B (ι x)) ω = 0 := by
      apply hspan
      intro i
      rw [hq]
      have := h (b i) (Submodule.subset_span ⟨i, rfl⟩)
      simp [this]
    exact hφ

theorem OMA.solution : type_of% @OMA.S_mo_132401.main := by
  intro L _ _ V _ _ ι q B r b u v ω hinj hq hsymm hdet hω hker hpol hpos
  obtain ⟨hBωω, hBuu, hBvv, hBuv, hBuω, hBvω⟩ := hpos
  have hc2 := mo132401_conj2 ι q B r b ω hq hsymm hdet hω hker
  refine ⟨?_, hc2, ?_, ?_, ?_⟩
  · intro x
    by_cases hz : periodPair B (ι x) u v = 0
    · exact ⟨1, by simp, by simp [hz]⟩
    · refine ⟨(starRingEnd ℂ) (periodPair B (ι x) u v) / (‖periodPair B (ι x) u v‖ : ℂ), ?_, ?_⟩
      · have hn : (‖periodPair B (ι x) u v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hz
        rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
        exact div_self hn
      · have hn : (‖periodPair B (ι x) u v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hz
        have : (starRingEnd ℂ) (periodPair B (ι x) u v) / (‖periodPair B (ι x) u v‖ : ℂ) *
            periodPair B (ι x) u v = ((Complex.normSq (periodPair B (ι x) u v) /
              ‖periodPair B (ι x) u v‖ : ℝ) : ℂ) := by
          rw [div_mul_eq_mul_div, Complex.conj_mul']
          push_cast
          simp [Complex.normSq_eq_norm_sq]
        rw [this]
        exact Complex.ofReal_im _
  · intro η hη x hx
    obtain ⟨h1, h2⟩ := mo132401_pair_re_im B (ι x) η ω hx
    by_contra hx0
    have hperp := (hc2 x).1 h2
    exact hη x hx0 hperp h1
  · intro s
    have hs : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have hsq : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hs.le
    have hne : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    constructor
    · simp only [phaseImag, map_smul, LinearMap.smul_apply, smul_eq_mul, map_add]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_smul]
      rw [hsymm v u, hBuv, hBuu, hBvv]
      have : (Real.sqrt (1 + s ^ 2))⁻¹ * ((Real.sqrt (1 + s ^ 2))⁻¹ *
          (B ω ω + s * (0 + s * B ω ω))) = B ω ω := by
        field_simp
        nlinarith [hsq]
      linarith [this]
    · simp only [phaseImag, map_smul, LinearMap.smul_apply, smul_eq_mul, map_add]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hBvω, hBuω]
      simp
  · have hsub : {s : ℝ | ∃ x : L, x ≠ 0 ∧
        periodPair B (ι x) (phaseImag u v s) ω = 0} ⊆
        Set.range (fun x : L => -(B (ι x) v) / (B (ι x) u)) := by
      rintro s ⟨x, hx0, hx⟩
      obtain ⟨h1, h2⟩ := mo132401_pair_re_im B (ι x) _ ω hx
      have hs : (0 : ℝ) < 1 + s ^ 2 := by positivity
      have hne : Real.sqrt (1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
      simp only [phaseImag, map_smul, smul_eq_mul, map_add] at h1
      have h3 : B (ι x) v + s * B (ι x) u = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact absurd (inv_eq_zero.1 h) hne
        · exact h
      have hu : B (ι x) u ≠ 0 := by
        intro hu0
        have hv0 : B (ι x) v = 0 := by
          rw [hu0] at h3
          linarith
        have hper : periodPair B (ι x) u v = 0 := by
          simp [periodPair, hu0, hv0]
        have hmem := (hpol x).2 hper
        exact hx0 (hker x hmem h2)
      refine ⟨x, ?_⟩
      show -(B (ι x) v) / (B (ι x) u) = s
      field_simp
      linarith
    exact (Set.countable_range _).mono hsub
