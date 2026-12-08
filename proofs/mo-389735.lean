import OMAStatements.S_mo_389735

open OMA.S_mo_389735 MvPowerSeries

lemma decomp_aux {A : Type} [CommRing A] {g : ℕ} (n : ℕ) (s : MvPowerSeries (Fin g) A)
    (hs : ∀ α : Fin g →₀ ℕ, α.degree < n + 1 → coeff α s = 0) :
    ∃ t : Fin g → MvPowerSeries (Fin g) A, s = ∑ i, X i * t i ∧
      ∀ i (β : Fin g →₀ ℕ), β.degree < n → coeff β (t i) = 0 := by
  classical
  let t : Fin g → MvPowerSeries (Fin g) A := fun i =>
    fun β => if (∀ j, j < i → β j = 0) then coeff (β + Finsupp.single i 1) s else 0
  have ht : ∀ i β, coeff β (t i) =
      if (∀ j, j < i → β j = 0) then coeff (β + Finsupp.single i 1) s else 0 := fun i β => rfl
  refine ⟨t, ?_, ?_⟩
  · ext α
    rw [map_sum]
    simp_rw [X, coeff_monomial_mul, ht]
    by_cases hα : α = 0
    · subst hα
      rw [hs 0 (by simp)]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [if_neg]
      intro h
      have := h i
      simp at this
    · have hex : ∃ i, α i ≠ 0 := by
        by_contra h
        push Not at h
        exact hα (Finsupp.ext h)
      let i0 := Finset.min' (Finset.univ.filter fun i => α i ≠ 0) (by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, by simpa using hi⟩)
      have hi0 : α i0 ≠ 0 := by
        have := Finset.min'_mem (Finset.univ.filter fun i => α i ≠ 0) (by
          obtain ⟨i, hi⟩ := hex
          exact ⟨i, by simpa using hi⟩)
        simpa using this
      have hmin : ∀ j, j < i0 → α j = 0 := by
        intro j hj
        by_contra hne
        have := Finset.min'_le (Finset.univ.filter fun i => α i ≠ 0) j (by simpa using hne)
        exact absurd hj (not_lt.mpr this)
      rw [Finset.sum_eq_single i0]
      · have h1 : Finsupp.single i0 1 ≤ α := by
          intro k
          by_cases hk : k = i0
          · subst hk; simp; omega
          · simp [Ne.symm hk]
        rw [if_pos h1]
        have h2 : ∀ j, j < i0 → ((α - Finsupp.single i0 1 : Fin g →₀ ℕ) j) = 0 := by
          intro j hj
          have : j ≠ i0 := ne_of_lt hj
          simp [Finsupp.single_apply, hmin j hj]
        rw [if_pos h2, one_mul, tsub_add_cancel_of_le h1]
      · intro j _ hj
        by_cases h1 : Finsupp.single j 1 ≤ α
        · rw [if_pos h1]
          by_cases h2 : ∀ k, k < j → ((α - Finsupp.single j 1 : Fin g →₀ ℕ) k) = 0
          · exfalso
            rcases lt_trichotomy j i0 with h | h | h
            · have := h1 j
              simp at this
              have := hmin j h
              omega
            · exact hj h
            · have := h2 i0 h
              have hne : i0 ≠ j := ne_of_lt h
              simp [hne] at this
              exact hi0 this
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1]
      · intro h; exact absurd (Finset.mem_univ _) h
  · intro i β hβ
    rw [ht]
    split_ifs
    · apply hs
      simp only [map_add, Finsupp.degree_single]
      omega
    · rfl

lemma mem_pow_of_coeff_zero {A : Type} [CommRing A] {g : ℕ} (n : ℕ)
    (s : MvPowerSeries (Fin g) A)
    (hs : ∀ α : Fin g →₀ ℕ, α.degree < n → coeff α s = 0) :
    s ∈ (Ideal.span (Set.range (X : Fin g → MvPowerSeries (Fin g) A))) ^ n := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    obtain ⟨t, rfl, ht⟩ := decomp_aux n s hs
    rw [pow_succ']
    refine Ideal.sum_mem _ fun i _ => ?_
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (ih _ (ht i))

section filt

variable {O R X : Type} [CommRing O] [CommRing R] [AddCommGroup X]
  [Module R X] {g : ℕ}
  [Module (MvPowerSeries (Fin g) O) X]

lemma comm_aux (himage : ∀ s : MvPowerSeries (Fin g) O, ∃ r : R, ∀ x : X, s • x = r • x)
    (q : MvPowerSeries (Fin g) O) (c : R) (y : X) : q • (c • y) = c • (q • y) := by
  obtain ⟨ρ, hρ⟩ := himage q
  rw [hρ, hρ, smul_comm]

lemma closed_aux (himage : ∀ s : MvPowerSeries (Fin g) O, ∃ r : R, ∀ x : X, s • x = r • x)
    (I : Ideal R) (k : ℕ) (q : MvPowerSeries (Fin g) O) (v : X)
    (hv : v ∈ I ^ k • (⊤ : Submodule R X)) : q • v ∈ I ^ k • (⊤ : Submodule R X) := by
  refine Submodule.smul_induction_on hv (fun c hc w _ => ?_) (fun a b ha hb => ?_)
  · rw [comm_aux himage]
    exact Submodule.smul_mem_smul hc Submodule.mem_top
  · rw [smul_add]
    exact Submodule.add_mem _ ha hb

lemma ideal_one_aux (himage : ∀ s : MvPowerSeries (Fin g) O, ∃ r : R, ∀ x : X, s • x = r • x)
    (I : Ideal R) (r : Fin g → R) (hr : ∀ i (x : X), (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • x = r i • x)
    (hrI : ∀ i, r i ∈ I)
    (a : MvPowerSeries (Fin g) O)
    (ha : a ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin g → MvPowerSeries (Fin g) O)))
    (z : X) : a • z ∈ I ^ 1 • (⊤ : Submodule R X) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hr]
    exact Submodule.smul_mem_smul (by simpa using hrI i) Submodule.mem_top
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_smul]
    exact Submodule.add_mem _ hx hy
  | smul q x _ hx =>
    rw [smul_eq_mul, mul_smul]
    exact closed_aux himage I 1 q _ hx

lemma ideal_succ_aux (himage : ∀ s : MvPowerSeries (Fin g) O, ∃ r : R, ∀ x : X, s • x = r • x)
    (I : Ideal R) (r : Fin g → R) (hr : ∀ i (x : X), (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • x = r i • x)
    (hrI : ∀ i, r i ∈ I)
    (a : MvPowerSeries (Fin g) O)
    (ha : a ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin g → MvPowerSeries (Fin g) O)))
    (n : ℕ) (v : X) (hv : v ∈ I ^ n • (⊤ : Submodule R X)) :
    a • v ∈ I ^ (n + 1) • (⊤ : Submodule R X) := by
  refine Submodule.smul_induction_on hv (fun c hc w _ => ?_) (fun x y hx hy => ?_)
  · rw [comm_aux himage]
    have h1 := ideal_one_aux himage I r hr hrI a ha w
    refine Submodule.smul_induction_on h1 (fun d hd w' _ => ?_) (fun x y hx hy => ?_)
    · rw [smul_smul, pow_succ]
      exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hc (by simpa using hd)) Submodule.mem_top
    · rw [smul_add]
      exact Submodule.add_mem _ hx hy
  · rw [smul_add]
    exact Submodule.add_mem _ hx hy

lemma ideal_pow_aux (himage : ∀ s : MvPowerSeries (Fin g) O, ∃ r : R, ∀ x : X, s • x = r • x)
    (I : Ideal R) (r : Fin g → R) (hr : ∀ i (x : X), (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • x = r i • x)
    (hrI : ∀ i, r i ∈ I) (n : ℕ)
    (u : MvPowerSeries (Fin g) O)
    (hu : u ∈ (Ideal.span (Set.range (MvPowerSeries.X : Fin g → MvPowerSeries (Fin g) O))) ^ n)
    (y : X) : u • y ∈ I ^ n • (⊤ : Submodule R X) := by
  induction n generalizing u y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ'] at hu
    refine Submodule.mul_induction_on hu (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [mul_smul]
      exact ideal_succ_aux himage I r hr hrI a ha n _ (ih b hb y)
    · rw [add_smul]
      exact Submodule.add_mem _ hx hy

end filt

open scoped MvPowerSeries.WithPiTopology in
lemma exists_eval {O R : Type} [CommRing O] [CommRing R] [Algebra O R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] {g : ℕ}
    (r : Fin g → R) (hr : ∀ i, r i ∈ IsLocalRing.maximalIdeal R) :
    ∃ ι : MvPowerSeries (Fin g) O →ₐ[O] R, (∀ i, ι (MvPowerSeries.X i) = r i) ∧
      ∀ n, ∀ u ∈ (Ideal.span (Set.range (MvPowerSeries.X : Fin g → MvPowerSeries (Fin g) O))) ^ n,
        ι u ∈ (IsLocalRing.maximalIdeal R) ^ n := by
  let _ : WithIdeal R := ⟨IsLocalRing.maximalIdeal R⟩
  let _ : WithIdeal O := ⟨⊥⟩
  have hc : Continuous (algebraMap O R) := by
    refine (WithIdeal.uniformContinuous_of_map_le (f := algebraMap O R) ?_).continuous
    rw [show (WithIdeal.i : Ideal O) = ⊥ from rfl, Ideal.map_bot]
    exact bot_le
  have had : IsAdic (IsLocalRing.maximalIdeal R) := rfl
  obtain ⟨hcomp, hT2⟩ := (IsAdic.isAdicComplete_iff had).mp inferInstance
  have _ : ContinuousSMul O R := continuousSMul_of_algebraMap _ _ hc
  have ha : MvPowerSeries.HasEval r := by
    refine ⟨fun i => WithIdeal.isTopologicallyNilpotent_of_mem (hr i), ?_⟩
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  refine ⟨MvPowerSeries.aeval ha, fun i => ?_, fun n u hu => ?_⟩
  · rw [← MvPolynomial.coe_X, MvPowerSeries.aeval_coe, MvPolynomial.aeval_X]
  · have h1 := Ideal.mem_map_of_mem (MvPowerSeries.aeval ha) hu
    rw [Ideal.map_pow, Ideal.map_span] at h1
    refine Ideal.pow_right_mono ?_ n h1
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simpa [← MvPolynomial.coe_X, MvPowerSeries.aeval_coe, MvPolynomial.aeval_X] using hr i

section polyagree

variable {O R X : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup X]
  [Module O X] [Module R X] [IsScalarTower O R X] {g : ℕ}
  [Module (MvPowerSeries (Fin g) O) X] [IsScalarTower O (MvPowerSeries (Fin g) O) X]

lemma poly_agree (himage : ∀ s : MvPowerSeries (Fin g) O, ∃ r : R, ∀ x : X, s • x = r • x)
    (r : Fin g → R) (hr : ∀ i (x : X), (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • x = r i • x)
    (ι : MvPowerSeries (Fin g) O →ₐ[O] R) (hι : ∀ i, ι (MvPowerSeries.X i) = r i)
    (p : MvPolynomial (Fin g) O) (x : X) :
    (p : MvPowerSeries (Fin g) O) • x = ι (p : MvPowerSeries (Fin g) O) • x := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C a =>
    rw [MvPolynomial.coe_C, MvPowerSeries.c_eq_algebraMap, AlgHom.commutes,
      algebraMap_smul, algebraMap_smul]
  | add p q hp hq =>
    rw [MvPolynomial.coe_add, add_smul, map_add, add_smul, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, mul_smul, hr, map_mul, hι, mul_smul,
      comm_aux himage, hp, smul_comm]

end polyagree

theorem OMA.solution : type_of% @OMA.S_mo_389735.main := by
  intro O _ _ _ _ R _ _ _ _ _ _ g X _ _ _ _ _ _ hfin himage
  have hfinR : Module.Finite R X := by
    obtain ⟨T, hT⟩ := hfin.fg_top
    refine ⟨⟨T, ?_⟩⟩
    rw [eq_top_iff]
    intro x hxt
    clear hxt
    have hx : x ∈ Submodule.span (MvPowerSeries (Fin g) O) (T : Set X) := by rw [hT]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul s y _ hy =>
      obtain ⟨ρ, hρ⟩ := himage s
      rw [hρ]
      exact Submodule.smul_mem _ ρ hy
  refine ⟨hfinR, ?_⟩
  obtain ⟨r, hr, hrm⟩ : ∃ r : Fin g → R,
      (∀ i (x : X), (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • x = r i • x) ∧
        ∀ i, r i ∈ IsLocalRing.maximalIdeal R := by
    by_cases hsub : Subsingleton X
    · exact ⟨0, fun i x => Subsingleton.elim _ _, fun i => zero_mem _⟩
    · have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
      choose r hr using fun i => himage (MvPowerSeries.X i : MvPowerSeries (Fin g) O)
      refine ⟨r, hr, fun i => ?_⟩
      by_contra hi
      have hu : IsUnit (r i) := by simpa using hi
      have hle : (⊤ : Submodule (MvPowerSeries (Fin g) O) X) ≤
          Ideal.span (Set.range (MvPowerSeries.X : Fin g → MvPowerSeries (Fin g) O)) •
            (⊤ : Submodule (MvPowerSeries (Fin g) O) X) := by
        intro x _
        have hx : x = (MvPowerSeries.X i : MvPowerSeries (Fin g) O) • ((↑hu.unit⁻¹ : R) • x) := by
          rw [hr, smul_smul, hu.mul_val_inv, one_smul]
        rw [hx]
        exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) Submodule.mem_top
      have hjac : Ideal.span (Set.range (MvPowerSeries.X : Fin g → MvPowerSeries (Fin g) O)) ≤
          Ideal.jacobson ⊥ := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_jacobson_bot]
        intro y
        rw [MvPowerSeries.isUnit_iff_constantCoeff]
        simp
      have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfin.fg_top hle hjac
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      have : x ∈ (⊥ : Submodule (MvPowerSeries (Fin g) O) X) := by rw [← hbot]; trivial
      exact hx ((Submodule.mem_bot _).mp this)
  obtain ⟨ι, hι, hιm⟩ := exists_eval (O := O) r hrm
  refine ⟨ι, fun s x => ?_⟩
  have key : ∀ n : ℕ, s • x - ι s • x ∈
      (IsLocalRing.maximalIdeal R) ^ n • (⊤ : Submodule R X) := by
    intro n
    have htail : s - ((MvPowerSeries.truncTotal n s : MvPolynomial (Fin g) O) :
        MvPowerSeries (Fin g) O) ∈
        (Ideal.span (Set.range (MvPowerSeries.X : Fin g → MvPowerSeries (Fin g) O))) ^ n := by
      refine mem_pow_of_coeff_zero n _ fun α hα => ?_
      rw [map_sub, MvPolynomial.coeff_coe]
      simp [MvPowerSeries.coeff_truncTotal_eq_ite, hα]
    have h1 := ideal_pow_aux himage (IsLocalRing.maximalIdeal R) r hr hrm n _ htail x
    have h2 : (ι (s - ((MvPowerSeries.truncTotal n s : MvPolynomial (Fin g) O) :
        MvPowerSeries (Fin g) O))) • x ∈
        (IsLocalRing.maximalIdeal R) ^ n • (⊤ : Submodule R X) :=
      Submodule.smul_mem_smul (hιm n _ htail) Submodule.mem_top
    have h3 := poly_agree himage r hr ι hι (MvPowerSeries.truncTotal n s) x
    have h4 := Submodule.sub_mem _ h1 h2
    rw [sub_smul, map_sub, sub_smul] at h4
    convert h4 using 1
    rw [h3]
    abel
  have hmem : s • x - ι s • x ∈ (⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n •
      (⊤ : Submodule R X) : Submodule R X) := Submodule.mem_iInf _ |>.mpr key
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := R) (M := X)
    (I := IsLocalRing.maximalIdeal R) (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  rw [hK, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem
