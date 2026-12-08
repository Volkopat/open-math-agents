import OMAStatements.S_mo_298302

open OMA.S_mo_298302

section HS

variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma hs_parseval (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖inner ℂ (b i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL Complex.reCLM
  have h2 : (fun i => Complex.reCLM (inner ℂ x (b i) * inner ℂ (b i) x)) =
      fun i => ‖inner ℂ (b i) x‖ ^ 2 := by
    funext i
    have : inner ℂ x (b i) = (starRingEnd ℂ) (inner ℂ (b i) x) := (inner_conj_symm _ _).symm
    rw [Complex.reCLM_apply, this, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : Complex.reCLM (inner ℂ x x) = ‖x‖ ^ 2 := by
    rw [Complex.reCLM_apply]
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h2, h3] at h
  exact h

lemma hs_left {b : HilbertBasis ι ℂ H} (s : H →L[ℂ] H) {t : H →L[ℂ] H} (ht : IsHS b t) :
    IsHS b (s * t) := by
  unfold IsHS at *
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (ht.mul_left (‖s‖ ^ 2))
  have := s.le_opNorm (t (b i))
  calc ‖(s * t) (b i)‖ ^ 2 = ‖s (t (b i))‖ ^ 2 := rfl
    _ ≤ (‖s‖ * ‖t (b i)‖) ^ 2 := by gcongr
    _ = ‖s‖ ^ 2 * ‖t (b i)‖ ^ 2 := by ring

lemma hs_star {b : HilbertBasis ι ℂ H} {t : H →L[ℂ] H} (ht : IsHS b t) : IsHS b (star t) := by
  unfold IsHS at *
  set m : ι × ι → ℝ := fun p => ‖inner ℂ (b p.2) (t (b p.1))‖ ^ 2 with hm
  have hrow : ∀ i, HasSum (fun j => m (i, j)) (‖t (b i)‖ ^ 2) := fun i =>
    hs_parseval b (t (b i))
  have hsm : Summable m := by
    refine (summable_prod_of_nonneg (fun p => by positivity)).mpr ⟨fun i => (hrow i).summable, ?_⟩
    simpa [fun i => (hrow i).tsum_eq] using ht
  have hsm2 : Summable (fun p : ι × ι => m (p.2, p.1)) :=
    (Equiv.prodComm ι ι).summable_iff.mpr hsm
  have hcol := ((summable_prod_of_nonneg (fun p : ι × ι => by positivity)).mp hsm2).2
  refine hcol.congr (fun j => ?_)
  have : HasSum (fun i => m (i, j)) (‖(star t) (b j)‖ ^ 2) := by
    have h := hs_parseval b ((star t) (b j))
    convert h using 2 with i
    rw [hm]
    simp only
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      norm_inner_symm]
  exact this.tsum_eq

lemma hs_right {b : HilbertBasis ι ℂ H} (s : H →L[ℂ] H) {t : H →L[ℂ] H} (ht : IsHS b t) :
    IsHS b (t * s) := by
  have h1 := hs_left (star s) (hs_star ht)
  have h2 := hs_star h1
  simpa using h2

lemma hs_rank_one (b : HilbertBasis ι ℂ H) (x0 z : H) :
    IsHS b ((innerSL ℂ x0).smulRight z) := by
  unfold IsHS
  have h := (hs_parseval b x0).summable.mul_right (‖z‖ ^ 2)
  refine h.congr (fun i => ?_)
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul]
  rw [norm_inner_symm]
  ring

end HS

theorem OMA.solution : type_of% @OMA.S_mo_298302.main := by
  intro ι H _ _ _ b a
  refine ⟨fun t ht => hs_right _ (hs_left _ ht), fun h => ?_⟩
  by_cases hx : ∃ x0 : H, x0 ≠ 0
  · obtain ⟨x0, hx0⟩ := hx
    have hn : inner ℂ x0 x0 ≠ 0 := inner_self_ne_zero.mpr hx0
    refine ⟨inner ℂ x0 ((a : H →L[ℂ] H) x0) / inner ℂ x0 x0, ?_⟩
    ext z
    have := congrArg (fun T : H →L[ℂ] H => T x0) (h _ (hs_rank_one b x0 z))
    simp only [mul_apply_eq_comp, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, map_smul] at this
    simp only [smul_apply, one_apply_eq_self]
    rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · push Not at hx
    refine ⟨0, ?_⟩
    ext z
    have : z = 0 := hx z
    simp [this]
