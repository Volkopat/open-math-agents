import OMAStatements.S_mo_308305

open OMA.S_mo_308305 MeasureTheory Set

lemma sob_memLp_of_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 (volume.restrict (Icc (0:ℝ) 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall hC

lemma sob0_integrableOn {f : ℝ → ℝ} (hf : IsSobolev 0 f) : IntegrableOn f (Icc (0:ℝ) 1) := by
  have : MemLp f 1 (volume.restrict (Icc (0:ℝ) 1)) := hf.mono_exponent (by norm_num)
  exact this.integrable le_rfl

lemma sob0_intervalIntegrable {f : ℝ → ℝ} (hf : IsSobolev 0 f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable f volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
  exact (sob0_integrableOn hf).mono_set (Icc_subset_Icc_right hx.2)

lemma sob_prim_cont {f' : ℝ → ℝ} (c : ℝ) (hf' : IsSobolev 0 f') :
    ContinuousOn (fun x => c + ∫ t in (0:ℝ)..x, f' t) (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := 1) (μ := volume)
    (f := f') (by rw [uIcc_of_le zero_le_one]; exact sob0_integrableOn hf')
  rw [uIcc_of_le zero_le_one] at h
  exact continuousOn_const.add h

lemma sob_mono : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev (k + 1) f → IsSobolev k f
  | 0, f, ⟨f', hf', h⟩ => by
    apply sob_memLp_of_cont
    exact (sob_prim_cont (f 0) hf').congr (fun x hx => h x hx)
  | k + 1, f, ⟨f', hf', h⟩ => ⟨f', sob_mono k f' hf', h⟩

lemma sob_zero : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev k f → IsSobolev 0 f
  | 0, _, h => h
  | k + 1, f, h => sob_zero k f (sob_mono k f h)

lemma sob_cont {k : ℕ} {f : ℝ → ℝ} (hf : IsSobolev (k + 1) f) : ContinuousOn f (Icc 0 1) := by
  obtain ⟨f', hf', h⟩ := hf
  exact (sob_prim_cont (f 0) (sob_zero k f' hf')).congr (fun x hx => h x hx)


lemma sob_prim_ac {f' : ℝ → ℝ} (c : ℝ) (hf' : IsSobolev 0 f') :
    AbsolutelyContinuousOnInterval (fun x => c + ∫ t in (0:ℝ)..x, f' t) 0 1 := by
  have h1 : IntervalIntegrable f' volume 0 1 := sob0_intervalIntegrable hf' ⟨zero_le_one, le_rfl⟩
  have h2 := h1.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have h3 : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 1 :=
    (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
  exact h3.add h2

lemma sob_prod_ftc {f' h' : ℝ → ℝ} (hf' : IsSobolev 0 f') (hh' : IsSobolev 0 h') (c d : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (c + ∫ t in (0:ℝ)..x, f' t) * (d + ∫ t in (0:ℝ)..x, h' t) = c * d +
      ∫ t in (0:ℝ)..x, (f' t * (d + ∫ s in (0:ℝ)..t, h' s) +
        (c + ∫ s in (0:ℝ)..t, f' s) * h' t) := by
  have h1 : IntervalIntegrable f' volume 0 1 := sob0_intervalIntegrable hf' ⟨zero_le_one, le_rfl⟩
  have h2 : IntervalIntegrable h' volume 0 1 := sob0_intervalIntegrable hh' ⟨zero_le_one, le_rfl⟩
  have hsub : uIcc (0:ℝ) x ⊆ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have hF := (sob_prim_ac c hf').mono hsub
  have hG := (sob_prim_ac d hh').mono hsub
  have key := hF.integral_deriv_mul_eq_sub hG
  have hcongr : ∫ t in (0:ℝ)..x, (deriv (fun x => c + ∫ t in (0:ℝ)..x, f' t) t *
        (d + ∫ s in (0:ℝ)..t, h' s) +
      (c + ∫ s in (0:ℝ)..t, f' s) * deriv (fun x => d + ∫ t in (0:ℝ)..x, h' t) t)
      = ∫ t in (0:ℝ)..x, (f' t * (d + ∫ s in (0:ℝ)..t, h' s) +
        (c + ∫ s in (0:ℝ)..t, f' s) * h' t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [h1.ae_hasDerivAt_integral, h2.ae_hasDerivAt_integral] with t ht1 ht2 htm
    have htm' : t ∈ uIcc (0:ℝ) 1 := hsub (uIoc_subset_uIcc htm)
    have e1 := ((ht1 htm' 0 (by simp)).const_add c).deriv
    have e2 := ((ht2 htm' 0 (by simp)).const_add d).deriv
    rw [e1, e2]
  rw [hcongr] at key
  simp only [intervalIntegral.integral_same, add_zero] at key
  linarith


lemma sob_const : ∀ (k : ℕ) (c : ℝ), IsSobolev k (fun _ => c)
  | 0, c => memLp_const c
  | k + 1, c => ⟨fun _ => 0, sob_const k 0, fun x _ => by simp⟩

lemma sob_add : ∀ (k : ℕ) (f g : ℝ → ℝ), IsSobolev k f → IsSobolev k g →
    IsSobolev k (fun x => f x + g x)
  | 0, _, _, hf, hg => hf.add hg
  | k + 1, f, g, ⟨f', hf', h1⟩, ⟨g', hg', h2⟩ => by
    refine ⟨fun x => f' x + g' x, sob_add k f' g' hf' hg', fun x hx => ?_⟩
    beta_reduce
    rw [intervalIntegral.integral_add (sob0_intervalIntegrable (sob_zero k f' hf') hx)
      (sob0_intervalIntegrable (sob_zero k g' hg') hx), h1 x hx, h2 x hx]
    ring

lemma sob_smul : ∀ (k : ℕ) (c : ℝ) (f : ℝ → ℝ), IsSobolev k f → IsSobolev k (fun x => c * f x)
  | 0, c, _, hf => hf.const_mul c
  | k + 1, c, f, ⟨f', hf', h1⟩ => by
    refine ⟨fun x => c * f' x, sob_smul k c f' hf', fun x hx => ?_⟩
    beta_reduce
    rw [intervalIntegral.integral_const_mul, h1 x hx]
    ring

lemma sob_prod_deriv {f h f' h' : ℝ → ℝ} (hf' : IsSobolev 0 f') (hh' : IsSobolev 0 h')
    (e1 : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t)
    (e2 : ∀ x ∈ Icc (0:ℝ) 1, h x = h 0 + ∫ t in (0:ℝ)..x, h' t) :
    ∀ x ∈ Icc (0:ℝ) 1, f x * h x = f 0 * h 0 + ∫ t in (0:ℝ)..x, (f' t * h t + f t * h' t) := by
  intro x hx
  have hmem : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have := sob_prod_ftc hf' hh' (f 0) (h 0) hx
  rw [← e1 x hx, ← e2 x hx] at this
  rw [this]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx.1] at ht
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.trans hx.2⟩
  simp only
  rw [← e1 t ht', ← e2 t ht']

lemma sob_mul_aux : ∀ (k : ℕ) (f h : ℝ → ℝ), IsSobolev k f → IsSobolev (k + 1) h →
    IsSobolev k (fun x => f x * h x)
  | 0, f, h, hf, hh => by
    have hc := sob_cont hh
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine MemLp.of_le_mul (c := C) hf ?_ ?_
    · exact hf.1.mul (hc.aestronglyMeasurable measurableSet_Icc)
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      simp only [norm_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  | k + 1, f, h, ⟨f', hf', e1⟩, hh => by
    obtain ⟨h', hh', e2⟩ := hh
    refine ⟨fun x => f' x * h x + f x * h' x, sob_add k _ _ ?_ ?_, ?_⟩
    · exact sob_mul_aux k f' h hf' (sob_mono (k + 1) h ⟨h', hh', e2⟩)
    · exact sob_mul_aux k f h' (sob_mono k f ⟨f', hf', e1⟩) hh'
    · exact sob_prod_deriv (sob_zero k f' hf') (sob_zero (k + 1) h' hh') e1 e2

lemma sob_mul (j : ℕ) (f h : ℝ → ℝ) (hf : IsSobolev (j + 1) f) (hh : IsSobolev (j + 1) h) :
    IsSobolev (j + 1) (fun x => f x * h x) := by
  obtain ⟨f', hf', e1⟩ := hf
  obtain ⟨h', hh', e2⟩ := hh
  refine ⟨fun x => f' x * h x + f x * h' x, sob_add j _ _ ?_ ?_, ?_⟩
  · exact sob_mul_aux j f' h hf' ⟨h', hh', e2⟩
  · have := sob_mul_aux j h' f hh' ⟨f', hf', e1⟩
    simpa only [mul_comm] using this
  · exact sob_prod_deriv (sob_zero j f' hf') (sob_zero j h' hh') e1 e2

lemma sob_inv_ac {F : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hF : AbsolutelyContinuousOnInterval F 0 1)
    (hmF : ∀ x ∈ uIcc (0:ℝ) 1, m ≤ |F x|) :
    AbsolutelyContinuousOnInterval (fun x => (F x)⁻¹) 0 1 := by
  rw [absolutelyContinuousOnInterval_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hF (ε * m ^ 2) (by positivity)
  refine ⟨δ, hδ, fun E hE hs => ?_⟩
  have h1 := hδ' E hE hs
  have hterm : ∀ i ∈ Finset.range E.1, dist ((F (E.2 i).1)⁻¹) ((F (E.2 i).2)⁻¹) ≤
      dist (F (E.2 i).1) (F (E.2 i).2) / m ^ 2 := by
    intro i hi
    obtain ⟨ha, hb⟩ := hE.1 i hi
    have ha' := hmF _ ha
    have hb' := hmF _ hb
    have hA : F (E.2 i).1 ≠ 0 := fun h => by rw [h, abs_zero] at ha'; linarith
    have hB : F (E.2 i).2 ≠ 0 := fun h => by rw [h, abs_zero] at hb'; linarith
    rw [Real.dist_eq, Real.dist_eq, inv_sub_inv hA hB, abs_div, abs_mul, abs_sub_comm]
    have : m ^ 2 ≤ |F (E.2 i).1| * |F (E.2 i).2| := by
      rw [sq]; exact mul_le_mul ha' hb' hm.le (hm.le.trans ha')
    exact div_le_div₀ (abs_nonneg _) le_rfl (by positivity) this
  calc ∑ i ∈ Finset.range E.1, dist ((F (E.2 i).1)⁻¹) ((F (E.2 i).2)⁻¹)
      ≤ ∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2) / m ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2)) / m ^ 2 := by
        rw [Finset.sum_div]
    _ < ε := by
        rw [div_lt_iff₀ (by positivity)]; exact h1

lemma sob_inv_ftc {f' f : ℝ → ℝ} (hf' : IsSobolev 0 f')
    (e : ∀ x ∈ Icc (0:ℝ) 1, f x = f 0 + ∫ t in (0:ℝ)..x, f' t)
    (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) :
    ∀ x ∈ Icc (0:ℝ) 1, (f x)⁻¹ = (f 0)⁻¹ +
      ∫ t in (0:ℝ)..x, (-(f' t) * ((f t)⁻¹) ^ 2) := by
  intro x hx
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set F : ℝ → ℝ := fun x => f 0 + ∫ t in (0:ℝ)..x, f' t with hFdef
  have hFf : ∀ y ∈ Icc (0:ℝ) 1, F y = f y := fun y hy => (e y hy).symm
  have hcont : ContinuousOn F (Icc 0 1) := sob_prim_cont (f 0) hf'
  obtain ⟨y0, hy0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hcont
  have hm : 0 < F y0 := by rw [hFf y0 hy0]; exact hpos y0 hy0
  have hmF : ∀ y ∈ uIcc (0:ℝ) 1, F y0 ≤ |F y| := by
    intro y hy
    rw [uIcc_of_le zero_le_one] at hy
    have := hmin hy
    have hp : 0 < F y := by rw [hFf y hy]; exact hpos y hy
    rw [abs_of_pos hp]; exact this
  have hsub : uIcc (0:ℝ) x ⊆ uIcc 0 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have hU := ((sob_inv_ac hm (sob_prim_ac (f 0) hf') hmF)).mono hsub
  have key : ∫ t in (0:ℝ)..x, deriv (fun y => (F y)⁻¹) t = (F x)⁻¹ - (F 0)⁻¹ :=
    hU.integral_deriv_eq_sub
  have h1 : IntervalIntegrable f' volume 0 1 := sob0_intervalIntegrable hf' ⟨zero_le_one, le_rfl⟩
  have hcongr : ∫ t in (0:ℝ)..x, deriv (fun y => (F y)⁻¹) t =
      ∫ t in (0:ℝ)..x, (-(f' t) * ((f t)⁻¹) ^ 2) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [h1.ae_hasDerivAt_integral] with t ht htm
    have htm' : t ∈ uIcc (0:ℝ) 1 := hsub (uIoc_subset_uIcc htm)
    have htI : t ∈ Icc (0:ℝ) 1 := by rwa [uIcc_of_le zero_le_one] at htm'
    have hd : HasDerivAt F (f' t) t := (ht htm' 0 (by simp)).const_add (f 0)
    have hne : F t ≠ 0 := by rw [hFf t htI]; exact (hpos t htI).ne'
    have := (hd.inv hne).deriv
    rw [show deriv (fun y => (F y)⁻¹) t = deriv F⁻¹ t from rfl, this, hFf t htI, inv_pow]
    field_simp
  rw [hcongr] at key
  have hx0 : F x = f x := hFf x hx
  have hf0 : F 0 = f 0 := hFf 0 h0
  rw [hx0, hf0] at key
  linarith

lemma sob_inv : ∀ (k : ℕ) (f : ℝ → ℝ), IsSobolev (k + 1) f → (∀ x ∈ Icc (0:ℝ) 1, 0 < f x) →
    IsSobolev (k + 1) (fun x => (f x)⁻¹)
  | 0, f, hf, hpos => by
    obtain ⟨f', hf', e⟩ := hf
    refine ⟨fun t => -(f' t) * ((f t)⁻¹) ^ 2, ?_, sob_inv_ftc hf' e hpos⟩
    have hc : ContinuousOn (fun t => ((f t)⁻¹) ^ 2) (Icc 0 1) :=
      ((sob_cont ⟨f', hf', e⟩).inv₀ (fun x hx => (hpos x hx).ne')).pow 2
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine MemLp.of_le_mul (c := C) hf' ?_ ?_
    · exact (hf'.1.neg).mul (hc.aestronglyMeasurable measurableSet_Icc)
    · rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      simp only [norm_mul, norm_neg]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)
  | k + 1, f, hf, hpos => by
    obtain ⟨f', hf', e⟩ := hf
    have hu := sob_inv k f (sob_mono (k + 1) f ⟨f', hf', e⟩) hpos
    refine ⟨fun t => -(f' t) * ((f t)⁻¹) ^ 2, ?_, sob_inv_ftc (sob_zero (k + 1) f' hf') e hpos⟩
    have h1 := sob_mul k (fun t => (-1) * f' t) (fun t => (f t)⁻¹ * (f t)⁻¹)
      (sob_smul (k + 1) (-1) f' hf') (sob_mul k _ _ hu hu)
    convert h1 using 2 with t
    ring

theorem OMA.solution : type_of% @OMA.S_mo_308305.main := by
  intro k g h1 h2
  exact sob_inv k g h1 h2
