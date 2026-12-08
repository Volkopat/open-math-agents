import OMAStatements.S_mo_229030

open PowerSeries

namespace FdB

theorem hasDerivAt_coeff_pow (P P' : ℝ → PowerSeries ℝ) (x : ℝ)
    (h : ∀ k, HasDerivAt (fun y => coeff k (P y)) (coeff k (P' x)) x) :
    ∀ r n : ℕ, HasDerivAt (fun y => coeff n (P y ^ r))
      (coeff n ((r : PowerSeries ℝ) * P x ^ (r - 1) * P' x)) x := by
  intro r
  induction r with
  | zero =>
    intro n
    simp only [pow_zero, Nat.cast_zero, zero_mul, map_zero]
    exact hasDerivAt_const x _
  | succ r ih =>
    intro n
    have h1 : (fun y => coeff n (P y ^ (r + 1))) =
        fun y => ∑ i ∈ Finset.HasAntidiagonal.antidiagonal n, coeff i.1 (P y ^ r) * coeff i.2 (P y) := by
      funext y
      rw [pow_succ, coeff_mul]
    rw [h1]
    have h2 := HasDerivAt.fun_sum (u := Finset.HasAntidiagonal.antidiagonal n) (x := x)
      (A := fun i y => coeff i.1 (P y ^ r) * coeff i.2 (P y))
      (A' := fun i => coeff i.1 ((r : PowerSeries ℝ) * P x ^ (r - 1) * P' x) * coeff i.2 (P x) +
        coeff i.1 (P x ^ r) * coeff i.2 (P' x))
      (fun i _ => (ih i.1).mul (h i.2))
    have h3 : ((r + 1 : ℕ) : PowerSeries ℝ) * P x ^ (r + 1 - 1) * P' x =
        (r : PowerSeries ℝ) * P x ^ (r - 1) * P' x * P x + P x ^ r * P' x := by
      rcases Nat.eq_zero_or_pos r with hr | hr
      · subst hr; simp
      · have : P x ^ r = P x ^ (r - 1) * P x := by
          rw [← pow_succ]; congr 1; omega
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [this]; ring
    refine h2.congr_deriv ?_
    rw [h3, map_add, coeff_mul, coeff_mul, Finset.sum_add_distrib]

theorem coeff_pow_eq_zero (P : PowerSeries ℝ) (hP : constantCoeff P = 0) (n r : ℕ) (h : n < r) :
    coeff n (P ^ r) = 0 := by
  have h1 : (X : PowerSeries ℝ) ∣ P := X_dvd_iff.mpr hP
  have h2 : (X : PowerSeries ℝ) ^ r ∣ P ^ r := pow_dvd_pow_of_dvd h1 r
  exact X_pow_dvd_iff.mp h2 n h

theorem coeff_pow_tuple (P : PowerSeries ℝ) (r n : ℕ) :
    coeff n (P ^ r) = ∑ c ∈ Finset.Nat.antidiagonalTuple r n, ∏ j, coeff (c j) P := by
  have h1 : P ^ r = ∏ _j : Fin r, P := by simp
  rw [h1, coeff_prod]
  refine Finset.sum_nbij' (fun l => (l : Fin r → ℕ)) (fun c => Finsupp.equivFunOnFinite.symm c)
    ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    rw [Finset.Nat.mem_antidiagonalTuple]
    exact hl.1
  · intro c hc
    rw [Finset.Nat.mem_antidiagonalTuple] at hc
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨hc, Finset.subset_univ _⟩
  · intro l _
    ext i
    simp
  · intro c _
    ext i
    simp
  · intro l _
    rfl

noncomputable def aa (f : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := iteratedDeriv k f x / (k.factorial : ℝ)

noncomputable def PP (f : ℝ → ℝ) (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => if k = 0 then 0 else aa f k x

noncomputable def QQ (f : ℝ → ℝ) (x : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => if k = 0 then 0 else ((k : ℝ) + 1) * aa f (k + 1) x

theorem hasDerivAt_iter (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have h : Differentiable ℝ (iteratedDeriv k f) :=
    hf.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k)
  rw [iteratedDeriv_succ]
  exact (h x).hasDerivAt

theorem hasDerivAt_aa (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => aa f k y) (((k : ℝ) + 1) * aa f (k + 1) x) x := by
  have h := (hasDerivAt_iter f hf k x).div_const (k.factorial : ℝ)
  have e : ((k : ℝ) + 1) * aa f (k + 1) x = iteratedDeriv (k + 1) f x / (k.factorial : ℝ) := by
    unfold aa
    rw [Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  rw [e]
  exact h

theorem hasDerivAt_PP_coeff (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (x : ℝ) (k : ℕ) :
    HasDerivAt (fun y => coeff k (PP f y)) (coeff k (QQ f x)) x := by
  unfold PP QQ
  simp only [coeff_mk]
  by_cases hk : k = 0
  · simp only [hk, if_true]
    exact hasDerivAt_const x _
  · simp only [hk, if_false]
    exact hasDerivAt_aa f hf k x

theorem QQ_eq (f : ℝ → ℝ) (x : ℝ) :
    QQ f x = d⁄dX ℝ (PP f x) - PowerSeries.C (aa f 1 x) := by
  ext k
  rw [map_sub, coeff_derivative, coeff_C]
  unfold QQ PP
  simp only [coeff_mk]
  cases k with
  | zero => simp
  | succ k =>
    simp
    ring

theorem PP_const (f : ℝ → ℝ) (x : ℝ) : constantCoeff (PP f x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [PP]

theorem coeff_nat_mul (r n : ℕ) (A : PowerSeries ℝ) :
    coeff n ((r : PowerSeries ℝ) * A) = (r : ℝ) * coeff n A := by
  rw [← map_natCast (PowerSeries.C : ℝ →+* PowerSeries ℝ), coeff_C_mul]

theorem hasDerivAt_G (f g : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (r : ℕ) (x : ℝ) :
    HasDerivAt (fun y => aa g r (f y)) (((r : ℝ) + 1) * aa g (r + 1) (f x) * aa f 1 x) x := by
  have h1 := hasDerivAt_aa g hg r (f x)
  have h2 : HasDerivAt f (aa f 1 x) x := by
    have := hasDerivAt_iter f hf 0 x
    simpa [aa] using this
  exact h1.comp x h2

noncomputable def VV (f g : ℝ → ℝ) (n : ℕ) (x : ℝ) (r : ℕ) : ℝ :=
  aa g r (f x) * ((r : ℝ) * aa f 1 x * coeff n (PP f x ^ (r - 1)))

theorem hc_step (f : ℝ → ℝ) (n : ℕ) (x : ℝ) (r : ℕ) :
    (((n + 1).factorial : ℕ) : ℝ) * coeff (n + 1) (PP f x ^ r) =
      (n.factorial : ℝ) * ((r : ℝ) * coeff n (PP f x ^ (r - 1) * QQ f x) +
        (r : ℝ) * aa f 1 x * coeff n (PP f x ^ (r - 1))) := by
  have h1 : coeff n (d⁄dX ℝ (PP f x ^ r)) = coeff (n + 1) (PP f x ^ r) * ((n : ℝ) + 1) :=
    coeff_derivative _ _
  have h2 : d⁄dX ℝ (PP f x) = QQ f x + PowerSeries.C (aa f 1 x) := by
    rw [QQ_eq]; ring
  rw [derivative_pow, h2] at h1
  have h3 : (r : PowerSeries ℝ) * PP f x ^ (r - 1) * (QQ f x + PowerSeries.C (aa f 1 x)) =
      PowerSeries.C (r : ℝ) * (PP f x ^ (r - 1) * QQ f x) +
        PowerSeries.C ((r : ℝ) * aa f 1 x) * PP f x ^ (r - 1) := by
    rw [← map_natCast (PowerSeries.C : ℝ →+* PowerSeries ℝ), map_mul]
    ring
  rw [h3, map_add, coeff_C_mul, coeff_C_mul] at h1
  rw [Nat.factorial_succ]
  push_cast
  linear_combination (-(n.factorial : ℝ)) * h1

theorem key (f g : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ n N : ℕ, n + 1 ≤ N → ∀ x : ℝ, iteratedDeriv n (g ∘ f) x =
      (n.factorial : ℝ) * ∑ r ∈ Finset.range N, aa g r (f x) * coeff n (PP f x ^ r) := by
  intro n
  induction n with
  | zero =>
    intro N hN x
    rw [iteratedDeriv_zero, Finset.sum_eq_single 0]
    · simp [aa]
    · intro r _ hr
      rw [coeff_pow_eq_zero _ (PP_const f x) 0 r (by omega)]
      simp
    · intro h
      exfalso
      exact h (Finset.mem_range.mpr (by omega))
  | succ n ih =>
    intro N hN x
    have hIH : iteratedDeriv n (g ∘ f) = fun y => (n.factorial : ℝ) *
        ∑ r ∈ Finset.range N, aa g r (f y) * coeff n (PP f y ^ r) :=
      funext fun y => ih N (by omega) y
    have hd : HasDerivAt (fun y => ∑ r ∈ Finset.range N, aa g r (f y) * coeff n (PP f y ^ r))
        (∑ r ∈ Finset.range N, ((((r : ℝ) + 1) * aa g (r + 1) (f x) * aa f 1 x) *
            coeff n (PP f x ^ r) +
          aa g r (f x) * coeff n ((r : PowerSeries ℝ) * PP f x ^ (r - 1) * QQ f x))) x :=
      HasDerivAt.fun_sum (fun r _ => (hasDerivAt_G f g hf hg r x).mul
        (hasDerivAt_coeff_pow (PP f) (QQ f) x (hasDerivAt_PP_coeff f hf x) r n))
    rw [iteratedDeriv_succ, hIH, (hd.const_mul (n.factorial : ℝ)).deriv]
    have hV : ∑ r ∈ Finset.range N, VV f g n x (r + 1) = ∑ r ∈ Finset.range N, VV f g n x r := by
      have h := Finset.sum_range_sub (VV f g n x) N
      rw [Finset.sum_sub_distrib] at h
      have hN0 : VV f g n x N = 0 := by
        unfold VV
        rw [coeff_pow_eq_zero _ (PP_const f x) n (N - 1) (by omega)]
        simp
      have h0 : VV f g n x 0 = 0 := by simp [VV]
      linarith
    have e1 : ∑ r ∈ Finset.range N, ((((r : ℝ) + 1) * aa g (r + 1) (f x) * aa f 1 x) *
            coeff n (PP f x ^ r) +
          aa g r (f x) * coeff n ((r : PowerSeries ℝ) * PP f x ^ (r - 1) * QQ f x)) =
        ∑ r ∈ Finset.range N, VV f g n x (r + 1) +
          ∑ r ∈ Finset.range N, aa g r (f x) * ((r : ℝ) * coeff n (PP f x ^ (r - 1) * QQ f x)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc (r : PowerSeries ℝ) (PP f x ^ (r - 1)) (QQ f x), coeff_nat_mul]
      unfold VV
      push_cast
      ring
    have e2 : (((n + 1).factorial : ℕ) : ℝ) *
        ∑ r ∈ Finset.range N, aa g r (f x) * coeff (n + 1) (PP f x ^ r) =
        (n.factorial : ℝ) * (∑ r ∈ Finset.range N, VV f g n x r +
          ∑ r ∈ Finset.range N, aa g r (f x) * ((r : ℝ) * coeff n (PP f x ^ (r - 1) * QQ f x))) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := hc_step f n x r
      unfold VV
      calc (((n + 1).factorial : ℕ) : ℝ) * (aa g r (f x) * coeff (n + 1) (PP f x ^ r))
          = aa g r (f x) * ((((n + 1).factorial : ℕ) : ℝ) * coeff (n + 1) (PP f x ^ r)) := by ring
        _ = _ := by rw [this]; ring
    rw [e2, e1, hV]

end FdB

theorem OMA.solution : type_of% @OMA.S_mo_229030.main := by
  intro f g hf hg n hn x
  rw [FdB.key f g hf hg n (n + 1) le_rfl x]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ hfac, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have h0 : PowerSeries.coeff n (FdB.PP f x ^ 0) = 0 := by
    rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]
  rw [h0, mul_zero, zero_add, Finset.Ico_add_one_right_eq_Icc]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hs : ∑ c ∈ (Finset.Nat.antidiagonalTuple r n).filter (fun c => ∀ j, 0 < c j),
      ∏ j, iteratedDeriv (c j) f x / ((c j).factorial : ℝ) =
      ∑ c ∈ Finset.Nat.antidiagonalTuple r n, ∏ j, PowerSeries.coeff (c j) (FdB.PP f x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [FdB.PP, PowerSeries.coeff_mk, if_neg (by have := hc j; omega)]
      rfl
    · push Not at hc
      obtain ⟨j, hj⟩ := hc
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by
        rw [FdB.PP, PowerSeries.coeff_mk, if_pos (by omega)])
  rw [FdB.coeff_pow_tuple, hs]
  rfl
