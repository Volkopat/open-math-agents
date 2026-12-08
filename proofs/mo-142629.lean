import OMAStatements.S_mo_142629

open OMA.S_mo_142629 Filter Topology

/-- Alternating series test with bounded variation, for complex terms. -/
lemma alt_conv (h : ℕ → ℂ) (h0 : Tendsto h atTop (𝓝 0))
    (hv : Summable (fun n => ‖h (n + 1) - h n‖)) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n * h n) atTop (𝓝 L) := by
  have hd : Summable (fun k : ℕ => h (2 * k) - h (2 * k + 1)) := by
    apply Summable.of_norm
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b hab => by simpa using hab
    have := hv.comp_injective hinj
    refine this.congr (fun k => ?_)
    simp only [Function.comp]
    exact norm_sub_rev _ _
  obtain ⟨L, hL⟩ := hd
  have hU := hL.tendsto_sum_nat
  have hS2 : ∀ M : ℕ, ∑ n ∈ Finset.range (2 * M), (-1 : ℂ) ^ n * h n
      = ∑ k ∈ Finset.range M, (h (2 * k) - h (2 * k + 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have e1 : (-1 : ℂ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
      have e2 : (-1 : ℂ) ^ (2 * M + 1) = -1 := by rw [pow_succ, e1]; norm_num
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ, e1, e2]
      ring
  have heven : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (2 * M), (-1 : ℂ) ^ n * h n)
      atTop (𝓝 L) := by
    have : (fun M : ℕ => ∑ n ∈ Finset.range (2 * M), (-1 : ℂ) ^ n * h n)
        = fun M => ∑ k ∈ Finset.range M, (h (2 * k) - h (2 * k + 1)) := funext hS2
    rw [this]
    exact hU
  have hodd : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (2 * M + 1), (-1 : ℂ) ^ n * h n)
      atTop (𝓝 L) := by
    have h2 : Tendsto (fun M : ℕ => h (2 * M)) atTop (𝓝 0) :=
      h0.comp (Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩)
    have h3 := heven.add h2
    rw [add_zero] at h3
    refine h3.congr (fun M => ?_)
    have e1 : (-1 : ℂ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
    rw [Finset.sum_range_succ, e1, one_mul]
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 heven) ε hε
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hodd) ε hε
  refine ⟨2 * (N1 + N2), fun N hN => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' N
  · exact hN1 k (by omega)
  · exact hN2 k (by omega)

lemma cpow_diff_bound (w : ℂ) (hw : 0 < w.re) (n : ℕ) (hn : 1 ≤ n) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-w) - (n : ℂ) ^ (-w)‖ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) (n + 1),
      HasDerivWithinAt (fun t : ℝ => (t : ℂ) ^ (-w)) (-w * (t : ℂ) ^ (-w - 1))
        (Set.Icc (n : ℝ) (n + 1)) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hpos ht.1
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-w)) (-w * (t : ℂ) ^ (-w - 1) * 1) (t : ℂ) :=
      (hasDerivAt_id' (t : ℂ)).cpow_const (Or.inl (by simpa using ht0))
    have h2 := h1.comp_ofReal
    simpa using h2.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (n : ℝ) (n + 1),
      ‖-w * (t : ℂ) ^ (-w - 1)‖ ≤ ‖w‖ * (n : ℝ) ^ (-w.re - 1) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hpos ht.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact Real.rpow_le_rpow_of_nonpos hpos ht.1 (by linarith)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (n : ℝ) (n + 1)) (Set.left_mem_Icc.2 (by linarith))
    (Set.right_mem_Icc.2 (by linarith))
  simp only [add_sub_cancel_left, norm_one, mul_one] at this
  push_cast at this ⊢
  exact this

lemma alt_conv_cpow (w : ℂ) (hw : 0 < w.re) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n : ℂ) ^ w)
      atTop (𝓝 L) := by
  have h0 : Tendsto (fun n : ℕ => (n : ℂ) ^ (-w)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : Tendsto (fun n : ℕ => (n : ℝ) ^ (-w.re)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hw).comp tendsto_natCast_atTop_atTop
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp
  have hv : Summable (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) ^ (-w) - (n : ℂ) ^ (-w)‖) := by
    have hr : Summable (fun n : ℕ => ‖w‖ * (n : ℝ) ^ (-w.re - 1)) :=
      (Real.summable_nat_rpow.2 (by linarith)).mul_left ‖w‖
    have hr1 := (summable_nat_add_iff 1).2 hr
    refine (summable_nat_add_iff 1).1 ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hr1
    have := cpow_diff_bound w hw (n + 1) (by omega)
    simpa using this
  obtain ⟨L, hL⟩ := alt_conv (fun n : ℕ => (n : ℂ) ^ (-w)) h0 hv
  refine ⟨L, ?_⟩
  refine hL.congr (fun N => Finset.sum_congr rfl (fun n _ => ?_))
  rw [Complex.cpow_neg, div_eq_mul_inv]

lemma sum_Icc_eq (g : ℕ → ℂ) (h0 : g 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, g n = ∑ n ∈ Finset.range (N + 1), g n := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (N + 1)]

lemma alg_aux (L T Ev Od P : ℂ) (hP : P ≠ 0) (hsum : Ev + Od = T) (hEv : Ev = 1 / P * T)
    (hL : L = Ev + -Od) : L = -((1 - 2 / P) * T) := by
  have hOd : Od = T - Ev := by rw [← hsum]; ring
  rw [hL, hOd, hEv]
  field_simp
  ring

lemma zeta_alt (w : ℂ) (hw : 1 < w.re) (L : ℂ)
    (hL : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n : ℂ) ^ w) atTop (𝓝 L)) :
    L = -((1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w) := by
  have hg : Summable (fun n : ℕ => 1 / (n : ℂ) ^ w) := Complex.summable_one_div_nat_cpow.2 hw
  have hb : Summable (fun n : ℕ => (-1 : ℂ) ^ n / (n : ℂ) ^ w) := by
    refine Summable.of_norm (hg.norm.congr (fun n => ?_))
    simp
  have hLb := tendsto_nhds_unique hL hb.hasSum.tendsto_sum_nat
  have hnz : (2 : ℂ) ^ w ≠ 0 := by
    intro h
    rw [Complex.cpow_eq_zero_iff] at h
    exact two_ne_zero h.1
  have hge : Summable (fun k : ℕ => 1 / ((2 * k : ℕ) : ℂ) ^ w) :=
    hg.comp_injective (fun a b hab => by simpa using hab)
  have hgo : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℂ) ^ w) :=
    hg.comp_injective (fun a b hab => by simpa using hab)
  have hbe : Summable (fun k : ℕ => (-1 : ℂ) ^ (2 * k) / ((2 * k : ℕ) : ℂ) ^ w) :=
    hb.comp_injective (fun a b hab => by simpa using hab)
  have hbo : Summable (fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ) ^ w) :=
    hb.comp_injective (fun a b hab => by simpa using hab)
  have hsum_g := tsum_even_add_odd (f := fun n : ℕ => 1 / (n : ℂ) ^ w) hge hgo
  have hsum_b := tsum_even_add_odd (f := fun n : ℕ => (-1 : ℂ) ^ n / (n : ℂ) ^ w) hbe hbo
  have hev : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k) / ((2 * k : ℕ) : ℂ) ^ w
      = 1 / ((2 * k : ℕ) : ℂ) ^ w := by
    intro k
    rw [pow_mul]; norm_num
  have hod : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ) ^ w
      = -(1 / ((2 * k + 1 : ℕ) : ℂ) ^ w) := by
    intro k
    rw [pow_succ, pow_mul]; norm_num [neg_div]
  rw [tsum_congr hev, tsum_congr hod, tsum_neg] at hsum_b
  have hEv : ∑' k : ℕ, 1 / ((2 * k : ℕ) : ℂ) ^ w
      = (1 / (2 : ℂ) ^ w) * ∑' k : ℕ, 1 / (k : ℂ) ^ w := by
    rw [← tsum_mul_left]
    refine tsum_congr (fun k => ?_)
    rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Nat.cast_ofNat]
    simp only [one_div, mul_inv]
  rw [zeta_eq_tsum_one_div_nat_cpow hw, Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one]
  exact alg_aux _ _ _ _ _ hnz hsum_g hEv (hLb.trans hsum_b.symm)

lemma norm_gen (s : ℂ) (j k : ℕ) (hk : 0 < k) (x : ℝ) (hx : 0 ≤ x) :
    ‖(-1 : ℂ) ^ j * (x : ℂ) / (k : ℂ) ^ s‖ = x / (k : ℝ) ^ s.re := by
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_natCast_cpow_of_pos hk]

lemma summable_iff_of_bounds (F u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (a b : ℝ) (ha : 0 < a)
    (h1 : ∀ n, a * u n ≤ F n) (h2 : ∀ n, F n ≤ b * u n) : Summable F ↔ Summable u := by
  constructor
  · intro hF
    exact Summable.of_nonneg_of_le hu (fun n => (le_div_iff₀' ha).2 (h1 n)) (hF.div_const a)
  · intro hs
    exact Summable.of_nonneg_of_le (fun n => le_trans (mul_nonneg ha.le (hu n)) (h1 n)) h2
      (hs.mul_left b)

lemma summable_u_iff (σ : ℝ) : Summable (fun n : ℕ => (n : ℝ) ^ (1 - σ)) ↔ 2 < σ := by
  rw [Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

lemma abs_summable_first (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖(-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)) / (n : ℂ) ^ s‖) ↔ 2 < s.re := by
  rw [← summable_u_iff]
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; norm_num at hs
  refine summable_iff_of_bounds _ _ (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) 1 3
    one_pos (fun n => ?_) (fun n => ?_)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (1 - s.re) ≠ 0 := by linarith
      simp [Real.zero_rpow this]
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have e : (1 + 2 * (n : ℂ)) = ((1 + 2 * (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [e, norm_gen s n n hn _ (by positivity), Real.rpow_sub hnpos, Real.rpow_one, one_mul]
      gcongr
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (1 - s.re) ≠ 0 := by linarith
      simp [Real.zero_rpow this, Complex.zero_cpow hs0]
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have e : (1 + 2 * (n : ℂ)) = ((1 + 2 * (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [e, norm_gen s n n hn _ (by positivity), Real.rpow_sub hnpos, Real.rpow_one]
      calc (1 + 2 * (n : ℝ)) / (n : ℝ) ^ s.re ≤ (3 * (n : ℝ)) / (n : ℝ) ^ s.re := by
            gcongr
            have : (1 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
        _ = 3 * ((n : ℝ) / (n : ℝ) ^ s.re) := by ring

lemma abs_summable_second (s : ℂ) :
    Summable (fun n : ℕ =>
      ‖(-1 : ℂ) ^ (n + 1) * (1 + 2 * (n : ℂ)) / ((n : ℂ) + 1) ^ s‖) ↔ 2 < s.re := by
  rw [← summable_u_iff, ← summable_nat_add_iff 1 (f := fun n : ℕ => (n : ℝ) ^ (1 - s.re))]
  refine summable_iff_of_bounds _ _ (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) 1 2
    one_pos (fun n => ?_) (fun n => ?_)
  · have hn : 0 < n + 1 := Nat.succ_pos n
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have e : (1 + 2 * (n : ℂ)) = ((1 + 2 * (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have e2 : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [e, e2, norm_gen s (n + 1) (n + 1) hn _ (by positivity), Real.rpow_sub hnpos,
      Real.rpow_one, one_mul]
    gcongr
    push_cast
    linarith
  · have hn : 0 < n + 1 := Nat.succ_pos n
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have e : (1 + 2 * (n : ℂ)) = ((1 + 2 * (n : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    have e2 : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [e, e2, norm_gen s (n + 1) (n + 1) hn _ (by positivity), Real.rpow_sub hnpos,
      Real.rpow_one]
    calc (1 + 2 * (n : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ s.re
        ≤ (2 * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ s.re := by
          gcongr
          push_cast
          linarith
      _ = 2 * (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ s.re) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_142629.main := by
  intro s hs
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at hs; norm_num at hs
  have hs1re : 0 < (s - 1).re := by simp; linarith
  have hs1 : s - 1 ≠ 0 := by intro h; rw [h] at hs1re; simp at hs1re
  have h1s : 1 - s ≠ 0 := by intro h; apply hs1; linear_combination -h
  obtain ⟨L, hL⟩ := alt_conv_cpow s (by linarith)
  obtain ⟨L', hL'⟩ := alt_conv_cpow (s - 1) hs1re
  have hLs := hL.comp (tendsto_add_atTop_nat 1)
  have hL's := hL'.comp (tendsto_add_atTop_nat 1)
  have t1 : ∀ n : ℕ, (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)) / (n : ℂ) ^ s
      = (-1 : ℂ) ^ n / (n : ℂ) ^ s + 2 * ((-1 : ℂ) ^ n / (n : ℂ) ^ (s - 1)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0, Complex.zero_cpow hs1]
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hnz : (n : ℂ) ^ s ≠ 0 := by
        intro h; rw [Complex.cpow_eq_zero_iff] at h; exact hn0 h.1
      rw [Complex.cpow_sub _ _ hn0, Complex.cpow_one]
      field_simp
  have t2 : ∀ n : ℕ, (-1 : ℂ) ^ (n + 1) * (1 + 2 * (n : ℂ)) / ((n : ℂ) + 1) ^ s
      = 2 * ((-1 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (s - 1))
        - (-1 : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) ^ s := by
    intro n
    have hn0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnz : ((n : ℂ) + 1) ^ s ≠ 0 := by
      intro h; rw [Complex.cpow_eq_zero_iff] at h; exact hn0 h.1
    push_cast
    rw [Complex.cpow_sub _ _ hn0, Complex.cpow_one]
    field_simp
    ring
  have hS1 : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ n * (1 + 2 * (n : ℂ)) / (n : ℂ) ^ s)
      = fun N => (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n / (n : ℂ) ^ s)
        + 2 * ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n / (n : ℂ) ^ (s - 1) := by
    funext N
    rw [sum_Icc_eq _ (by simp [Complex.zero_cpow hs0]) N, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => t1 n)
  have hS2 : (fun N : ℕ => ∑ n ∈ Finset.range N,
        (-1 : ℂ) ^ (n + 1) * (1 + 2 * (n : ℂ)) / ((n : ℂ) + 1) ^ s)
      = fun N => 2 * (∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n / (n : ℂ) ^ (s - 1))
        - ∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n / (n : ℂ) ^ s := by
    funext N
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have := Finset.sum_range_succ'
      (fun m : ℕ => 2 * ((-1 : ℂ) ^ m / (m : ℂ) ^ (s - 1)) - (-1 : ℂ) ^ m / (m : ℂ) ^ s) N
    rw [this]
    have hz : 2 * ((-1 : ℂ) ^ 0 / ((0 : ℕ) : ℂ) ^ (s - 1)) - (-1 : ℂ) ^ 0 / ((0 : ℕ) : ℂ) ^ s = 0 := by
      simp [Complex.zero_cpow hs0, Complex.zero_cpow hs1]
    rw [hz, add_zero]
    exact Finset.sum_congr rfl (fun n _ => t2 n)
  have hE : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (n + 1) / (n : ℂ) ^ (s - 1))
      = fun N => -∑ n ∈ Finset.range (N + 1), (-1 : ℂ) ^ n / (n : ℂ) ^ (s - 1) := by
    funext N
    rw [sum_Icc_eq _ (by simp [Complex.zero_cpow hs1]) N, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [pow_succ]
    ring
  refine ⟨L + 2 * L', 2 * L' - L, -L', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS1]
    exact hLs.add (hL's.const_mul 2)
  · rw [hS2]
    exact (hL's.const_mul 2).sub hLs
  · rw [hE]
    exact hL's.neg
  · field_simp
    ring
  · intro h2
    have hz := zeta_alt (s - 1) (by simp; linarith) L' hL'
    have e : (1 : ℂ) - (s - 1) = 2 - s := by ring
    rw [e] at hz
    rw [hz]
    ring
  · exact abs_summable_first s hs
  · exact abs_summable_second s
