import OMAStatements.S_mo_196438

open MeasureTheory ProbabilityTheory Complex

lemma mo196438_exp_sub_one_le (z : ℂ) (hz : z.re ≤ 0) : ‖cexp z - 1‖ ≤ ‖z‖ := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s : ℝ => cexp (s * z) - 1) (f' := fun s => z * cexp (s * z))
    (a := 0) (b := 1) (B := fun s => s * ‖z‖) (B' := fun _ => ‖z‖)
    (by
      apply Continuous.continuousOn
      fun_prop)
    (by
      intro x _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z x := by
        simpa using (hasDerivAt_id x).ofReal_comp.mul_const z
      have h2 := (h1.cexp).sub_const 1
      simpa [mul_comm] using h2.hasDerivWithinAt)
    (by simp)
    (fun x => by simpa using (hasDerivAt_id x).mul_const ‖z‖)
    (by
      intro x hx
      rw [norm_mul, Complex.norm_exp]
      have : x * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.1 hz
      simp only [Complex.re_ofReal_mul]
      calc ‖z‖ * Real.exp (x * z.re) ≤ ‖z‖ * 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 this) (norm_nonneg _)
        _ = ‖z‖ := mul_one _)
  have := key (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa using this

lemma mo196438_exp_sub_one_sub_le (w : ℂ) (hw : w.re ≤ 0) :
    ‖cexp w - 1 - w‖ ≤ ‖w‖ ^ 2 / 2 := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun s : ℝ => cexp (s * w) - 1 - s * w) (f' := fun s => w * cexp (s * w) - w)
    (a := 0) (b := 1) (B := fun s => s ^ 2 * ‖w‖ ^ 2 / 2) (B' := fun s => s * ‖w‖ ^ 2)
    (by
      apply Continuous.continuousOn
      fun_prop)
    (by
      intro x _
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w x := by
        simpa using (hasDerivAt_id x).ofReal_comp.mul_const w
      have h2 : HasDerivAt (fun s : ℝ => cexp (s * w) - 1 - s * w) (cexp (x * w) * w - w) x :=
        ((h1.cexp).sub_const 1).sub h1
      have e : w * cexp (x * w) - w = cexp (x * w) * w - w := by ring
      rw [e]
      exact h2.hasDerivWithinAt)
    (by simp)
    (fun x => by
      have := ((hasDerivAt_pow 2 x).mul_const (‖w‖ ^ 2)).div_const 2
      exact this.congr_deriv (by simp; ring))
    (by
      intro x hx
      have h0 : (x : ℂ) * w = ((x : ℂ) * w) := rfl
      have hre : ((x : ℂ) * w).re ≤ 0 := by
        simp only [Complex.re_ofReal_mul]
        exact mul_nonpos_of_nonneg_of_nonpos hx.1 hw
      have := mo196438_exp_sub_one_le _ hre
      have e : w * cexp (x * w) - w = w * (cexp (x * w) - 1) := by ring
      rw [e, norm_mul]
      calc ‖w‖ * ‖cexp (x * w) - 1‖ ≤ ‖w‖ * ‖(x : ℂ) * w‖ :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = x * ‖w‖ ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
            ring)
  have := key (x := 1) ⟨zero_le_one, le_rfl⟩
  simpa using this


lemma mo196438_pow_sub_pow (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have e : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + (x - y) * y ^ k := by ring
    rw [e]
    calc ‖x * (x ^ k - y ^ k) + (x - y) * y ^ k‖
        ≤ ‖x * (x ^ k - y ^ k)‖ + ‖(x - y) * y ^ k‖ := norm_add_le _ _
      _ ≤ ‖x ^ k - y ^ k‖ + ‖x - y‖ := by
          rw [norm_mul, norm_mul, norm_pow]
          have h1 : ‖x‖ * ‖x ^ k - y ^ k‖ ≤ 1 * ‖x ^ k - y ^ k‖ :=
            mul_le_mul_of_nonneg_right hx (norm_nonneg _)
          have h2 : ‖y‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
          have h3 : ‖x - y‖ * ‖y‖ ^ k ≤ ‖x - y‖ * 1 :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          linarith
      _ ≤ ((k + 1 : ℕ) : ℝ) * ‖x - y‖ := by
          push_cast
          nlinarith

lemma mo196438_poisson_vs_pow (a : ℂ) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    ‖cexp (n * (a - 1)) - a ^ n‖ ≤ (n / 2 : ℝ) * ‖a - 1‖ ^ 2 := by
  have hre : (a - 1).re ≤ 0 := by
    have := Complex.re_le_norm a
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hx : ‖cexp (a - 1)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_one_iff.2 hre
  have e : cexp (n * (a - 1)) = cexp (a - 1) ^ n := by
    rw [← Complex.exp_nat_mul]
  rw [e]
  have h1 := mo196438_pow_sub_pow (cexp (a - 1)) a hx ha n
  have h2 := mo196438_exp_sub_one_sub_le (a - 1) hre
  have h3 : cexp (a - 1) - a = cexp (a - 1) - 1 - (a - 1) := by ring
  rw [h3] at h1
  calc ‖cexp (a - 1) ^ n - a ^ n‖ ≤ n * ‖cexp (a - 1) - 1 - (a - 1)‖ := h1
    _ ≤ n * (‖a - 1‖ ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = (n / 2 : ℝ) * ‖a - 1‖ ^ 2 := by ring

lemma mo196438_charFun_sum {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y P)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) P P) (n : ℕ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ k ∈ Finset.range n, Y k ω)) t = (charFun (P.map (Y 0)) t) ^ n := by
  have mX : ∀ i, AEMeasurable (Y i) P := fun i => (hid i).aemeasurable_fst
  rw [(hind.restrict (Finset.range n)).charFun_map_fun_finsetSum_eq_prod (fun i _ => mX i)]
  simp [fun i => (hid i).map_eq]

lemma mo196438_exists_cp {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y P)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) P P) (n : ℕ) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      ∀ t : ℝ, charFun ρ t = cexp (n * (charFun (P.map (Y 0)) t - 1)) := by
  have mX : ∀ i, AEMeasurable (Y i) P := fun i => (hid i).aemeasurable_fst
  set pw : ℕ → Measure ℝ := fun k => P.map (fun ω => ∑ j ∈ Finset.range k, Y j ω) with hpw
  have hpwp : ∀ k, IsProbabilityMeasure (pw k) := fun k =>
    Measure.isProbabilityMeasure_map (Finset.aemeasurable_fun_sum _ fun j _ => mX j)
  set p : ℕ → ℝ := fun k => Real.exp (-(n : ℝ)) * (n : ℝ) ^ k / (k.factorial : ℝ) with hp
  have hp0 : ∀ k, 0 ≤ p k := fun k => by positivity
  have hp1 : HasSum p 1 := by
    have := hasSum_one_poissonMeasure (n : NNReal)
    simpa [hp] using this
  set ρ : Measure ℝ := Measure.sum (fun k => ENNReal.ofReal (p k) • pw k) with hρ
  have hρuniv : ρ Set.univ = 1 := by
    rw [hρ, Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp0 hp1.summable, hp1.tsum_eq]
    simp
  have : IsProbabilityMeasure ρ := ⟨hρuniv⟩
  refine ⟨ρ, inferInstance, fun t => ?_⟩
  have hint : Integrable (fun x : ℝ => cexp (inner ℝ x t * Complex.I)) ρ := by
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact (by fun_prop : Continuous fun x : ℝ => cexp (inner ℝ x t * Complex.I)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [Complex.norm_exp]
      simp
  rw [charFun_apply, hρ, integral_sum_measure (by simpa [hρ] using hint)]
  have hk : ∀ k, ∫ x, cexp (inner ℝ x t * Complex.I) ∂(ENNReal.ofReal (p k) • pw k)
      = (p k : ℂ) * (charFun (P.map (Y 0)) t) ^ k := by
    intro k
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hp0 k), ← charFun_apply,
      hpw, mo196438_charFun_sum P Y hind hid k t]
    simp [Complex.real_smul]
  simp_rw [hk]
  set a := charFun (P.map (Y 0)) t
  have h1 : ∀ k, (p k : ℂ) * a ^ k
      = (Real.exp (-(n : ℝ)) : ℂ) * (((n : ℂ) * a) ^ k / (k.factorial : ℂ)) := by
    intro k
    simp only [hp]
    push_cast
    rw [mul_pow]
    ring
  simp_rw [h1]
  rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp ((n : ℂ) * a)).tsum_eq,
    ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma mo196438_moments {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (hind : iIndepFun Y P)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hY : MemLp (Y 0) 2 P) (n : ℕ) (hn : 1 ≤ n) :
    ∫ ω, ∑ k ∈ Finset.range n, Y k ω ∂P = n * ∫ ω, Y 0 ω ∂P ∧
    ∫ ω, (Y 0 ω) ^ 2 ∂P ≤ (∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ 2 ∂P) / n := by
  have hk : ∀ k, MemLp (Y k) 2 P := fun k => (hid k).symm.memLp_snd hY
  have hint : ∀ k, Integrable (Y k) P := fun k => (hk k).integrable one_le_two
  have hmean : ∫ ω, ∑ k ∈ Finset.range n, Y k ω ∂P = n * ∫ ω, Y 0 ω ∂P := by
    rw [integral_finsetSum _ (fun k _ => hint k)]
    rw [Finset.sum_congr rfl (fun k _ => (hid k).integral_eq)]
    simp
  refine ⟨hmean, ?_⟩
  have hvar := IndepFun.variance_sum (μ := P) (X := Y) (s := Finset.range n)
    (fun i _ => hk i) (fun i _ j _ hij => hind.indepFun hij)
  have hsum : (∑ i ∈ Finset.range n, Y i) = fun ω => ∑ k ∈ Finset.range n, Y k ω := by
    funext ω; simp
  have hS : MemLp (fun ω => ∑ k ∈ Finset.range n, Y k ω) 2 P := by
    rw [← hsum]
    exact memLp_finsetSum' _ (fun i _ => hk i)
  rw [hsum, variance_eq_sub hS] at hvar
  rw [Finset.sum_congr rfl (fun k _ => (hid k).variance_eq), Finset.sum_const, Finset.card_range,
    variance_eq_sub hY] at hvar
  simp only [Pi.pow_apply] at hvar
  rw [hmean] at hvar
  simp only [nsmul_eq_mul] at hvar
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  rw [le_div_iff₀ hn0]
  nlinarith [sq_nonneg (∫ ω, Y 0 ω ∂P), mul_nonneg (sub_nonneg.2 hn') (sq_nonneg (∫ ω, Y 0 ω ∂P)),
    mul_nonneg (sub_nonneg.2 hn') (mul_nonneg hn0.le (sq_nonneg (∫ ω, Y 0 ω ∂P)))]

lemma mo196438_charFun_sub_one {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : MemLp Z 2 P) (t : ℝ) :
    ‖charFun (P.map Z) t - 1‖ ≤ |t| * |∫ ω, Z ω ∂P| + t ^ 2 * (∫ ω, (Z ω) ^ 2 ∂P) / 2 := by
  have hm : AEMeasurable Z P := hZ.aestronglyMeasurable.aemeasurable
  have hZ1 : Integrable Z P := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω => (Z ω) ^ 2) P := hZ.integrable_sq
  set w : Ω → ℂ := fun ω => ((t * Z ω : ℝ) : ℂ) * Complex.I with hw
  have hwint : Integrable w P := by
    refine Integrable.mul_const ?_ _
    exact (hZ1.const_mul t).ofReal
  have hmeas : AEStronglyMeasurable (fun ω => cexp (w ω)) P := by
    have : Continuous fun x : ℝ => cexp (((t * x : ℝ) : ℂ) * Complex.I) := by fun_prop
    exact this.comp_aestronglyMeasurable hZ.aestronglyMeasurable
  have hexpint : Integrable (fun ω => cexp (w ω)) P := by
    refine Integrable.of_bound (C := 1) hmeas (Filter.Eventually.of_forall fun ω => ?_)
    rw [Complex.norm_exp]
    simp [hw]
  have ha : charFun (P.map Z) t = ∫ ω, cexp (w ω) ∂P := by
    rw [charFun_apply_real, integral_map hm]
    · congr 1
      funext ω
      simp [hw]
    · have : Continuous fun x : ℝ => cexp (t * x * Complex.I) := by fun_prop
      exact this.aestronglyMeasurable
  have hR : charFun (P.map Z) t - 1
      = (∫ ω, (cexp (w ω) - 1 - w ω) ∂P) + ∫ ω, w ω ∂P := by
    rw [ha, ← integral_add]
    · have : ∫ ω, (cexp (w ω) - 1 - w ω + w ω) ∂P = ∫ ω, (cexp (w ω) - 1) ∂P := by
        congr 1; funext ω; ring
      rw [this, integral_sub hexpint (integrable_const _)]
      simp
    · exact (hexpint.sub (integrable_const _)).sub hwint
    · exact hwint
  have hwre : ∀ ω, (w ω).re ≤ 0 := by
    intro ω; simp [hw]
  have hbound : ∀ ω, ‖cexp (w ω) - 1 - w ω‖ ≤ t ^ 2 * (Z ω) ^ 2 / 2 := by
    intro ω
    have := mo196438_exp_sub_one_sub_le (w ω) (hwre ω)
    have hn : ‖w ω‖ ^ 2 = t ^ 2 * (Z ω) ^ 2 := by
      simp only [hw, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      rw [mul_pow, sq_abs, sq_abs]
    linarith
  have hRint : Integrable (fun ω => cexp (w ω) - 1 - w ω) P :=
    (hexpint.sub (integrable_const _)).sub hwint
  have h1 : ‖∫ ω, (cexp (w ω) - 1 - w ω) ∂P‖ ≤ t ^ 2 * (∫ ω, (Z ω) ^ 2 ∂P) / 2 := by
    calc ‖∫ ω, (cexp (w ω) - 1 - w ω) ∂P‖
        ≤ ∫ ω, t ^ 2 * (Z ω) ^ 2 / 2 ∂P :=
          norm_integral_le_of_norm_le ((hZ2.const_mul (t ^ 2)).div_const 2)
            (Filter.Eventually.of_forall hbound)
      _ = t ^ 2 * (∫ ω, (Z ω) ^ 2 ∂P) / 2 := by
          rw [integral_div, integral_const_mul]
  have h2 : ‖∫ ω, w ω ∂P‖ = |t| * |∫ ω, Z ω ∂P| := by
    have : ∫ ω, w ω ∂P = ((t * ∫ ω, Z ω ∂P : ℝ) : ℂ) * Complex.I := by
      simp only [hw]
      rw [integral_mul_const, integral_complex_ofReal, integral_const_mul]
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  rw [hR]
  calc _ ≤ ‖∫ ω, (cexp (w ω) - 1 - w ω) ∂P‖ + ‖∫ ω, w ω ∂P‖ := norm_add_le _ _
    _ ≤ _ := by rw [h2]; linarith

theorem OMA.solution : type_of% @OMA.S_mo_196438.main := by
  intro Ω _ P _ Y hind hid n hn
  obtain ⟨ρ, hρp, hρc⟩ := mo196438_exists_cp P Y hind hid n
  refine ⟨ρ, hρp, hρc, fun t => ?_⟩
  have hprob : IsProbabilityMeasure (P.map (Y 0)) :=
    Measure.isProbabilityMeasure_map (hid 0).aemeasurable_fst
  have ha : ‖charFun (P.map (Y 0)) t‖ ≤ 1 := norm_charFun_le_one t
  rw [hρc t, mo196438_charFun_sum P Y hind hid n t]
  have h1 := mo196438_poisson_vs_pow _ ha n
  refine ⟨h1, fun hY => ?_⟩
  obtain ⟨hm, hq⟩ := mo196438_moments P Y hind hid hY n hn
  have hB := mo196438_charFun_sub_one P (Y 0) hY t
  set a := charFun (P.map (Y 0)) t
  set μ0 := ∫ ω, Y 0 ω ∂P
  set q := ∫ ω, (Y 0 ω) ^ 2 ∂P
  set m := ∫ ω, ∑ k ∈ Finset.range n, Y k ω ∂P
  set s := ∫ ω, (∑ k ∈ Finset.range n, Y k ω) ^ 2 ∂P
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmabs : |m| = n * |μ0| := by
    rw [hm, abs_mul, abs_of_pos hn0]
  set C := |t| * |m| + t ^ 2 * s / 2 with hC
  have hBC : |t| * |μ0| + t ^ 2 * q / 2 ≤ C / n := by
    have hq' : q ≤ s / n := hq
    have h2 : t ^ 2 * q / 2 ≤ (t ^ 2 * s / 2) / n := by
      have := mul_le_mul_of_nonneg_left hq' (sq_nonneg t)
      calc t ^ 2 * q / 2 ≤ t ^ 2 * (s / n) / 2 := by linarith
        _ = (t ^ 2 * s / 2) / n := by ring
    have e : |t| * |m| / n = |t| * |μ0| := by
      rw [hmabs]; field_simp
    rw [hC, add_div, e]
    linarith
  have hnorm : ‖a - 1‖ ≤ C / n := hB.trans hBC
  have hn2 : ‖a - 1‖ ^ 2 ≤ (C / n) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc ‖cexp (n * (a - 1)) - a ^ n‖ ≤ (n / 2 : ℝ) * ‖a - 1‖ ^ 2 := h1
    _ ≤ (n / 2 : ℝ) * (C / n) ^ 2 := mul_le_mul_of_nonneg_left hn2 (by positivity)
    _ = C ^ 2 / (2 * n) := by field_simp
