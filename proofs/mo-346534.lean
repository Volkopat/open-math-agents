import OMAStatements.S_mo_346534

open OMA.S_mo_346534 MeasureTheory

def pS : Set ℝ := insert 0 (Set.range fun n : ℕ => 1 / ((n : ℝ) + 1))

abbrev XX : Type := ↥pS

noncomputable def ptn (n : ℕ) : XX := ⟨1 / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩

def zpt : XX := ⟨0, Or.inl rfl⟩

lemma XX_cases (x : XX) : x = zpt ∨ ∃ n, x = ptn n := by
  obtain ⟨x, hx⟩ := x
  rcases hx with h | ⟨n, rfl⟩
  · left
    subst h
    rfl
  · right
    exact ⟨n, rfl⟩

lemma ptn_val (n : ℕ) : (ptn n).1 = 1 / ((n : ℝ) + 1) := rfl

lemma zpt_val : zpt.1 = 0 := rfl

lemma ptn_inj : Function.Injective ptn := by
  intro m n h
  have h1 : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := congrArg Subtype.val h
  have h2 : ((m : ℝ) + 1) = (n : ℝ) + 1 := by
    rwa [one_div, one_div, inv_inj] at h1
  exact_mod_cast (add_right_cancel h2)

lemma ptn_ne_zpt (n : ℕ) : ptn n ≠ zpt := by
  intro h
  have h1 : (1 : ℝ) / ((n : ℝ) + 1) = 0 := congrArg Subtype.val h
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

lemma isCompact_pS : IsCompact pS :=
  tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range

instance : CompactSpace XX := isCompact_iff_compactSpace.mp isCompact_pS

noncomputable def mu0 : Measure XX :=
  Measure.sum (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) • Measure.dirac (ptn n)) +
    Measure.dirac zpt

lemma mu0_zpt : mu0 {zpt} = 1 := by
  rw [mu0, Measure.add_apply, Measure.sum_apply _ (measurableSet_singleton _),
    Measure.dirac_apply_of_mem (Set.mem_singleton zpt)]
  have : ∀ n : ℕ, (ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) • Measure.dirac (ptn n)) {zpt} = 0 := by
    intro n
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simpa using ptn_ne_zpt n)]
    simp
  simp only [this, tsum_zero, zero_add]

lemma mu0_ptn (n : ℕ) : mu0 {ptn n} = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
  rw [mu0, Measure.add_apply, Measure.sum_apply _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_of_notMem (by simpa using (ptn_ne_zpt n).symm), add_zero, tsum_eq_single n]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    simp
  · intro m hm
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simpa using fun h => hm (ptn_inj h))]
    simp

lemma mu0_ne_zero (x : XX) : mu0 {x} ≠ 0 := by
  rcases XX_cases x with rfl | ⟨n, rfl⟩
  · rw [mu0_zpt]
    exact one_ne_zero
  · rw [mu0_ptn]
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity

lemma mu0_univ_lt : mu0 Set.univ < ⊤ := by
  rw [mu0, Measure.add_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, mul_one, Measure.dirac_apply_of_mem
    (Set.mem_univ _)]
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (one_lt_two))
    simpa using this
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.one_lt_top⟩

instance : IsFiniteMeasure mu0 := ⟨mu0_univ_lt⟩

instance : mu0.IsOpenPosMeasure := by
  refine ⟨fun U _ hne => ?_⟩
  obtain ⟨x, hx⟩ := hne
  intro h0
  exact mu0_ne_zero x (measure_mono_null (Set.singleton_subset_iff.mpr hx) h0)

lemma mu0_real (x : XX) : mu0.real {x} * x.1 ^ 2 = x.1 ^ 4 := by
  rcases XX_cases x with rfl | ⟨n, rfl⟩
  · simp [zpt_val]
  · rw [measureReal_def, mu0_ptn, ENNReal.toReal_ofReal (by positivity), ptn_val]
    field_simp

lemma ae_eq_all {f g : XX → ℝ} (h : f =ᵐ[mu0] g) (x : XX) : f x = g x := by
  by_contra hne
  apply mu0_ne_zero x
  refine measure_mono_null ?_ (ae_iff.mp h)
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  exact hne

open Classical in
noncomputable def KK (x y : XX) : ℝ := if x = y then x.1 ^ 2 else 0

lemma KK_int (x : XX) (g : XX → ℝ) : ∫ y, KK x y * g y ∂mu0 = x.1 ^ 4 * g x := by
  have : (fun y => KK x y * g y) = Set.indicator {x} (fun _ => x.1 ^ 2 * g x) := by
    funext y
    by_cases h : x = y
    · subst h
      simp [KK]
    · have h' : y ∉ ({x} : Set XX) := fun hy => h (Set.mem_singleton_iff.mp hy).symm
      simp [KK, h, h']
  rw [this, integral_indicator_const _ (measurableSet_singleton x), smul_eq_mul, ← mul_assoc,
    mu0_real]

noncomputable def mulL (φ : C(XX, ℝ)) : Lp ℝ 2 mu0 →L[ℝ] Lp ℝ 2 mu0 :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL mu0 ⊤ 2 2
    (ContinuousMap.toLp (⊤ : ENNReal) mu0 ℝ φ)

lemma mulL_ae (φ : C(XX, ℝ)) (f : Lp ℝ 2 mu0) : ⇑(mulL φ f) =ᵐ[mu0] fun x => φ x * f x := by
  have h1 := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).coeFn_holder (r := 2)
    (ContinuousMap.toLp (⊤ : ENNReal) mu0 ℝ φ) f
  have h2 := ContinuousMap.coeFn_toLp (p := ⊤) (μ := mu0) (𝕜 := ℝ) φ
  filter_upwards [h1, h2] with x hx1 hx2
  have : (mulL φ f) = (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holder 2
    (ContinuousMap.toLp (⊤ : ENNReal) mu0 ℝ φ) f := rfl
  rw [this, hx1, hx2]
  simp

lemma mulL_all (φ : C(XX, ℝ)) (f : Lp ℝ 2 mu0) (x : XX) : (mulL φ f) x = φ x * f x :=
  ae_eq_all (mulL_ae φ f) x

lemma mulL_mul (φ ψ : C(XX, ℝ)) : mulL φ * mulL ψ = mulL (φ * ψ) := by
  ext1 f
  apply Lp.ext
  filter_upwards [mulL_ae φ (mulL ψ f), mulL_ae (φ * ψ) f, mulL_ae ψ f] with x h1 h2 h3
  show mulL φ (mulL ψ f) x = mulL (φ * ψ) f x
  rw [h1, h2, h3]
  simp [mul_assoc]

lemma mulL_inner (φ : C(XX, ℝ)) (f g : Lp ℝ 2 mu0) :
    inner ℝ (mulL φ f) g = ∫ x, φ x * (f x * g x) ∂mu0 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulL_ae φ f] with x hx
  rw [hx]
  simp
  ring

lemma mulL_pos (φ : C(XX, ℝ)) (hφ : ∀ x, 0 ≤ φ x) : (mulL φ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro f g
    show inner ℝ (mulL φ f) g = inner ℝ f (mulL φ g)
    rw [mulL_inner, ← real_inner_comm f (mulL φ g), mulL_inner]
    apply integral_congr_ae
    filter_upwards with x
    ring
  · intro f
    rw [mulL_inner]
    apply integral_nonneg
    intro x
    exact mul_nonneg (hφ x) (by nlinarith [sq_nonneg (f x)])

def phi2 : C(XX, ℝ) := ⟨fun x => x.1 ^ 2, by fun_prop⟩

def phi4 : C(XX, ℝ) := ⟨fun x => x.1 ^ 4, by fun_prop⟩

lemma phi_mul : phi2 * phi2 = phi4 := by
  ext x
  simp only [phi2, phi4, ContinuousMap.mul_apply, ContinuousMap.coe_mk]
  ring

lemma isOpen_ptn (n : ℕ) : IsOpen ({ptn n} : Set XX) := by
  rw [Metric.isOpen_singleton_iff]
  refine ⟨1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)), by positivity, ?_⟩
  intro y hy
  rw [Subtype.dist_eq, Real.dist_eq] at hy
  rcases XX_cases y with rfl | ⟨m, rfl⟩
  · exfalso
    simp only [zpt_val, ptn_val] at hy
    have h1 : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)] at hy
    linarith
  · by_contra hmn
    have hmn' : m ≠ n := fun h => hmn (by rw [h])
    simp only [ptn_val] at hy
    have ha : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hb : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos : (0 : ℝ) < 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rcases lt_or_gt_of_ne hmn' with h | h
    · have h' : (m : ℝ) + 1 + 1 ≤ (n : ℝ) + 1 := by
        have : m + 1 ≤ n := h
        have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this
        linarith
      have key : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
        rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.2 h') (mul_pos hb hn2).le,
          mul_nonneg hb.le (show (0 : ℝ) ≤ (n : ℝ) + 2 - ((m : ℝ) + 1) by linarith)]
      rw [abs_of_pos (by linarith)] at hy
      linarith
    · have h' : (n : ℝ) + 1 + 1 ≤ (m : ℝ) + 1 := by
        have : n + 1 ≤ m := h
        have : ((n + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
        push_cast at this
        linarith
      have key : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 1) - 1 / ((m : ℝ) + 1) := by
        rw [div_sub_div _ _ hb.ne' ha.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg hb.le (sub_nonneg.2 h'), mul_pos ha hb]
      rw [abs_of_neg (by linarith)] at hy
      linarith

lemma eventually_eq_ptn (n : ℕ) : ∀ᶠ y in nhds (ptn n), y = ptn n :=
  Filter.eventually_of_mem ((isOpen_ptn n).mem_nhds (Set.mem_singleton _)) (fun _ hy => hy)

lemma KK_symm (x y : XX) : KK x y = KK y x := by
  by_cases h : x = y
  · subst h
    rfl
  · simp [KK, h, Ne.symm h]

lemma KK_left_cont (n : ℕ) : Continuous (KK (ptn n)) := by
  rw [continuous_iff_continuousAt]
  intro b
  by_cases hb : b = ptn n
  · subst hb
    have h1 : (fun y => KK (ptn n) y) =ᶠ[nhds (ptn n)] fun _ => (ptn n).1 ^ 2 := by
      filter_upwards [eventually_eq_ptn n] with y hy
      simp [KK, hy]
    exact continuousAt_const.congr h1.symm
  · have h1 : (fun y => KK (ptn n) y) =ᶠ[nhds b] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_ne_nhds hb] with y hy
      simp [KK, Ne.symm hy]
    exact continuousAt_const.congr h1.symm

lemma KK_cont : Continuous (Function.uncurry KK) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, b⟩
  by_cases ha : a = zpt
  · subst ha
    by_cases hb : b = zpt
    · subst hb
      have h0 : Function.uncurry KK (zpt, zpt) = 0 := by simp [KK, zpt_val]
      rw [ContinuousAt, h0]
      apply squeeze_zero_norm (a := fun p : XX × XX => p.1.1 ^ 2)
      · intro p
        show ‖KK p.1 p.2‖ ≤ p.1.1 ^ 2
        unfold KK
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        · rw [norm_zero]
          exact sq_nonneg _
      · have : ContinuousAt (fun p : XX × XX => p.1.1 ^ 2) (zpt, zpt) := by fun_prop
        simpa [zpt_val] using this.tendsto
    · obtain ⟨m, rfl⟩ := (XX_cases b).resolve_left hb
      have h1 : ∀ᶠ p in nhds ((zpt, ptn m) : XX × XX), p.2 = ptn m :=
        Filter.eventually_of_mem (((isOpen_ptn m).preimage continuous_snd).mem_nhds
          (Set.mem_singleton _)) (fun _ hp => hp)
      have h2 : ∀ᶠ p in nhds ((zpt, ptn m) : XX × XX), p.1 ≠ ptn m :=
        Filter.eventually_of_mem (((isOpen_ne (x := ptn m)).preimage continuous_fst).mem_nhds
          (show zpt ≠ ptn m from (ptn_ne_zpt m).symm)) (fun _ hp => hp)
      have h3 : (fun _ : XX × XX => (0 : ℝ)) =ᶠ[nhds ((zpt, ptn m) : XX × XX)]
          Function.uncurry KK := by
        filter_upwards [h1, h2] with p hp1 hp2
        simp [Function.uncurry, KK, hp1, hp2]
      exact (continuousAt_const).congr h3
  · obtain ⟨n, rfl⟩ := (XX_cases a).resolve_left ha
    have h1 : ∀ᶠ p in nhds ((ptn n, b) : XX × XX), p.1 = ptn n :=
      Filter.eventually_of_mem (((isOpen_ptn n).preimage continuous_fst).mem_nhds
        (Set.mem_singleton _)) (fun _ hp => hp)
    have h3 : (fun p : XX × XX => KK (ptn n) p.2) =ᶠ[nhds ((ptn n, b) : XX × XX)]
        Function.uncurry KK := by
      filter_upwards [h1] with p hp1
      simp [Function.uncurry, hp1]
    exact ((KK_left_cont n).comp continuous_snd).continuousAt.congr h3

lemma phi4_val (x : XX) : phi4 x = x.1 ^ 4 := rfl

lemma XX_nonneg (x : XX) : 0 ≤ x.1 := by
  rcases XX_cases x with rfl | ⟨n, rfl⟩
  · simp [zpt_val]
  · rw [ptn_val]
    positivity

noncomputable def ee (y : XX) : Lp ℝ 2 mu0 :=
  indicatorConstLp 2 (measurableSet_singleton y) (measure_ne_top mu0 {y}) (1 : ℝ)

lemma ee_all (y x : XX) : ee y x = if x = y then 1 else 0 := by
  have h : ⇑(ee y) =ᵐ[mu0] Set.indicator {y} (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
  rw [ae_eq_all h x]
  by_cases hx : x = y
  · subst hx
    simp
  · simp [hx]

lemma S_apply_supp (S : Lp ℝ 2 mu0 →L[ℝ] Lp ℝ 2 mu0) (K' : XX → XX → ℝ)
    (hker : ∀ f : Lp ℝ 2 mu0, S f =ᵐ[mu0] fun x => ∫ y, K' x y * f y ∂mu0)
    (g : Lp ℝ 2 mu0) (y : XX) (hg : ∀ z, z ≠ y → g z = 0) (x : XX) :
    S g x = mu0.real {y} * (K' x y * g y) := by
  rw [ae_eq_all (hker g) x]
  have : (fun z => K' x z * g z) = Set.indicator {y} (fun _ => K' x y * g y) := by
    funext z
    by_cases h : z = y
    · subst h
      simp
    · simp [h, hg z h]
  rw [this, integral_indicator_const _ (measurableSet_singleton y), smul_eq_mul]

lemma real_zpt : mu0.real {zpt} = 1 := by
  simp [measureReal_def, mu0_zpt]

lemma real_ptn (n : ℕ) : mu0.real {ptn n} = (ptn n).1 ^ 2 := by
  have h := mu0_real (ptn n)
  have hne : (ptn n).1 ^ 2 ≠ 0 := by
    rw [ptn_val]
    positivity
  have : (mu0.real {ptn n} - (ptn n).1 ^ 2) * (ptn n).1 ^ 2 = 0 := by
    have h4 : (ptn n).1 ^ 4 = (ptn n).1 ^ 2 * (ptn n).1 ^ 2 := by ring
    nlinarith [h, h4]
  have := (mul_eq_zero.mp this).resolve_right hne
  linarith

lemma ptn_tendsto : Filter.Tendsto ptn Filter.atTop (nhds zpt) :=
  tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat

lemma no_cont_kernel (S : Lp ℝ 2 mu0 →L[ℝ] Lp ℝ 2 mu0) (hS : S.IsPositive)
    (hSS : S * S = mulL phi4) (K' : XX → XX → ℝ) (hK : Continuous (Function.uncurry K'))
    (hker : ∀ f : Lp ℝ 2 mu0, S f =ᵐ[mu0] fun x => ∫ y, K' x y * f y ∂mu0) : False := by
  have hSee : ∀ y x, S (ee y) x = mu0.real {y} * (K' x y * 1) := by
    intro y x
    have h := S_apply_supp S K' hker (ee y) y (fun z hz => by rw [ee_all]; simp [hz]) x
    rw [h, ee_all]
    simp
  -- step 1: the value at the zero point
  have h0 : K' zpt zpt = 0 := by
    have hin : inner ℝ (S (ee zpt)) (S (ee zpt)) = 0 := by
      calc inner ℝ (S (ee zpt)) (S (ee zpt)) = inner ℝ (ee zpt) (S (S (ee zpt))) :=
            hS.inner_left_eq_inner_right _ _
        _ = inner ℝ (ee zpt) (mulL phi4 (ee zpt)) := by rw [← hSS]; rfl
        _ = inner ℝ (mulL phi4 (ee zpt)) (ee zpt) := (real_inner_comm _ _).symm
        _ = 0 := by
          rw [mulL_inner]
          have : (fun x => phi4 x * (ee zpt x * ee zpt x)) = fun _ => 0 := by
            funext x
            rw [ee_all]
            by_cases h : x = zpt
            · subst h
              simp [phi4_val, zpt_val]
            · simp [h]
          rw [this]
          simp
    have hz : S (ee zpt) = 0 := inner_self_eq_zero.mp hin
    have h1 := hSee zpt zpt
    rw [hz, real_zpt] at h1
    have h2 : ((0 : Lp ℝ 2 mu0) : XX → ℝ) zpt = 0 := ae_eq_all (Lp.coeFn_zero ℝ 2 mu0) zpt
    rw [h2] at h1
    linarith
  -- step 2: the diagonal values at the other points
  have h1 : ∀ n : ℕ, (K' (ptn n) (ptn n)) ^ 2 = 1 := by
    intro n
    set y := ptn n with hy
    have hy0 : y.1 ≠ 0 := by
      rw [hy, ptn_val]
      positivity
    have hTe : mulL phi4 (ee y) = (y.1 ^ 4) • ee y := by
      apply Lp.ext
      filter_upwards [mulL_ae phi4 (ee y), Lp.coeFn_smul (y.1 ^ 4) (ee y)] with x h1 h2
      rw [h1, h2]
      simp only [phi4_val, Pi.smul_apply, smul_eq_mul, ee_all]
      by_cases h : x = y
      · subst h
        simp
      · simp [h]
    have hcomm : mulL phi4 (S (ee y)) = (y.1 ^ 4) • S (ee y) := by
      have : mulL phi4 (S (ee y)) = S (mulL phi4 (ee y)) := by
        rw [← hSS]
        rfl
      rw [this, hTe, map_smul]
    have hsupp : ∀ z, z ≠ y → S (ee y) z = 0 := by
      intro z hz
      have e1 := mulL_all phi4 (S (ee y)) z
      have e2 : ((y.1 ^ 4) • S (ee y) : Lp ℝ 2 mu0) z = y.1 ^ 4 * S (ee y) z :=
        ae_eq_all (Lp.coeFn_smul (y.1 ^ 4) (S (ee y))) z
      rw [hcomm, e2, phi4_val] at e1
      have hne : z.1 ^ 4 - y.1 ^ 4 ≠ 0 := by
        intro h
        have : z.1 ^ 4 = y.1 ^ 4 := by linarith
        exact hz (Subtype.ext ((pow_left_inj₀ (XX_nonneg z) (XX_nonneg y) (by norm_num)).mp this))
      have : (z.1 ^ 4 - y.1 ^ 4) * S (ee y) z = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hne
    have h2 := S_apply_supp S K' hker (S (ee y)) y hsupp y
    have h3 : S (S (ee y)) y = y.1 ^ 4 := by
      have : S (S (ee y)) = mulL phi4 (ee y) := by rw [← hSS]; rfl
      rw [this, mulL_all, ee_all, phi4_val]
      simp
    rw [h3, hSee y y, hy, real_ptn n] at h2
    rw [← hy] at h2
    have h4 : y.1 ^ 4 * (K' y y ^ 2 - 1) = 0 := by nlinarith [h2]
    have h5 : K' y y ^ 2 - 1 = 0 := (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 4 hy0)
    linarith
  -- step 3: contradiction with continuity
  have hlim : Filter.Tendsto (fun n : ℕ => (ptn n, ptn n)) Filter.atTop (nhds (zpt, zpt)) :=
    ptn_tendsto.prodMk_nhds ptn_tendsto
  have hc : Filter.Tendsto (fun n : ℕ => (K' (ptn n) (ptn n)) ^ 2) Filter.atTop (nhds 0) := by
    have := ((hK.tendsto (zpt, zpt)).comp hlim).pow 2
    simpa [Function.comp, Function.uncurry, h0] using this
  have hc1 : Filter.Tendsto (fun n : ℕ => (K' (ptn n) (ptn n)) ^ 2) Filter.atTop (nhds 1) := by
    simp [h1]
  have := tendsto_nhds_unique hc hc1
  norm_num at this

lemma inner_ee (y : XX) (f : Lp ℝ 2 mu0) : inner ℝ (ee y) f = mu0.real {y} * f y := by
  rw [L2.inner_def]
  have : (fun z => inner ℝ (ee y z) (f z)) = Set.indicator {y} (fun _ => f y) := by
    funext z
    rw [ee_all]
    by_cases h : z = y
    · subst h
      simp
    · simp [h]
  rw [this, integral_indicator_const _ (measurableSet_singleton y), smul_eq_mul]

lemma lp_sum_apply (s : Finset ℕ) (g : ℕ → Lp ℝ 2 mu0) (x : XX) :
    (∑ n ∈ s, g n) x = ∑ n ∈ s, g n x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ae_eq_all (Lp.coeFn_zero ℝ 2 mu0) x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact ae_eq_all (Lp.coeFn_add _ _) x

lemma lp_smul_apply (c : ℝ) (g : Lp ℝ 2 mu0) (x : XX) : (c • g) x = c * g x :=
  ae_eq_all (Lp.coeFn_smul c g) x

noncomputable def rk (n : ℕ) : Lp ℝ 2 mu0 →L[ℝ] Lp ℝ 2 mu0 :=
  (ContinuousLinearMap.toSpanSingleton ℝ (ee (ptn n))).comp (innerSL ℝ (ee (ptn n)))

noncomputable def AN (N : ℕ) : Lp ℝ 2 mu0 →L[ℝ] Lp ℝ 2 mu0 :=
  ∑ n ∈ Finset.range N, ((ptn n).1 ^ 2) • rk n

lemma rk_compact (n : ℕ) :
    rk n ∈ compactOperator (RingHom.id ℝ) (Lp ℝ 2 mu0) (Lp ℝ 2 mu0) :=
  (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℝ (ee (ptn n)))).comp_clm (innerSL ℝ (ee (ptn n)))

lemma AN_compact (N : ℕ) : IsCompactOperator (AN N) := by
  have : AN N ∈ compactOperator (RingHom.id ℝ) (Lp ℝ 2 mu0) (Lp ℝ 2 mu0) :=
    Submodule.sum_mem _ (fun n _ => Submodule.smul_mem _ _ (rk_compact n))
  exact this

lemma AN_apply (N : ℕ) (f : Lp ℝ 2 mu0) (x : XX) :
    AN N f x = ∑ n ∈ Finset.range N, (ptn n).1 ^ 4 * f (ptn n) * (if x = ptn n then 1 else 0) := by
  have h : AN N f = ∑ n ∈ Finset.range N,
      (((ptn n).1 ^ 2 * inner ℝ (ee (ptn n)) f) • ee (ptn n) : Lp ℝ 2 mu0) := by
    simp [AN, rk, smul_smul]
  rw [h, lp_sum_apply]
  apply Finset.sum_congr rfl
  intro n _
  rw [lp_smul_apply, inner_ee, ee_all, real_ptn]
  ring

lemma diff_bound (N : ℕ) (f : Lp ℝ 2 mu0) (x : XX) :
    |(mulL phi4 f) x - (AN N f) x| ≤ (1 / ((N : ℝ) + 1)) * |f x| := by
  rw [mulL_all, AN_apply]
  have hN : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  rcases XX_cases x with rfl | ⟨m, rfl⟩
  · have : ∀ n ∈ Finset.range N, (ptn n).1 ^ 4 * f (ptn n) * (if zpt = ptn n then (1 : ℝ) else 0)
        = 0 := by
      intro n _
      simp [(ptn_ne_zpt n).symm]
    rw [Finset.sum_eq_zero this, phi4_val, zpt_val]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero,
      abs_zero]
    positivity
  · have hs : ∑ n ∈ Finset.range N, (ptn n).1 ^ 4 * f (ptn n) *
        (if ptn m = ptn n then (1 : ℝ) else 0)
        = if m ∈ Finset.range N then (ptn m).1 ^ 4 * f (ptn m) else 0 := by
      have : ∀ n ∈ Finset.range N, (ptn n).1 ^ 4 * f (ptn n) *
          (if ptn m = ptn n then (1 : ℝ) else 0)
          = if m = n then (ptn m).1 ^ 4 * f (ptn m) else 0 := by
        intro n _
        by_cases h : m = n
        · subst h
          simp
        · have : ptn m ≠ ptn n := fun h' => h (ptn_inj h')
          simp [h, this]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    rw [hs, phi4_val]
    by_cases hm : m ∈ Finset.range N
    · rw [if_pos hm]
      simp only [sub_self, abs_zero]
      positivity
    · rw [if_neg hm, sub_zero]
      have hmN : N ≤ m := by simpa using hm
      have hp0 : 0 < (ptn m).1 := by
        rw [ptn_val]
        positivity
      have hp1 : (ptn m).1 ≤ 1 / ((N : ℝ) + 1) := by
        rw [ptn_val]
        apply one_div_le_one_div_of_le (by positivity)
        have : (N : ℝ) ≤ m := by exact_mod_cast hmN
        linarith
      have hp2 : (ptn m).1 ≤ 1 := by
        refine hp1.trans ?_
        rw [div_le_one (by positivity)]
        have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith
      have h4 : (ptn m).1 ^ 4 ≤ 1 / ((N : ℝ) + 1) := by
        have : (ptn m).1 ^ 4 ≤ (ptn m).1 := by
          have h2 : (ptn m).1 ^ 3 ≤ 1 := pow_le_one₀ hp0.le hp2
          nlinarith [pow_pos hp0 3]
        linarith
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ptn m).1 ^ 4)]
      exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _)

lemma norm_diff_le (N : ℕ) : ‖mulL phi4 - AN N‖ ≤ 1 / ((N : ℝ) + 1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards with x
  have h : ((mulL phi4 - AN N) f) x = (mulL phi4 f) x - (AN N f) x :=
    ae_eq_all (Lp.coeFn_sub _ _) x
  rw [h, Real.norm_eq_abs, Real.norm_eq_abs]
  exact diff_bound N f x

lemma T_compact : IsCompactOperator (mulL phi4) := by
  have hlim : Filter.Tendsto (fun N : ℕ => AN N) Filter.atTop (nhds (mulL phi4)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]
    exact norm_diff_le N
  exact isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall AN_compact)

theorem OMA.solution : type_of% @OMA.S_mo_346534.main := by
  refine ⟨XX, inferInstance, inferInstance, inferInstance, inferInstance, mu0, inferInstance,
    inferInstance, KK, KK_cont, KK_symm, mulL phi4, ?_, ?_, T_compact,
    ⟨mulL phi2, mulL_pos phi2 (fun x => by show 0 ≤ x.1 ^ 2; positivity), ?_⟩, ?_⟩
  · intro f
    filter_upwards [mulL_ae phi4 f] with x hx
    rw [hx, KK_int]
    rfl
  · exact mulL_pos phi4 (fun x => by show 0 ≤ x.1 ^ 4; positivity)
  · rw [mulL_mul, phi_mul]
  · rintro S hS hSS ⟨K', hK, hker⟩
    exact no_cont_kernel S hS hSS K' hK hker
