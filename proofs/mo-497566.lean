import OMAStatements.S_mo_497566

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

/-- The grid interval of mesh `e` with index `j`. -/
def gridI (e : ℝ) (j : ℤ) : Set ℝ := Ioc ((j : ℝ) * e) ((j : ℝ) * e + e)

lemma gridI_meas (e : ℝ) (j : ℤ) : MeasurableSet (gridI e j) := measurableSet_Ioc

lemma gridI_disj (e : ℝ) (he : 0 < e) : Pairwise (Function.onFun Disjoint (gridI e)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  simp only [gridI, mem_Ioc] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
    nlinarith
  · have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
    nlinarith

lemma gridI_vol (e : ℝ) (j : ℤ) : volume (gridI e j) = ENNReal.ofReal e := by
  simp [gridI]

lemma ennreal_cs (J : Finset ℤ) (f : ℤ → ℝ≥0∞) :
    (∑ j ∈ J, f j) ^ 2 ≤ (J.card : ℝ≥0∞) * ∑ j ∈ J, f j ^ 2 := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow J f (p := 2) (by norm_num)
  have h2 : ((2 : ℝ) - 1) = 1 := by norm_num
  rw [h2, ENNReal.rpow_one] at h
  simpa [ENNReal.rpow_two] using h

/-- Cauchy-Schwarz bound for a finite union of grid intervals inside an open set. -/
lemma sq_bound (ν : Measure ℝ) (e : ℝ) (he : 0 < e) (J : Finset ℤ) (U : Set ℝ)
    (hJ : ∀ j ∈ J, gridI e j ⊆ U) (M : ℝ≥0∞)
    (hT : ∑ j ∈ J, ν (gridI e j) ^ 2 ≤ M * ENNReal.ofReal e) :
    ν (⋃ j ∈ J, gridI e j) ^ 2 ≤ M * volume U := by
  have hdisj : Set.PairwiseDisjoint (↑J : Set ℤ) (gridI e) := fun i _ j _ hij => gridI_disj e he hij
  have h1 : ν (⋃ j ∈ J, gridI e j) = ∑ j ∈ J, ν (gridI e j) :=
    measure_biUnion_finset hdisj (fun j _ => gridI_meas e j)
  have h2 : volume (⋃ j ∈ J, gridI e j) = ∑ j ∈ J, volume (gridI e j) :=
    measure_biUnion_finset hdisj (fun j _ => gridI_meas e j)
  have h3 : volume (⋃ j ∈ J, gridI e j) ≤ volume U :=
    measure_mono (Set.iUnion₂_subset hJ)
  have h4 : ∑ j ∈ J, volume (gridI e j) = (J.card : ℝ≥0∞) * ENNReal.ofReal e := by
    simp [gridI_vol e]
  rw [h1]
  calc (∑ j ∈ J, ν (gridI e j)) ^ 2 ≤ (J.card : ℝ≥0∞) * ∑ j ∈ J, ν (gridI e j) ^ 2 :=
        ennreal_cs J _
    _ ≤ (J.card : ℝ≥0∞) * (M * ENNReal.ofReal e) := by gcongr
    _ = M * ((J.card : ℝ≥0∞) * ENNReal.ofReal e) := by ring
    _ = M * volume (⋃ j ∈ J, gridI e j) := by rw [h2, h4]
    _ ≤ M * volume U := by gcongr

/-- Number of grid cells needed on each side to cover `(-R, R]`. -/
noncomputable def nR (R : ℕ) (e : ℝ) : ℤ := ((⌈(R : ℝ) / e⌉₊ : ℕ) : ℤ)

lemma cover (R : ℕ) (e : ℝ) (he : 0 < e) (x : ℝ) (hx : x ∈ Ioc (-(R : ℝ)) R) :
    ∃ j ∈ Finset.Ico (-(nR R e)) (nR R e), x ∈ gridI e j := by
  have hR : (R : ℝ) ≤ (nR R e : ℝ) * e := by
    have h1 : (R : ℝ) / e ≤ (⌈(R : ℝ) / e⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (nR R e : ℝ) = (⌈(R : ℝ) / e⌉₊ : ℝ) := by simp [nR]
    rw [h2]
    calc (R : ℝ) = (R : ℝ) / e * e := by field_simp
      _ ≤ _ := by gcongr
  refine ⟨⌈x / e⌉ - 1, ?_, ?_⟩
  · have h1 : x / e ≤ (⌈x / e⌉ : ℝ) := Int.le_ceil _
    have h2 : (⌈x / e⌉ : ℝ) < x / e + 1 := Int.ceil_lt_add_one _
    have hxe1 : x ≤ (nR R e : ℝ) * e := hx.2.trans hR
    have hxe2 : -((nR R e : ℝ) * e) < x := by linarith [hx.1]
    have h3 : x / e ≤ (nR R e : ℝ) := by rw [div_le_iff₀ he]; exact hxe1
    have h4 : -(nR R e : ℝ) < x / e := by
      rw [lt_div_iff₀ he]; linarith
    rw [Finset.mem_Ico]
    constructor
    · have : (-(nR R e : ℝ)) < (⌈x / e⌉ : ℝ) := by linarith
      have : -(nR R e) < ⌈x / e⌉ := by exact_mod_cast this
      omega
    · have : (⌈x / e⌉ : ℝ) < (nR R e : ℝ) + 1 := by linarith
      have : ⌈x / e⌉ < nR R e + 1 := by exact_mod_cast this
      omega
  · have h1 : x / e ≤ (⌈x / e⌉ : ℝ) := Int.le_ceil _
    have h2 : (⌈x / e⌉ : ℝ) < x / e + 1 := Int.ceil_lt_add_one _
    simp only [gridI, mem_Ioc]
    push_cast
    constructor
    · have : ((⌈x / e⌉ : ℝ) - 1) < x / e := by linarith
      rw [lt_div_iff₀ he] at this
      linarith
    · have : x / e ≤ (⌈x / e⌉ : ℝ) := h1
      rw [div_le_iff₀ he] at this
      linarith

lemma open_bound (ν : Measure ℝ) (R : ℕ) (e : ℕ → ℝ) (he : ∀ k, 0 < e k)
    (het : Tendsto e atTop (𝓝 0)) (M : ℝ≥0∞)
    (hfreq : ∃ᶠ k in atTop,
      ∑ j ∈ Finset.Ico (-(nR R (e k))) (nR R (e k)), ν (gridI (e k) j) ^ 2
        ≤ M * ENNReal.ofReal (e k))
    (U : Set ℝ) (hU : IsOpen U) :
    ν (U ∩ Ioc (-(R : ℝ)) R) ^ 2 ≤ M * volume U := by
  classical
  obtain ⟨φ, hφ, hφk⟩ := extraction_of_frequently_atTop hfreq
  set V : ℕ → Set ℝ := fun i => ⋃ j ∈ (Finset.Ico (-(nR R (e (φ i)))) (nR R (e (φ i)))).filter
      (fun j => gridI (e (φ i)) j ⊆ U), gridI (e (φ i)) j with hVdef
  have hV : ∀ i, ν (V i) ^ 2 ≤ M * volume U := by
    intro i
    refine sq_bound ν (e (φ i)) (he _) _ U (fun j hj => (Finset.mem_filter.1 hj).2) M ?_
    exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans (hφk i)
  set W : ℕ → Set ℝ := fun m => ⋂ i, ⋂ (_ : m ≤ i), V i with hWdef
  have hWmono : Monotone W := by
    intro a b hab x hx
    simp only [hWdef, mem_iInter] at hx ⊢
    exact fun i hi => hx i (hab.trans hi)
  have hWV : ∀ m, ν (W m) ^ 2 ≤ M * volume U := by
    intro m
    refine le_trans (pow_le_pow_left' (measure_mono ?_) 2) (hV m)
    intro x hx
    simp only [hWdef, mem_iInter] at hx
    exact hx m le_rfl
  have hsub : U ∩ Ioc (-(R : ℝ)) R ⊆ ⋃ m, W m := by
    rintro x ⟨hxU, hxB⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    have h1 : ∀ᶠ i in atTop, e (φ i) < r :=
      (het.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hr)
    obtain ⟨m, hm⟩ := eventually_atTop.1 h1
    refine mem_iUnion.2 ⟨m, ?_⟩
    simp only [hWdef, mem_iInter]
    intro i hi
    obtain ⟨j, hj, hxj⟩ := cover R (e (φ i)) (he _) x hxB
    have hlt := hm i hi
    simp only [hVdef, mem_iUnion]
    refine ⟨j, Finset.mem_filter.2 ⟨hj, ?_⟩, hxj⟩
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [gridI, mem_Ioc] at hxj hy
    rw [abs_lt]
    constructor <;> nlinarith [hxj.1, hxj.2, hy.1, hy.2]
  have hlim : Tendsto (fun m => ν (W m) ^ 2) atTop (𝓝 (ν (⋃ m, W m) ^ 2)) :=
    ((ENNReal.continuous_pow 2).tendsto _).comp (tendsto_measure_iUnion_atTop hWmono)
  have h2 : ν (⋃ m, W m) ^ 2 ≤ M * volume U := le_of_tendsto' hlim hWV
  exact le_trans (pow_le_pow_left' (measure_mono hsub) 2) h2

lemma det (ν : Measure ℝ) (R : ℕ) (hR : ν (Ioc (-(R : ℝ)) R)ᶜ = 0) (e : ℕ → ℝ)
    (he : ∀ k, 0 < e k) (het : Tendsto e atTop (𝓝 0)) (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hfreq : ∃ᶠ k in atTop,
      ∑ j ∈ Finset.Ico (-(nR R (e k))) (nR R (e k)), ν (gridI (e k) j) ^ 2
        ≤ M * ENNReal.ofReal (e k)) :
    ν ≪ volume := by
  intro N hN
  have h1 : ∀ n : ℕ, ν N ^ 2 ≤ M * ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
      rw [ENNReal.ofReal_pos]; positivity
    obtain ⟨U, hNU, hUo, hUv⟩ := Set.exists_isOpen_lt_of_lt N _ (hN ▸ hpos)
    have h2 : ν N ≤ ν (U ∩ Ioc (-(R : ℝ)) R) := by
      calc ν N ≤ ν ((U ∩ Ioc (-(R : ℝ)) R) ∪ (Ioc (-(R : ℝ)) R)ᶜ) := by
            apply measure_mono
            intro x hx
            by_cases hxB : x ∈ Ioc (-(R : ℝ)) R
            · exact Or.inl ⟨hNU hx, hxB⟩
            · exact Or.inr hxB
        _ ≤ ν (U ∩ Ioc (-(R : ℝ)) R) + ν (Ioc (-(R : ℝ)) R)ᶜ := measure_union_le _ _
        _ = _ := by rw [hR, add_zero]
    calc ν N ^ 2 ≤ ν (U ∩ Ioc (-(R : ℝ)) R) ^ 2 := pow_le_pow_left' h2 2
      _ ≤ M * volume U := open_bound ν R e he het M hfreq U hUo
      _ ≤ _ := by gcongr
  have h3 : Tendsto (fun n : ℕ => M * ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 (M * 0)) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr hM)
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mul_zero] at h3
  have h4 : ν N ^ 2 ≤ 0 := ge_of_tendsto' h3 h1
  have : ν N ^ 2 = 0 := nonpos_iff_eq_zero.1 h4
  exact pow_eq_zero_iff (by norm_num) |>.1 this

lemma extract {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (κ : Kernel Ω ℝ)
    (h : limsup (fun ε : ℝ => ⨆ (a : ℝ) (b : ℝ),
        (∫⁻ ω, κ ω (Ioc a (a + ε)) * κ ω (Ioc b (b + ε)) ∂P) / ENNReal.ofReal (ε ^ 2))
      (𝓝[>] 0) < ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ a : ℝ,
      ∫⁻ ω, κ ω (Ioc a (a + ε)) * κ ω (Ioc a (a + ε)) ∂P ≤ C * ENNReal.ofReal (ε ^ 2) := by
  obtain ⟨C, hC1, hC2⟩ := exists_between h
  refine ⟨C, hC2.ne, ?_⟩
  have h1 := eventually_lt_of_limsup_lt hC1
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  refine ⟨u, hu, fun ε hε hεu a => ?_⟩
  have h2 := hsub ⟨hε, hεu⟩
  have h3 : (∫⁻ ω, κ ω (Ioc a (a + ε)) * κ ω (Ioc a (a + ε)) ∂P) / ENNReal.ofReal (ε ^ 2) < C :=
    lt_of_le_of_lt (le_iSup₂_of_le a a le_rfl) h2
  have h4 : ENNReal.ofReal (ε ^ 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; push Not; positivity
  exact (ENNReal.div_le_iff_le_mul (Or.inl h4) (Or.inl ENNReal.ofReal_ne_top)).1 h3.le

/-- Sum of squared masses of grid cells covering `(-R, R]`. -/
noncomputable def Sfun {Ω : Type} [MeasurableSpace Ω] (κ : Kernel Ω ℝ) (R : ℕ) (e : ℝ) (ω : Ω) :
    ℝ≥0∞ :=
  ∑ j ∈ Finset.Ico (-(nR R e)) (nR R e), κ ω (gridI e j) ^ 2

lemma Sfun_meas {Ω : Type} [MeasurableSpace Ω] (κ : Kernel Ω ℝ) (R : ℕ) (e : ℝ) :
    Measurable (Sfun κ R e) := by
  unfold Sfun
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact (Kernel.measurable_coe κ (gridI_meas e j)).pow_const 2

lemma exp_bound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (κ : Kernel Ω ℝ) (R : ℕ)
    (C : ℝ≥0∞) (e : ℝ) (he : 0 < e) (he1 : e ≤ 1)
    (hb : ∀ a : ℝ, ∫⁻ ω, κ ω (Ioc a (a + e)) * κ ω (Ioc a (a + e)) ∂P
      ≤ C * ENNReal.ofReal (e ^ 2)) :
    ∫⁻ ω, Sfun κ R e ω / ENNReal.ofReal e ∂P ≤ ENNReal.ofReal (2 * ((R : ℝ) + 1)) * C := by
  have hepos : ENNReal.ofReal e ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; push Not; exact he
  have h1 : ∫⁻ ω, Sfun κ R e ω ∂P ≤ ((Finset.Ico (-(nR R e)) (nR R e)).card : ℝ≥0∞)
      * (C * ENNReal.ofReal (e ^ 2)) := by
    unfold Sfun
    rw [lintegral_finsetSum _ (fun j _ => (Kernel.measurable_coe κ (gridI_meas e j)).pow_const 2)]
    calc _ ≤ ∑ j ∈ Finset.Ico (-(nR R e)) (nR R e), C * ENNReal.ofReal (e ^ 2) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have := hb ((j : ℝ) * e)
          simpa [gridI, sq] using this
      _ = _ := by simp
  have h2 : ((Finset.Ico (-(nR R e)) (nR R e)).card : ℝ≥0∞) * ENNReal.ofReal e
      ≤ ENNReal.ofReal (2 * ((R : ℝ) + 1)) := by
    have hc : (Finset.Ico (-(nR R e)) (nR R e)).card = 2 * ⌈(R : ℝ) / e⌉₊ := by
      rw [Int.card_Ico]
      simp only [nR]
      omega
    have hceil : (⌈(R : ℝ) / e⌉₊ : ℝ) < (R : ℝ) / e + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (⌈(R : ℝ) / e⌉₊ : ℝ) * e ≤ (R : ℝ) + 1 := by
      have : (⌈(R : ℝ) / e⌉₊ : ℝ) * e ≤ ((R : ℝ) / e + 1) * e := by gcongr
      calc _ ≤ ((R : ℝ) / e + 1) * e := this
        _ = (R : ℝ) + e := by field_simp
        _ ≤ _ := by linarith
    rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    nlinarith
  calc ∫⁻ ω, Sfun κ R e ω / ENNReal.ofReal e ∂P
      = (∫⁻ ω, Sfun κ R e ω ∂P) / ENNReal.ofReal e := by
        simp only [div_eq_mul_inv]
        exact lintegral_mul_const _ (Sfun_meas κ R e)
    _ ≤ (((Finset.Ico (-(nR R e)) (nR R e)).card : ℝ≥0∞) * (C * ENNReal.ofReal (e ^ 2)))
          / ENNReal.ofReal e := by gcongr
    _ = (((Finset.Ico (-(nR R e)) (nR R e)).card : ℝ≥0∞) * ENNReal.ofReal e) * C := by
        have : ENNReal.ofReal (e ^ 2) = ENNReal.ofReal e * ENNReal.ofReal e := by
          rw [sq, ENNReal.ofReal_mul he.le]
        rw [this, div_eq_mul_inv]
        have hinv : ENNReal.ofReal e * (ENNReal.ofReal e)⁻¹ = 1 :=
          ENNReal.mul_inv_cancel hepos ENNReal.ofReal_ne_top
        calc _ = ((Finset.Ico (-(nR R e)) (nR R e)).card : ℝ≥0∞) * ENNReal.ofReal e * C *
              (ENNReal.ofReal e * (ENNReal.ofReal e)⁻¹) := by ring
          _ = _ := by rw [hinv, mul_one]
    _ ≤ ENNReal.ofReal (2 * ((R : ℝ) + 1)) * C := by gcongr

lemma ae_R {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (κ : Kernel Ω ℝ) (R : ℕ)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hb : ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ a : ℝ,
      ∫⁻ ω, κ ω (Ioc a (a + ε)) * κ ω (Ioc a (a + ε)) ∂P ≤ C * ENNReal.ofReal (ε ^ 2)) :
    ∀ᵐ ω ∂P, (κ ω).restrict (Ioc (-(R : ℝ)) R) ≪ volume := by
  set e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hedef
  have hepos : ∀ k, 0 < e k := fun k => by simp only [hedef]; positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Q : ℕ → Ω → ℝ≥0∞ := fun k ω => Sfun κ R (e k) ω / ENNReal.ofReal (e k) with hQdef
  have hQmeas : ∀ k, Measurable (Q k) := by
    intro k
    simp only [hQdef, div_eq_mul_inv]
    exact (Sfun_meas κ R (e k)).mul_const _
  set K : ℝ≥0∞ := ENNReal.ofReal (2 * ((R : ℝ) + 1)) * C with hK
  have hKtop : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
  have hev : ∀ᶠ k in atTop, ∫⁻ ω, Q k ω ∂P ≤ K := by
    have h1 : ∀ᶠ k in atTop, e k < ε₀ := het.eventually (gt_mem_nhds hε₀)
    filter_upwards [h1] with k hk
    refine exp_bound P κ R C (e k) (hepos k) ?_ (hb (e k) (hepos k) hk)
    simp only [hedef]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hfat : ∫⁻ ω, liminf (fun k => Q k ω) atTop ∂P ≤ K := by
    refine (lintegral_liminf_le hQmeas).trans ?_
    exact liminf_le_of_frequently_le' hev.frequently
  have hae : ∀ᵐ ω ∂P, liminf (fun k => Q k ω) atTop < ⊤ :=
    ae_lt_top' (Measurable.liminf hQmeas).aemeasurable (ne_top_of_le_ne_top hKtop hfat)
  filter_upwards [hae] with ω hω
  obtain ⟨M, hM1, hM2⟩ := exists_between hω
  have hfreq : ∃ᶠ k in atTop, Q k ω < M :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hM1
  refine det _ R ?_ e hepos het M hM2.ne ?_
  · rw [Measure.restrict_apply' measurableSet_Ioc]
    simp
  · refine hfreq.mono (fun k hk => ?_)
    have hk' : Sfun κ R (e k) ω ≤ M * ENNReal.ofReal (e k) := by
      have := (ENNReal.div_le_iff_le_mul
        (Or.inl (by rw [ne_eq, ENNReal.ofReal_eq_zero]; push Not; exact hepos k))
        (Or.inl ENNReal.ofReal_ne_top)).1 hk.le
      exact this
    refine le_trans ?_ hk'
    unfold Sfun
    refine Finset.sum_le_sum (fun j _ => ?_)
    gcongr
    exact Measure.restrict_le_self

theorem OMA.solution : type_of% @OMA.S_mo_497566.main := by
  intro Ω _ P _ κ _ hsecond
  obtain ⟨C, hC, ε₀, hε₀, hb⟩ := extract P κ hsecond
  have hall : ∀ᵐ ω ∂P, ∀ R : ℕ, (κ ω).restrict (Ioc (-(R : ℝ)) R) ≪ volume :=
    ae_all_iff.2 (fun R => ae_R P κ R C hC ε₀ hε₀ hb)
  filter_upwards [hall] with ω hω
  intro N hN
  have h1 : N ⊆ ⋃ R : ℕ, N ∩ Ioc (-(R : ℝ)) R := by
    intro x hx
    obtain ⟨R, hR⟩ := exists_nat_ge (|x| + 1)
    refine mem_iUnion.2 ⟨R, hx, ?_⟩
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  refine measure_mono_null h1 (measure_iUnion_null (fun R => ?_))
  have h3 : ((κ ω).restrict (Ioc (-(R : ℝ)) R)) N = 0 := hω R hN
  rwa [Measure.restrict_apply' measurableSet_Ioc] at h3
