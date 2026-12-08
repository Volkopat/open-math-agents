import OMAStatements.S_mo_377724

open OMA.S_mo_377724 Set
open scoped Pointwise

lemma deriv_f (y : ℝ) : deriv f y = y ^ 3 := by
  have h : HasDerivAt (fun x : ℝ => x ^ 4 / 4) (y ^ 3) y := by
    have := (hasDerivAt_pow 4 y).div_const 4
    have e : ((4 : ℕ) : ℝ) * y ^ (4 - 1) / 4 = y ^ 3 := by norm_num
    rw [e] at this
    exact this
  exact h.deriv

lemma expl_deriv (x0 t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ => x0 / Real.sqrt (1 + 2 * s * x0 ^ 2))
      (-(x0 / Real.sqrt (1 + 2 * t * x0 ^ 2)) ^ 3) t := by
  have hpos : 0 < 1 + 2 * t * x0 ^ 2 := by positivity
  have hu : HasDerivAt (fun s : ℝ => 1 + 2 * s * x0 ^ 2) (2 * x0 ^ 2) t := by
    have := ((hasDerivAt_id t).const_mul 2).mul_const (x0 ^ 2) |>.const_add 1
    simpa using this
  have hs := hu.sqrt hpos.ne'
  have hsq : Real.sqrt (1 + 2 * t * x0 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hd := (hasDerivAt_const t x0).div hs hsq
  exact hd.congr_deriv (by field_simp; ring)

lemma lip_cube (R : ℝ) (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal (3 * R ^ 2)) (fun y : ℝ => -y ^ 3) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ha hb
  rw [Real.dist_eq, Real.dist_eq]
  have h1 : -a ^ 3 - -b ^ 3 = (b - a) * (a ^ 2 + a * b + b ^ 2) := by ring
  rw [h1, abs_mul]
  have hab := abs_le.1 ha
  have hbb := abs_le.1 hb
  have h3 : |a ^ 2 + a * b + b ^ 2| ≤ 3 * R ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have : |b - a| = |a - b| := abs_sub_comm _ _
  rw [Real.coe_toNNReal _ (by positivity)]
  rw [this, mul_comm]
  exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _) |>.trans_eq (by ring)

lemma X_half (X : ℝ → ℝ → ℝ) (h0 : ∀ x, X 0 x = x)
    (h1 : ∀ x, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => X s x) (-deriv f (X t x)) t)
    (h2 : ∀ x, HasDerivWithinAt (fun s => X s x) (-deriv f x) (Set.Ici 0) 0) (x : ℝ) :
    X (1 / 2) x = x / Real.sqrt (1 + x ^ 2) := by
  have hcont : ContinuousOn (fun s => X s x) (Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h | h
    · subst h; exact (h2 x).continuousWithinAt
    · exact (h1 x t h).continuousAt.continuousWithinAt
  -- monotonicity of the square
  have hanti : AntitoneOn (fun s => (X s x) ^ 2) (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hcont.pow 2
    · rw [interior_Ici]
      intro t ht
      exact ((h1 x t ht).pow 2).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have hd : HasDerivAt (fun s => X s x ^ 2)
          (((2 : ℕ) : ℝ) * X t x ^ (2 - 1) * (-deriv f (X t x))) t := (h1 x t ht).pow 2
      rw [hd.deriv, deriv_f]
      have e : ((2 : ℕ) : ℝ) * X t x ^ (2 - 1) * -(X t x ^ 3) = -(2 * X t x ^ 4) := by
        norm_num; ring
      rw [e]
      have : (0 : ℝ) ≤ X t x ^ 4 := by positivity
      linarith
  have hbound : ∀ t ∈ Ici (0 : ℝ), |X t x| ≤ |x| := by
    intro t ht
    have := hanti (Set.mem_Ici.2 le_rfl) ht ht
    simp only [h0] at this
    exact sq_le_sq.1 this
  have hE : ∀ t ∈ Ici (0 : ℝ), |x / Real.sqrt (1 + 2 * t * x ^ 2)| ≤ |x| := by
    intro t ht
    have ht' : (0 : ℝ) ≤ t := ht
    have hge : 1 ≤ Real.sqrt (1 + 2 * t * x ^ 2) := by
      rw [Real.one_le_sqrt]; nlinarith [sq_nonneg x]
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (1 + 2 * t * x ^ 2))]
    calc |x| / Real.sqrt (1 + 2 * t * x ^ 2) ≤ |x| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) one_pos hge
      _ = |x| := div_one _
  have key := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ y => -y ^ 3) (s := fun _ => Metric.closedBall 0 |x|) (K := Real.toNNReal (3 * |x| ^ 2))
    (f := fun s => X s x) (g := fun s => x / Real.sqrt (1 + 2 * s * x ^ 2)) (a := 0) (b := 1)
    (fun _ _ => lip_cube _ (abs_nonneg _))
    (hcont.mono Icc_subset_Ici_self)
    (by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simpa [deriv_f, h0] using h2 x
      · simpa [deriv_f] using (h1 x t h).hasDerivWithinAt)
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact hbound t ht.1)
    (by
      apply ContinuousOn.div continuousOn_const
      · apply Continuous.continuousOn
        fun_prop
      · intro t ht
        have : (0 : ℝ) < 1 + 2 * t * x ^ 2 := by have := ht.1; positivity
        exact (Real.sqrt_pos.2 this).ne')
    (fun t ht => (expl_deriv x t ht.1).hasDerivWithinAt)
    (fun t ht => by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact hE t ht.1)
    (by simp [h0])
  have := key (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
  simp only at this
  rw [this]
  congr 2
  ring


noncomputable def T (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

lemma T_cont : Continuous T := by
  unfold T
  apply Continuous.div continuous_id
  · fun_prop
  · intro x
    exact (Real.sqrt_pos.2 (by positivity)).ne'

lemma T_lo (x : ℝ) (h : 11 / 25 ≤ x) : 2 / 5 ≤ T x := by
  unfold T
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
  have hp : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [le_div_iff₀ hp]
  by_contra hc
  push Not at hc
  nlinarith [hs, hp, hc]

lemma T_hi (x : ℝ) (h : x ≤ 3 / 4) : T x ≤ 3 / 5 := by
  unfold T
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
  have hp : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hp]
  by_contra hc
  push Not at hc
  nlinarith [hs, hp, hc]

lemma T_odd (x : ℝ) : T (-x) = -T x := by
  unfold T
  rw [neg_sq, neg_div]

lemma T_small (x : ℝ) (h : |T x| ≤ 1 / 10) : |x| ≤ 101 / 1000 := by
  unfold T at h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + x ^ 2 by positivity)
  have hp : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
  by_contra hc
  push Not at hc
  have h1 : 0 ≤ |x| := abs_nonneg _
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [hs, hp, hc, h, h2]


open MeasureTheory ProbabilityTheory ENNReal

lemma gauss_upper (a b : ℝ) :
    gaussianReal 0 1 (Icc a b) ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (b - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Icc a b, gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        apply setLIntegral_mono' measurableSet_Icc
        intro x _
        rw [gaussianPDF_def]
        apply ENNReal.ofReal_le_ofReal
        unfold gaussianPDFReal
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have : Real.exp (-x ^ 2 / 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ x ^ 2 := sq_nonneg x
          linarith [div_nonneg this (by norm_num : (0:ℝ) ≤ 2)]
        have hp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left this hp
          _ = _ := mul_one _
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (b - a)) := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]

lemma gauss_lower (a b : ℝ) (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ x ∈ Icc a b, c ≤ Real.exp (-x ^ 2 / 2)) :
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * c * (b - a)) ≤ gaussianReal 0 1 (Icc a b) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * c * (b - a))
      = ∫⁻ _ in Icc a b, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * c) := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ x in Icc a b, gaussianPDF 0 1 x := by
        apply setLIntegral_mono' measurableSet_Icc
        intro x hx
        rw [gaussianPDF_def]
        apply ENNReal.ofReal_le_ofReal
        unfold gaussianPDFReal
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have := hc x hx
        have hp : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
        exact mul_le_mul_of_nonneg_left this hp

lemma not_lc : ¬ IsLogConcave (Measure.map T (gaussianReal 0 1)) := by
  intro hlc
  set γ := gaussianReal 0 1 with hγ
  set ν := Measure.map T γ with hν
  have hT : Measurable T := T_cont.measurable
  have hA : (2 / 5 : ℝ) ≤ 3 / 5 := by norm_num
  have hlc' := hlc (Icc (2 / 5) (3 / 5)) (Icc (-(3 / 5)) (-(2 / 5))) measurableSet_Icc
    measurableSet_Icc (1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hlc'
  -- upper bound for the sum set
  have hsum : ((1 / 2 : ℝ) • Icc (2 / 5 : ℝ) (3 / 5) + (1 / 2 : ℝ) • Icc (-(3 / 5) : ℝ) (-(2 / 5)))
      ⊆ Icc (-(1 / 10)) (1 / 10) := by
    intro z hz
    obtain ⟨u, hu, w, hw, rfl⟩ := Set.mem_add.1 hz
    obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.1 hu
    obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.1 hw
    simp only [smul_eq_mul, mem_Icc] at ha hb ⊢
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hS : ν (Icc (-(1 / 10)) (1 / 10)) ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (202 / 1000)) := by
    rw [hν, Measure.map_apply hT measurableSet_Icc]
    refine le_trans (measure_mono ?_) ((gauss_upper (-(101 / 1000)) (101 / 1000)).trans (le_of_eq ?_))
    · intro x hx
      simp only [mem_preimage, mem_Icc] at hx
      have := T_small x (abs_le.2 (by constructor <;> linarith [hx.1, hx.2]))
      exact abs_le.1 this
    · congr 2; ring
  have hexp : (7 / 10 : ℝ) < Real.exp (-(3 / 4) ^ 2 / 2) := by
    have := Real.add_one_le_exp (-(3 / 4) ^ 2 / 2)
    norm_num at this ⊢
    linarith
  have hAl : ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(3 / 4) ^ 2 / 2) * (31 / 100))
      ≤ ν (Icc (2 / 5) (3 / 5)) := by
    rw [hν, Measure.map_apply hT measurableSet_Icc]
    refine le_trans ?_ (measure_mono (s := Icc (11 / 25) (3 / 4)) ?_)
    · refine le_trans (le_of_eq ?_) (gauss_lower (11 / 25) (3 / 4) (Real.exp (-(3 / 4) ^ 2 / 2)) (Real.exp_pos _).le ?_)
      · congr 2; ring
      · intro x hx
        apply Real.exp_le_exp.2
        have h1 := hx.1
        have h2 := hx.2
        have : x ^ 2 ≤ (3 / 4) ^ 2 := by nlinarith
        linarith
    · intro x hx
      exact ⟨T_lo x hx.1, T_hi x hx.2⟩
  have hBl : ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(3 / 4) ^ 2 / 2) * (31 / 100))
      ≤ ν (Icc (-(3 / 5)) (-(2 / 5))) := by
    rw [hν, Measure.map_apply hT measurableSet_Icc]
    refine le_trans ?_ (measure_mono (s := Icc (-(3 / 4)) (-(11 / 25))) ?_)
    · refine le_trans (le_of_eq ?_) (gauss_lower (-(3 / 4)) (-(11 / 25)) (Real.exp (-(3 / 4) ^ 2 / 2)) (Real.exp_pos _).le ?_)
      · congr 2; ring
      · intro x hx
        apply Real.exp_le_exp.2
        have h1 := hx.1
        have h2 := hx.2
        have : x ^ 2 ≤ (3 / 4) ^ 2 := by nlinarith
        linarith
    · intro x hx
      have h1 := T_lo (-x) (by linarith [hx.2])
      have h2 := T_hi (-x) (by linarith [hx.1])
      rw [T_odd] at h1 h2
      exact ⟨by linarith, by linarith⟩
  set m := ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(3 / 4) ^ 2 / 2) * (31 / 100)) with hm
  have h1 : m ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) ≤ ν (Icc (2 / 5) (3 / 5)) ^ (1 / 2 : ℝ) * ν (Icc (-(3 / 5)) (-(2 / 5))) ^ (1 / 2 : ℝ) :=
    mul_le_mul' (ENNReal.rpow_le_rpow hAl (by norm_num)) (ENNReal.rpow_le_rpow hBl (by norm_num))
  have h2 : m ^ (1 / 2 : ℝ) * m ^ (1 / 2 : ℝ) = m := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have h3 : m ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (202 / 1000)) :=
    h2 ▸ h1.trans (hlc'.trans (measure_mono hsum) |>.trans hS)
  rw [hm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hK : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  nlinarith [mul_pos hK (sub_pos.2 hexp)]

theorem OMA.solution : type_of% @OMA.S_mo_377724.main := by
  intro X h0 h1 h2 hlc
  have hX : X (1 / 2) = T := funext fun x => by
    rw [X_half X h0 h1 h2 x]
    rfl
  rw [hX] at hlc
  exact not_lc hlc
