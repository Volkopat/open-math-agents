import OMAStatements.S_mo_280055

open OMA.S_mo_280055 MeasureTheory Set Real

namespace OMA.S_mo_280055.Aux

lemma cs_sub (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => (a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2)) (Ioi 0) ∧
    ∫ u in Ioi (0 : ℝ), (a + b / u ^ 2) * Real.exp (-(a * u - b / u) ^ 2) = √π := by
  set f : ℝ → ℝ := fun u => a * u - b / u with hf
  set f' : ℝ → ℝ := fun u => a + b / u ^ 2 with hf'
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' x) (Ioi 0) x := by
    intro x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    have h1 := ((hasDerivAt_id x).const_mul a).sub ((hasDerivAt_inv hx').const_mul b)
    refine HasDerivAt.hasDerivWithinAt ?_
    convert h1 using 1
    · ext u; simp [hf, div_eq_mul_inv]
    · simp only [hf']; field_simp; ring
  have hinj : InjOn f (Ioi 0) := by
    refine StrictMonoOn.injOn ?_
    intro x hx y hy hxy
    have : b / y < b / x := div_lt_div_of_pos_left hb hx hxy
    simp only [hf]
    nlinarith
  have himg : f '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun w => ?_
    have hs : 0 ≤ w ^ 2 + 4 * a * b := by positivity
    have hs2 := Real.sq_sqrt hs
    have hs3 : |w| < √(w ^ 2 + 4 * a * b) := by
      apply Real.lt_sqrt_of_sq_lt
      rw [sq_abs]; nlinarith [mul_pos ha hb]
    have hw := neg_abs_le w
    have hw2 := le_abs_self w
    have hu : 0 < (w + √(w ^ 2 + 4 * a * b)) / (2 * a) := by
      apply div_pos _ (by positivity); linarith
    refine ⟨_, hu, ?_⟩
    simp only [hf]
    generalize √(w ^ 2 + 4 * a * b) = s at *
    have hne : w + s ≠ 0 := by linarith
    have h2 : b / ((w + s) / (2 * a)) = (s - w) / 2 := by
      rw [div_eq_iff hu.ne']
      field_simp
      nlinarith
    rw [h2]
    field_simp
    ring
  have hg : Integrable (fun w : ℝ => Real.exp (-w ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hI : IntegrableOn (fun w : ℝ => Real.exp (-w ^ 2)) (f '' Ioi 0) := by
    rw [himg]; exact hg.integrableOn
  have key := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj
    (fun w : ℝ => Real.exp (-w ^ 2))
  have key2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj
    (fun w : ℝ => Real.exp (-w ^ 2))
  have hpos : ∀ x ∈ Ioi (0 : ℝ), |f' x| = f' x := fun x hx =>
    abs_of_pos (by have := mem_Ioi.mp hx; simp only [hf']; positivity)
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), |f' x| • Real.exp (-(f x) ^ 2) =
      (a + b / x ^ 2) * Real.exp (-(a * x - b / x) ^ 2) := by
    intro x hx; rw [hpos x hx]; simp [hf, hf']
  refine ⟨?_, ?_⟩
  · have := key.1 hI
    exact this.congr_fun hcongr measurableSet_Ioi
  · rw [himg, Measure.restrict_univ] at key2
    rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, ← key2]
    simpa using integral_gaussian 1

lemma cs (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * u - b / u) ^ 2) = √π / (2 * a) := by
  obtain ⟨hH, hHint⟩ := cs_sub a b ha hb
  set G : ℝ → ℝ := fun u => Real.exp (-(a * u - b / u) ^ 2) with hG
  have hGint : IntegrableOn G (Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ => (a + b / u ^ 2) * G u / a) (Ioi 0) := hH.div_const a
    refine Integrable.mono' h1 ?_ ?_
    · exact (by simp only [hG]; fun_prop : Measurable G).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
      have hu' : 0 < u := hu
      have hGp : 0 < G u := Real.exp_pos _
      rw [Real.norm_of_nonneg hGp.le]
      rw [le_div_iff₀ ha]
      have : 0 ≤ b / u ^ 2 := by positivity
      nlinarith
  -- inversion
  set f : ℝ → ℝ := fun u => b / (a * u) with hf
  set f' : ℝ → ℝ := fun u => -(b / (a * u ^ 2)) with hf'
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' x) (Ioi 0) x := by
    intro x hx
    have hx' : x ≠ 0 := ne_of_gt hx
    have h1 := (hasDerivAt_inv hx').const_mul (b / a)
    refine HasDerivAt.hasDerivWithinAt ?_
    have hfe : f = fun y => b / a * y⁻¹ := by
      ext y; simp only [hf, div_eq_mul_inv, mul_inv]; ring
    have h2 : f' x = b / a * -(x ^ 2)⁻¹ := by
      show -(b / (a * x ^ 2)) = _
      field_simp
    rw [hfe, h2]
    exact h1
  have hinj : InjOn f (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    simp only [hf] at hxy
    field_simp at hxy
    nlinarith
  have himg : f '' Ioi 0 = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : 0 < x := hx
      show 0 < b / (a * x)
      positivity
    · intro hy
      have hy' : 0 < y := hy
      refine ⟨b / (a * y), by show 0 < b / (a * y); positivity, ?_⟩
      simp only [hf]
      field_simp
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj G
  rw [himg] at key
  have hcongr : ∀ x ∈ Ioi (0 : ℝ), |f' x| • G (f x) = (b / (a * x ^ 2)) * G x := by
    intro x hx
    have hx' : 0 < x := hx
    have h1 : a * (b / (a * x)) - b / (b / (a * x)) = -(a * x - b / x) := by
      field_simp; ring
    have h2 : |f' x| = b / (a * x ^ 2) := by
      simp only [hf']; rw [abs_neg]; exact abs_of_pos (by positivity)
    rw [h2, smul_eq_mul]
    simp only [hG, hf]
    rw [h1, neg_sq]
  have key2 : ∫ x in Ioi (0 : ℝ), G x = ∫ x in Ioi (0 : ℝ), (b / (a * x ^ 2)) * G x := by
    rw [key]; exact setIntegral_congr_fun measurableSet_Ioi hcongr
  have hQint : IntegrableOn (fun u : ℝ => a * ((b / (a * u ^ 2)) * G u)) (Ioi 0) :=
    (hH.sub (hGint.const_mul a)).congr_fun
      (fun u hu => by
        have hu' : 0 < u := hu
        show (a + b / u ^ 2) * G u - a * G u = a * ((b / (a * u ^ 2)) * G u)
        field_simp; ring) measurableSet_Ioi
  have h3 : ∫ u in Ioi (0 : ℝ), (a + b / u ^ 2) * G u =
      ∫ u in Ioi (0 : ℝ), (a * G u + a * ((b / (a * u ^ 2)) * G u)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun u hu => by
      have hu' : 0 < u := hu
      field_simp)
  rw [h3, integral_add (hGint.const_mul a) hQint, integral_const_mul, integral_const_mul,
    ← key2] at hHint
  field_simp
  linarith

lemma Jint (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) * Real.exp (-(a ^ 2 * t + b ^ 2 / t)) =
      √π / a * Real.exp (-(2 * a * b)) := by
  have hsub := integral_comp_rpow_Ioi_of_pos (E := ℝ)
    (g := fun t : ℝ => t ^ (-(1 / 2) : ℝ) * Real.exp (-(a ^ 2 * t + b ^ 2 / t))) (p := 2) two_pos
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      (2 * x ^ ((2 : ℝ) - 1)) • ((fun t : ℝ => t ^ (-(1 / 2) : ℝ) *
        Real.exp (-(a ^ 2 * t + b ^ 2 / t))) (x ^ (2 : ℝ))) =
      2 * Real.exp (-(a ^ 2 * x ^ 2 + b ^ 2 / x ^ 2)) := by
    intro x hx
    have hx' : 0 < x := hx
    have h1 : (x ^ (2 : ℝ)) ^ (-(1 / 2) : ℝ) = x⁻¹ := by
      rw [← Real.rpow_mul hx'.le]; norm_num [Real.rpow_neg_one]
    have h2 : x ^ ((2 : ℝ) - 1) = x := by norm_num
    simp only [smul_eq_mul, h1, h2]
    simp only [Real.rpow_two]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at hsub
  rw [← hsub, integral_const_mul]
  rcases hb.eq_or_lt with h0 | hpos
  · subst h0
    have := integral_gaussian_Ioi (a ^ 2)
    simp only [zero_pow two_ne_zero, zero_div, add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have h3 : ∫ x in Ioi (0 : ℝ), Real.exp (-(a ^ 2 * x ^ 2)) = √(π / a ^ 2) / 2 := by
      simpa using integral_gaussian_Ioi (a ^ 2)
    rw [h3, Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha.le]
    ring
  · have h4 : ∀ x ∈ Ioi (0 : ℝ), Real.exp (-(a ^ 2 * x ^ 2 + b ^ 2 / x ^ 2)) =
        Real.exp (-(2 * a * b)) * Real.exp (-(a * x - b / x) ^ 2) := by
      intro x hx
      have hx' : 0 < x := hx
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h4, integral_const_mul, cs a b ha hpos]
    field_simp

lemma summable_exp_sq (c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-(c * (n : ℝ) ^ 2))) := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).mul_left (1 / c)) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with n hn
  have hn' : 0 < (n : ℝ) ^ 2 := by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    positivity
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_neg (abs_nonneg _), Real.rpow_two,
    sq_abs, Real.exp_neg]
  have h1 : c * (n : ℝ) ^ 2 ≤ Real.exp (c * (n : ℝ) ^ 2) := by
    linarith [Real.add_one_le_exp (c * (n : ℝ) ^ 2)]
  have h2 : 0 < c * (n : ℝ) ^ 2 := by positivity
  calc (Real.exp (c * (n : ℝ) ^ 2))⁻¹ ≤ (c * (n : ℝ) ^ 2)⁻¹ := inv_anti₀ h2 h1
    _ = 1 / c * ((n : ℝ) ^ 2)⁻¹ := by field_simp

lemma theta_prod (t : ℝ) (ht : 0 < t) :
    ∑' p : ℤ × ℤ, Real.exp (-(t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) =
      (π / t) * ∑' p : ℤ × ℤ, Real.exp (-((π ^ 2 / t) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
  have hpi := Real.pi_pos
  have h1 := Real.tsum_exp_neg_mul_int_sq (a := t / π) (by positivity)
  have e1 : ∀ n : ℤ, -π * (t / π) * (n : ℝ) ^ 2 = -(t * (n : ℝ) ^ 2) := by
    intro n; field_simp
  have e2 : ∀ n : ℤ, -π / (t / π) * (n : ℝ) ^ 2 = -((π ^ 2 / t) * (n : ℝ) ^ 2) := by
    intro n; field_simp
  simp only [e1, e2] at h1
  have hs1 := summable_exp_sq t ht
  have hs2 := summable_exp_sq (π ^ 2 / t) (by positivity)
  have hprod : ∀ c : ℝ, 0 < c →
      ∑' p : ℤ × ℤ, Real.exp (-(c * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) =
        (∑' n : ℤ, Real.exp (-(c * (n : ℝ) ^ 2))) * ∑' n : ℤ, Real.exp (-(c * (n : ℝ) ^ 2)) := by
    intro c hc
    have hn := summable_exp_sq c hc
    rw [tsum_mul_tsum_of_summable_norm (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hn)
      (by simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hn)]
    refine tsum_congr fun p => ?_
    rw [← Real.exp_add]; congr 1; ring
  rw [hprod t ht, hprod (π ^ 2 / t) (by positivity), h1]
  have h3 : ((t / π) ^ (1 / 2 : ℝ)) ^ 2 = t / π := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sq_sqrt (by positivity)
  have h4 : 0 < (t / π) ^ (1 / 2 : ℝ) := by positivity
  generalize (t / π) ^ (1 / 2 : ℝ) = r at *
  generalize ∑' n : ℤ, Real.exp (-(π ^ 2 / t * (n : ℝ) ^ 2)) = T
  have : (π / t) = 1 / r ^ 2 := by rw [h3]; field_simp
  rw [this]; field_simp

lemma nn_facts (p : ℤ × ℤ) (hp : p ≠ 0) :
    0 < ‖(finTwoArrowEquiv ℤ).symm p‖ ∧
      ‖(finTwoArrowEquiv ℤ).symm p‖ ≤ √((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
  constructor
  · apply norm_pos_iff.2
    intro h
    apply hp
    have := congrArg (finTwoArrowEquiv ℤ) h
    simp at this
    exact this
  · apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    fin_cases i
    · simp only [Int.norm_eq_abs]
      simpa [finTwoArrowEquiv] using Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.2 : ℝ)])
    · simp only [Int.norm_eq_abs]
      simpa [finTwoArrowEquiv] using Real.abs_le_sqrt (by nlinarith [sq_nonneg (p.1 : ℝ)])

lemma summ_nn : Summable (fun p : ℤ × ℤ => ‖(finTwoArrowEquiv ℤ).symm p‖ ^ (-3 : ℝ)) := by
  have h := EisensteinSeries.summable_one_div_norm_rpow (k := 3) (by norm_num)
  exact ((finTwoArrowEquiv ℤ).symm.summable_iff (f := fun x : Fin 2 → ℤ => ‖x‖ ^ (-3 : ℝ))).2 h

lemma summ_w (a : ℝ) (ha : 0 < a) :
    Summable (fun p : ℤ × ℤ => ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹) := by
  refine Summable.of_norm_bounded_eventually summ_nn ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ × ℤ)] with p hp
  obtain ⟨h1, h2⟩ := nn_facts p hp
  set nn := ‖(finTwoArrowEquiv ℤ).symm p‖
  have hs : 0 ≤ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by positivity
  have h3 : nn ^ 2 ≤ a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := by
    have := Real.sq_sqrt hs
    nlinarith [pow_le_pow_left₀ h1.le h2 2, sq_nonneg a]
  have h4 : nn ^ (3 : ℝ) ≤ (a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ) := by
    calc nn ^ (3 : ℝ) = (nn ^ 2) ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg h1.le]
  exact inv_anti₀ (by positivity) h4

lemma summ_E (a : ℝ) (ha : 0 < a) :
    Summable (fun p : ℤ × ℤ => Real.exp (-(2 * π * a * √((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)))) := by
  refine Summable.of_norm_bounded_eventually (summ_nn.mul_left (6 / (2 * π * a) ^ 3)) ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ × ℤ)] with p hp
  obtain ⟨h1, h2⟩ := nn_facts p hp
  set nn := ‖(finTwoArrowEquiv ℤ).symm p‖
  have hpi := Real.pi_pos
  set y := 2 * π * a * √((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : 0 < y := lt_of_lt_of_le (by positivity)
    (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * π * a))
  have h5 := Real.pow_div_factorial_le_exp y hy0 3
  have hc : 0 < 2 * π * a := by positivity
  have h6 : (2 * π * a * nn) ^ 3 ≤ y ^ 3 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2 hc.le) 3
  have h7 : 0 < (2 * π * a * nn) ^ 3 := by positivity
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, Real.rpow_neg h1.le]
  have h8 : y ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp y := h5
  have h9 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h9] at h8
  calc (Real.exp y)⁻¹ ≤ (y ^ 3 / 6)⁻¹ := inv_anti₀ (by positivity) h8
    _ ≤ ((2 * π * a * nn) ^ 3 / 6)⁻¹ := inv_anti₀ (by positivity) (by linarith [div_le_div_of_nonneg_right h6 (by norm_num : (0 : ℝ) ≤ 6)])
    _ = 6 / (2 * π * a) ^ 3 * (nn ^ (3 : ℝ))⁻¹ := by
      rw [show (nn ^ (3 : ℝ)) = nn ^ (3 : ℕ) from by exact_mod_cast Real.rpow_natCast nn 3]
      field_simp

lemma gamma32 : Real.Gamma (3 / 2 : ℝ) = √π / 2 := by
  have := Real.Gamma_add_one (s := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at this
  rw [this]; ring

lemma tau_int (w : ℝ) (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), t ^ (1 / 2 : ℝ) * Real.exp (-(w * t)) =
      Real.Gamma (3 / 2) * (w ^ (3 / 2 : ℝ))⁻¹ := by
  have := integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (r := w) (by norm_num) hw
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at this
  rw [this, one_div, Real.inv_rpow hw.le]; ring

lemma tau_integrable (w : ℝ) (hw : 0 < w) :
    Integrable (fun t : ℝ => t ^ (1 / 2 : ℝ) * Real.exp (-(w * t))) (volume.restrict (Ioi 0)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [tau_int w hw]
  have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  positivity

lemma sig_int (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    Integrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ) * Real.exp (-(a ^ 2 * t + b ^ 2 / t)))
      (volume.restrict (Ioi 0)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [Jint a b ha hb]
  positivity

lemma pointwise (a : ℝ) (t : ℝ) (ht : 0 < t) :
    ∑' p : ℤ × ℤ, t ^ (1 / 2 : ℝ) *
        Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t)) =
      π * ∑' q : ℤ × ℤ, t ^ (-(1 / 2) : ℝ) *
        Real.exp (-(a ^ 2 * t + (π * √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) ^ 2 / t)) := by
  have hpi := Real.pi_pos
  have e1 : ∀ p : ℤ × ℤ, t ^ (1 / 2 : ℝ) *
        Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t)) =
      (t ^ (1 / 2 : ℝ) * Real.exp (-(a ^ 2 * t))) *
        Real.exp (-(t * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2))) := by
    intro p
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have e2 : ∀ q : ℤ × ℤ, t ^ (-(1 / 2) : ℝ) *
        Real.exp (-(a ^ 2 * t + (π * √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) ^ 2 / t)) =
      (t ^ (-(1 / 2) : ℝ) * Real.exp (-(a ^ 2 * t))) *
        Real.exp (-((π ^ 2 / t) * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2))) := by
    intro q
    rw [mul_assoc, ← Real.exp_add]; congr 2
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  simp only [e1, e2]
  rw [tsum_mul_left, tsum_mul_left, theta_prod t ht]
  have hr : 0 < t ^ (1 / 2 : ℝ) := by positivity
  have hrr : t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = t := by
    rw [← Real.rpow_add ht]; norm_num
  have hneg : t ^ (-(1 / 2) : ℝ) = (t ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg ht.le _
  rw [hneg]
  generalize t ^ (1 / 2 : ℝ) = r at *
  generalize ∑' q : ℤ × ℤ, Real.exp (-(π ^ 2 / t * ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2))) = T
  have : t = r * r := hrr.symm
  subst this
  field_simp

lemma key (a : ℝ) (ha : 0 < a) :
    Real.Gamma (3 / 2) * ∑' p : ℤ × ℤ, ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹ =
      π * (√π / a) *
        ∑' q : ℤ × ℤ, Real.exp (-(2 * π * a * √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2))) := by
  have hw : ∀ p : ℤ × ℤ, 0 < a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 := fun p => by positivity
  have hFint : ∀ p : ℤ × ℤ, Integrable (fun t : ℝ => t ^ (1 / 2 : ℝ) *
      Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t))) (volume.restrict (Ioi 0)) :=
    fun p => tau_integrable _ (hw p)
  have hnorm : ∀ p : ℤ × ℤ, ∫ t in Ioi (0 : ℝ), ‖t ^ (1 / 2 : ℝ) *
      Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t))‖ =
      Real.Gamma (3 / 2) * ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
    intro p
    rw [← tau_int _ (hw p)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have : 0 < t := ht
    exact Real.norm_of_nonneg (by positivity)
  have hFsum : Summable fun p : ℤ × ℤ => ∫ t in Ioi (0 : ℝ), ‖t ^ (1 / 2 : ℝ) *
      Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t))‖ := by
    simp only [hnorm]; exact (summ_w a ha).mul_left _
  have h1 := integral_tsum_of_summable_integral_norm hFint hFsum
  simp only [tau_int _ (hw _)] at h1
  rw [tsum_mul_left] at h1
  rw [h1]
  have h2 : ∫ t in Ioi (0 : ℝ), ∑' p : ℤ × ℤ, t ^ (1 / 2 : ℝ) *
        Real.exp (-((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) * t)) =
      ∫ t in Ioi (0 : ℝ), π * ∑' q : ℤ × ℤ, t ^ (-(1 / 2) : ℝ) *
        Real.exp (-(a ^ 2 * t + (π * √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) ^ 2 / t)) :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => pointwise a t ht)
  rw [h2, integral_const_mul]
  have hpi := Real.pi_pos
  have hGint : ∀ q : ℤ × ℤ, Integrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ) *
      Real.exp (-(a ^ 2 * t + (π * √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) ^ 2 / t)))
      (volume.restrict (Ioi 0)) := fun q => sig_int a _ ha (by positivity)
  have hJ : ∀ q : ℤ × ℤ, ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2) : ℝ) *
      Real.exp (-(a ^ 2 * t + (π * √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) ^ 2 / t)) =
      √π / a * Real.exp (-(2 * π * a * √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2))) := by
    intro q
    rw [Jint a _ ha (by positivity)]
    congr 2; ring
  have hGnorm : ∀ q : ℤ × ℤ, ∫ t in Ioi (0 : ℝ), ‖t ^ (-(1 / 2) : ℝ) *
      Real.exp (-(a ^ 2 * t + (π * √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) ^ 2 / t))‖ =
      √π / a * Real.exp (-(2 * π * a * √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2))) := by
    intro q
    rw [← hJ q]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have : 0 < t := ht
    exact Real.norm_of_nonneg (by positivity)
  have hGsum : Summable fun q : ℤ × ℤ => ∫ t in Ioi (0 : ℝ), ‖t ^ (-(1 / 2) : ℝ) *
      Real.exp (-(a ^ 2 * t + (π * √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2)) ^ 2 / t))‖ := by
    simp only [hGnorm]; exact (summ_E a ha).mul_left _
  have h3 := integral_tsum_of_summable_integral_norm hGint hGsum
  rw [← h3]
  simp only [hJ]
  rw [tsum_mul_left]
  ring

end OMA.S_mo_280055.Aux

theorem OMA.solution : type_of% @OMA.S_mo_280055.main := by
  intro a ha
  refine ⟨Aux.summ_w a ha, Aux.summ_E a ha, ?_⟩
  have h := Aux.key a ha
  rw [Aux.gamma32] at h
  have hpi := Real.pi_pos
  have hs : 0 < √π := Real.sqrt_pos.2 hpi
  have hsq : √π * √π = π := Real.mul_self_sqrt hpi.le
  generalize ∑' p : ℤ × ℤ, ((a ^ 2 + (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ (3 / 2 : ℝ))⁻¹ = S at *
  generalize ∑' q : ℤ × ℤ, Real.exp (-(2 * π * a * √((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2))) = E at *
  have : √π / 2 * S = √π / 2 * (2 * π / a * E) := by
    rw [h]; field_simp
  exact mul_left_cancel₀ (by positivity) this
