import OMAStatements.S_mo_447970

open OMA.S_mo_447970

noncomputable def ph (R y x : ℝ) : ℝ := 2 * x * (Real.sqrt (R ^ 2 - x ^ 2) - y)

lemma ph_cont (R y : ℝ) : Continuous (ph R y) := by
  unfold ph
  fun_prop

lemma ph_self (R a : ℝ) : ph R (Real.sqrt (R ^ 2 - a ^ 2)) a = 0 := by
  unfold ph; ring

lemma root_le (R y x : ℝ) (hR : 0 ≤ R) (hy : 0 ≤ y) (hx : 0 < x) (h : ph R y x = 1) :
    x ≤ R ∧ y < Real.sqrt (R ^ 2 - x ^ 2) := by
  have hpos : 0 < Real.sqrt (R ^ 2 - x ^ 2) - y := by
    unfold ph at h
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2 * x) hneg
    linarith
  have hlt : y < Real.sqrt (R ^ 2 - x ^ 2) := by linarith
  refine ⟨?_, hlt⟩
  have hp : 0 < Real.sqrt (R ^ 2 - x ^ 2) := lt_of_le_of_lt hy hlt
  have h2 : 0 < R ^ 2 - x ^ 2 := Real.sqrt_pos.mp hp
  by_contra hxR
  push Not at hxR
  nlinarith

lemma S_compact (R y : ℝ) (hR : 0 ≤ R) (hy : 0 ≤ y) :
    IsCompact {x : ℝ | 0 < x ∧ ph R y x = 1} := by
  have : {x : ℝ | 0 < x ∧ ph R y x = 1} = Set.Icc 0 R ∩ {x | ph R y x = 1} := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨⟨hx.le, (root_le R y x hR hy hx h).1⟩, h⟩
    · rintro ⟨⟨h0, _⟩, h⟩
      refine ⟨?_, h⟩
      rcases h0.lt_or_eq with h0 | h0
      · exact h0
      · subst h0
        simp [ph] at h
  rw [this]
  exact isCompact_Icc.inter_right (isClosed_eq (ph_cont R y) continuous_const)

lemma ivt_root (R a x : ℝ) (hxa : x ≤ a) (h : 1 ≤ ph R (Real.sqrt (R ^ 2 - a ^ 2)) x) :
    ∃ t, x ≤ t ∧ t ≤ a ∧ ph R (Real.sqrt (R ^ 2 - a ^ 2)) t = 1 := by
  have h1 : (1:ℝ) ∈ Set.Icc (ph R (Real.sqrt (R ^ 2 - a ^ 2)) a) (ph R (Real.sqrt (R ^ 2 - a ^ 2)) x) :=
    ⟨by rw [ph_self]; norm_num, h⟩
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ :=
    intermediate_value_Icc' hxa (ph_cont R _).continuousOn h1
  exact ⟨t, ht1, ht2, ht⟩

lemma le_sSup_root (R a x : ℝ) (hR : 0 ≤ R) (ha : 0 ≤ Real.sqrt (R ^ 2 - a ^ 2)) (hx : 0 < x) (hxa : x ≤ a)
    (h : 1 ≤ ph R (Real.sqrt (R ^ 2 - a ^ 2)) x) :
    x ≤ sSup {t : ℝ | 0 < t ∧ ph R (Real.sqrt (R ^ 2 - a ^ 2)) t = 1} := by
  obtain ⟨t, h1, _, h3⟩ := ivt_root R a x hxa h
  have hmem : t ∈ {t : ℝ | 0 < t ∧ ph R (Real.sqrt (R ^ 2 - a ^ 2)) t = 1} := ⟨lt_of_lt_of_le hx h1, h3⟩
  have hbdd : BddAbove {t : ℝ | 0 < t ∧ ph R (Real.sqrt (R ^ 2 - a ^ 2)) t = 1} :=
    ⟨R, fun s hs => (root_le R _ s hR ha hs.1 hs.2).1⟩
  exact h1.trans (le_csSup hbdd hmem)

lemma sum_eq (R a b : ℝ) (hR : 0 ≤ R) (ha : 0 < a) (haR : a ≤ R) (hb : 0 < b) (hba : b < a)
    (h : ph R (Real.sqrt (R ^ 2 - a ^ 2)) b = 1) :
    Real.sqrt (R ^ 2 - b ^ 2) + Real.sqrt (R ^ 2 - a ^ 2) = 2 * b * (a ^ 2 - b ^ 2) := by
  unfold ph at h
  have hY : Real.sqrt (R ^ 2 - b ^ 2) ^ 2 = R ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hy : Real.sqrt (R ^ 2 - a ^ 2) ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  linear_combination (-(Real.sqrt (R ^ 2 - b ^ 2) + Real.sqrt (R ^ 2 - a ^ 2))) * h
    + (2 * b) * hY - (2 * b) * hy

lemma ph_half (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (haR : a ≤ R) (h : 8 * R ≤ 3 * a ^ 3) :
    1 ≤ ph R (Real.sqrt (R ^ 2 - a ^ 2)) (a / 2) := by
  unfold ph
  set p := Real.sqrt (R ^ 2 - (a / 2) ^ 2) with hp
  set q := Real.sqrt (R ^ 2 - a ^ 2) with hq
  have hp2 : p ^ 2 = R ^ 2 - (a / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq2 : q ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hpR : p ≤ R := by nlinarith
  have hqR : q ≤ R := by nlinarith
  have hqp : q ≤ p := by nlinarith
  have hpq : (p - q) * (p + q) = 3 * a ^ 2 / 4 := by nlinarith
  have h1 : 3 * a ^ 2 / 4 ≤ (p - q) * (2 * R) := by
    rw [← hpq]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 8 * R ≤ 8 * R * (a * (p - q)) := by
    nlinarith [mul_pos ha ha]
  have h3 : 0 < 8 * R := by linarith
  nlinarith

lemma cube_lb (R a b : ℝ) (hR : 3 ≤ R) (ha : 0 < a) (haR : a ≤ R) (hb : 0 < b) (hba : b < a)
    (hsum : Real.sqrt (R ^ 2 - b ^ 2) + Real.sqrt (R ^ 2 - a ^ 2) = 2 * b * (a ^ 2 - b ^ 2))
    (hmax : ∀ x : ℝ, 0 < x → x ≤ a → 1 ≤ ph R (Real.sqrt (R ^ 2 - a ^ 2)) x → x ≤ b) :
    R ≤ 512 * b ^ 3 := by
  have hR0 : 0 < R := by linarith
  by_cases h1 : 8 * R ≤ 3 * a ^ 3
  · have h2 := ph_half R a hR0 ha haR h1
    have h3 : a / 2 ≤ b := hmax (a / 2) (by linarith) (by linarith) h2
    have h4 : (a / 2) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by linarith) h3 3
    nlinarith
  · push Not at h1
    have hR2 : 9 ≤ R ^ 2 := by nlinarith
    have hR4 : 81 ≤ R ^ 4 := by nlinarith
    have h6 : (a ^ 2) ^ 3 < (8 * R / 3) ^ 2 := by
      rw [show (a ^ 2) ^ 3 = (a ^ 3) ^ 2 by ring]
      exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    have ha2 : a ^ 2 ≤ 3 * R ^ 2 / 4 := by
      by_contra hc
      push Not at hc
      have h7 : (3 * R ^ 2 / 4) ^ 3 < (a ^ 2) ^ 3 := pow_lt_pow_left₀ hc (by positivity) (by norm_num)
      have h8 : R ^ 6 = R ^ 2 * R ^ 4 := by ring
      nlinarith
    have hb2 : R ^ 2 / 4 ≤ R ^ 2 - b ^ 2 := by nlinarith
    have hY : R / 2 ≤ Real.sqrt (R ^ 2 - b ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have hy0 : 0 ≤ Real.sqrt (R ^ 2 - a ^ 2) := Real.sqrt_nonneg _
    have h9 : R / 4 ≤ b * a ^ 2 := by nlinarith
    have h10 : (R / 4) ^ 3 ≤ (b * a ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h9 3
    have h11 : (b * a ^ 2) ^ 3 = b ^ 3 * (a ^ 2) ^ 3 := by ring
    have hb3 : 0 < b ^ 3 := by positivity
    have h12 : b ^ 3 * (a ^ 2) ^ 3 ≤ b ^ 3 * (8 * R / 3) ^ 2 :=
      mul_le_mul_of_nonneg_left h6.le hb3.le
    have h13 : R ^ 3 / 64 ≤ b ^ 3 * (64 * R ^ 2 / 9) := by nlinarith
    have hR20 : 0 < R ^ 2 := by positivity
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hR20 hR0]

lemma term_ub (R a : ℝ) (hR : 0 < R) (ha : 0 < a) (haR : a ≤ R)
    (hno : ¬ ∃ x : ℝ, 0 < x ∧ ph R (Real.sqrt (R ^ 2 - a ^ 2)) x = 1) :
    3 * a ^ 3 < 8 * R := by
  by_contra h
  push Not at h
  have h2 := ph_half R a hR ha haR h
  obtain ⟨t, h1, _, h3⟩ := ivt_root R a (a / 2) (by linarith) h2
  exact hno ⟨t, lt_of_lt_of_le (by linarith) h1, h3⟩

lemma ratio_le (R a b : ℝ) (hR : 0 ≤ R) (ha : 0 < a) (haR : a ≤ R) (hb : 0 < b) (hba : b < a)
    (hsum : Real.sqrt (R ^ 2 - b ^ 2) + Real.sqrt (R ^ 2 - a ^ 2) = 2 * b * (a ^ 2 - b ^ 2))
    (hcube : R ≤ 512 * b ^ 3) : a ≤ 24 * b := by
  have _h1 := haR
  have _h2 := hba
  have hYR : Real.sqrt (R ^ 2 - b ^ 2) ≤ R := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact hR
    · nlinarith
  have hyR : Real.sqrt (R ^ 2 - a ^ 2) ≤ R := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact hR
    · nlinarith
  have h1 : b * (a ^ 2 - b ^ 2) ≤ R := by nlinarith
  have h2 : a ^ 2 - b ^ 2 ≤ 512 * b ^ 2 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos hb hb]
  by_contra hc
  push Not at hc
  nlinarith [mul_pos hb hb]

/-- one stage of the recursion -/
lemma stage (R a b : ℝ) (hR : 3 ≤ R) (ha : 0 < a) (haR : a ≤ R)
    (hne : ∃ x : ℝ, 0 < x ∧ ph R (Real.sqrt (R ^ 2 - a ^ 2)) x = 1)
    (hb : b = sSup {x : ℝ | 0 < x ∧ ph R (Real.sqrt (R ^ 2 - a ^ 2)) x = 1}) :
    0 < b ∧ b < a ∧ ph R (Real.sqrt (R ^ 2 - a ^ 2)) b = 1 ∧ R ≤ 512 * b ^ 3 ∧ a ≤ 24 * b := by
  have hR0 : 0 ≤ R := by linarith
  have hy0 : 0 ≤ Real.sqrt (R ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  have hmem : b ∈ {x : ℝ | 0 < x ∧ ph R (Real.sqrt (R ^ 2 - a ^ 2)) x = 1} := by
    rw [hb]
    exact (S_compact R _ hR0 hy0).sSup_mem hne
  obtain ⟨hb0, hbph⟩ := hmem
  have hlt := (root_le R _ b hR0 hy0 hb0 hbph).2
  have hba : b < a := by
    have h1 : R ^ 2 - a ^ 2 < R ^ 2 - b ^ 2 := by
      have := (Real.sqrt_lt_sqrt_iff (by nlinarith)).mp hlt
      exact this
    nlinarith
  have hsum := sum_eq R a b hR0 ha haR hb0 hba hbph
  have hmax : ∀ x : ℝ, 0 < x → x ≤ a → 1 ≤ ph R (Real.sqrt (R ^ 2 - a ^ 2)) x → x ≤ b := by
    intro x hx hxa h
    rw [hb]
    exact le_sSup_root R a x hR0 hy0 hx hxa h
  have hcube := cube_lb R a b hR ha haR hb0 hba hsum hmax
  exact ⟨hb0, hba, hbph, hcube, ratio_le R a b hR0 ha haR hb0 hba hsum hcube⟩

lemma g_cont (R : ℝ) : Continuous (fun t : ℝ => 2 * Real.sqrt (R ^ 2 - t ^ 2)) := by
  fun_prop

lemma I_le (R p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∫ t in p..q, 2 * Real.sqrt (R ^ 2 - t ^ 2) ≤ 2 * Real.sqrt (R ^ 2 - p ^ 2) * (q - p) := by
  have h := intervalIntegral.integral_mono_on hpq (μ := MeasureTheory.volume) (f := fun t : ℝ => 2 * Real.sqrt (R ^ 2 - t ^ 2))
    (g := fun _ => 2 * Real.sqrt (R ^ 2 - p ^ 2)) ((g_cont R).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (by
      intro t ht
      have : Real.sqrt (R ^ 2 - t ^ 2) ≤ Real.sqrt (R ^ 2 - p ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2])
      linarith)
  rw [intervalIntegral.integral_const] at h
  simp only [smul_eq_mul] at h
  linarith

lemma I_ge (R p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) :
    2 * Real.sqrt (R ^ 2 - q ^ 2) * (q - p) ≤ ∫ t in p..q, 2 * Real.sqrt (R ^ 2 - t ^ 2) := by
  have h := intervalIntegral.integral_mono_on hpq (μ := MeasureTheory.volume)
    (f := fun _ => 2 * Real.sqrt (R ^ 2 - q ^ 2))
    (g := fun t : ℝ => 2 * Real.sqrt (R ^ 2 - t ^ 2))
    (continuous_const.intervalIntegrable _ _) ((g_cont R).intervalIntegrable _ _) (by
      intro t ht
      have : Real.sqrt (R ^ 2 - q ^ 2) ≤ Real.sqrt (R ^ 2 - t ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [ht.1, ht.2])
      linarith)
  rw [intervalIntegral.integral_const] at h
  simp only [smul_eq_mul] at h
  linarith

lemma mid_concave (R p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ R) :
    (Real.sqrt (R ^ 2 - p ^ 2) + Real.sqrt (R ^ 2 - q ^ 2)) / 2 ≤
      Real.sqrt (R ^ 2 - ((p + q) / 2) ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have hP : Real.sqrt (R ^ 2 - p ^ 2) ^ 2 = R ^ 2 - p ^ 2 := Real.sq_sqrt (by nlinarith)
  have hQ : Real.sqrt (R ^ 2 - q ^ 2) ^ 2 = R ^ 2 - q ^ 2 := Real.sq_sqrt (by nlinarith)
  have hP0 : 0 ≤ Real.sqrt (R ^ 2 - p ^ 2) := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Real.sqrt (R ^ 2 - q ^ 2) := Real.sqrt_nonneg _
  have hprod : Real.sqrt (R ^ 2 - p ^ 2) * Real.sqrt (R ^ 2 - q ^ 2) ≤ R ^ 2 - p * q := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ R ^ 2 - p * q := by nlinarith
    have : (R ^ 2 - p * q) ^ 2 < (Real.sqrt (R ^ 2 - p ^ 2) * Real.sqrt (R ^ 2 - q ^ 2)) ^ 2 :=
      pow_lt_pow_left₀ hc h0 two_ne_zero
    rw [mul_pow, hP, hQ] at this
    nlinarith [sq_nonneg (R * (p - q))]
  nlinarith

lemma I_mid (R p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ R) :
    (q - p) * (Real.sqrt (R ^ 2 - p ^ 2) + 3 * Real.sqrt (R ^ 2 - q ^ 2)) / 2 ≤
      ∫ t in p..q, 2 * Real.sqrt (R ^ 2 - t ^ 2) := by
  have hm1 : p ≤ (p + q) / 2 := by linarith
  have hm2 : (p + q) / 2 ≤ q := by linarith
  have h1 := I_ge R p ((p + q) / 2) hp hm1
  have h2 := I_ge R ((p + q) / 2) q (by linarith) hm2
  have hc := mid_concave R p q hp hpq hq
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (f := fun t : ℝ => 2 * Real.sqrt (R ^ 2 - t ^ 2)) (μ := MeasureTheory.volume)
    ((g_cont R).intervalIntegrable p ((p + q) / 2)) ((g_cont R).intervalIntegrable ((p + q) / 2) q)
  rw [← hsplit]
  nlinarith

lemma sqrt_cont : Continuous (fun s : ℝ => Real.sqrt (1 - s ^ 2)) := by
  fun_prop

lemma quarter_disc : ∫ s in (0:ℝ)..1, Real.sqrt (1 - s ^ 2) = Real.pi / 4 := by
  have hfull := integral_sqrt_one_sub_sq
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (f := fun s : ℝ => Real.sqrt (1 - s ^ 2)) (μ := MeasureTheory.volume) (a := -1) (b := 0) (c := 1)
    (sqrt_cont.intervalIntegrable _ _) (sqrt_cont.intervalIntegrable _ _)
  have hneg := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1)
    (fun s : ℝ => Real.sqrt (1 - s ^ 2))
  simp only [neg_sq, neg_zero] at hneg hsplit
  linarith

lemma total_area (R : ℝ) (hR : 0 < R) :
    ∫ t in (0:ℝ)..R, 2 * Real.sqrt (R ^ 2 - t ^ 2) = Real.pi * R ^ 2 / 2 := by
  have h1 : ∀ t : ℝ, 2 * Real.sqrt (R ^ 2 - t ^ 2) = 2 * R * Real.sqrt (1 - (t / R) ^ 2) := by
    intro t
    have : R ^ 2 - t ^ 2 = R ^ 2 * (1 - (t / R) ^ 2) := by field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
    ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  have h2 := intervalIntegral.integral_comp_div (a := (0:ℝ)) (b := R)
    (fun x : ℝ => Real.sqrt (1 - x ^ 2)) hR.ne'
  rw [h2]
  simp only [zero_div, div_self hR.ne', smul_eq_mul]
  rw [quarter_disc]
  ring

lemma step_int (R a b : ℝ) (ha : 0 < a) (haR : a ≤ R) (hb : 0 < b) (hba : b < a) (hR : 0 ≤ R)
    (h : ph R (Real.sqrt (R ^ 2 - a ^ 2)) b = 1) :
    (a + 3 * b) / (4 * b) ≤
        ∫ t in Real.sqrt (R ^ 2 - a ^ 2)..Real.sqrt (R ^ 2 - b ^ 2), 2 * Real.sqrt (R ^ 2 - t ^ 2) ∧
    ∫ t in Real.sqrt (R ^ 2 - a ^ 2)..Real.sqrt (R ^ 2 - b ^ 2), 2 * Real.sqrt (R ^ 2 - t ^ 2) ≤ a / b := by
  have hy0 : 0 ≤ Real.sqrt (R ^ 2 - a ^ 2) := Real.sqrt_nonneg _
  have hlt := (root_le R _ b hR hy0 hb h).2
  have hq2 : Real.sqrt (R ^ 2 - b ^ 2) ^ 2 = R ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hp2 : Real.sqrt (R ^ 2 - a ^ 2) ^ 2 = R ^ 2 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hga : Real.sqrt (R ^ 2 - Real.sqrt (R ^ 2 - a ^ 2) ^ 2) = a := by
    rw [hp2, show R ^ 2 - (R ^ 2 - a ^ 2) = a ^ 2 by ring, Real.sqrt_sq ha.le]
  have hgb : Real.sqrt (R ^ 2 - Real.sqrt (R ^ 2 - b ^ 2) ^ 2) = b := by
    rw [hq2, show R ^ 2 - (R ^ 2 - b ^ 2) = b ^ 2 by ring, Real.sqrt_sq hb.le]
  have hqR : Real.sqrt (R ^ 2 - b ^ 2) ≤ R := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact hR
    · nlinarith
  have hd : 2 * b * (Real.sqrt (R ^ 2 - b ^ 2) - Real.sqrt (R ^ 2 - a ^ 2)) = 1 := h
  have hdiff : Real.sqrt (R ^ 2 - b ^ 2) - Real.sqrt (R ^ 2 - a ^ 2) = 1 / (2 * b) := by
    field_simp
    linarith
  have h1 := I_mid R _ _ hy0 hlt.le hqR
  have h2 := I_le R _ (Real.sqrt (R ^ 2 - b ^ 2)) hy0 hlt.le
  rw [hga, hgb] at h1
  rw [hga] at h2
  constructor
  · calc (a + 3 * b) / (4 * b)
        = (Real.sqrt (R ^ 2 - b ^ 2) - Real.sqrt (R ^ 2 - a ^ 2)) * (a + 3 * b) / 2 := by
          rw [hdiff]; field_simp; ring
      _ ≤ _ := h1
  · calc _ ≤ _ := h2
      _ = a / b := by rw [hdiff]; field_simp

lemma cap_bounds (R x : ℝ) (hR : 3 ≤ R) (hx : 0 < x) (hxR : x ≤ R) :
    0 ≤ ∫ t in Real.sqrt (R ^ 2 - x ^ 2)..R, 2 * Real.sqrt (R ^ 2 - t ^ 2) ∧
    ∫ t in Real.sqrt (R ^ 2 - x ^ 2)..R, 2 * Real.sqrt (R ^ 2 - t ^ 2) ≤ 2 * x ^ 3 / R := by
  have hR0 : 0 < R := by linarith
  have hy0 : 0 ≤ Real.sqrt (R ^ 2 - x ^ 2) := Real.sqrt_nonneg _
  have hy2 : Real.sqrt (R ^ 2 - x ^ 2) ^ 2 = R ^ 2 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hyR : Real.sqrt (R ^ 2 - x ^ 2) ≤ R := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact hR0.le
    · nlinarith
  constructor
  · apply intervalIntegral.integral_nonneg hyR
    intro t _
    positivity
  · have h2 := I_le R _ R hy0 hyR
    have hg : Real.sqrt (R ^ 2 - Real.sqrt (R ^ 2 - x ^ 2) ^ 2) = x := by
      rw [hy2, show R ^ 2 - (R ^ 2 - x ^ 2) = x ^ 2 by ring, Real.sqrt_sq hx.le]
    rw [hg] at h2
    have h3 : (R - Real.sqrt (R ^ 2 - x ^ 2)) * R ≤ x ^ 2 := by nlinarith
    rw [le_div_iff₀ hR0]
    nlinarith

lemma term_lb (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 + (Real.log a - Real.log b) / 4 ≤ (a + 3 * b) / (4 * b) := by
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h2 : (a + 3 * b) / (4 * b) = 1 + (a / b - 1) / 4 := by field_simp; ring
  rw [h2]
  linarith

lemma term_upper (a b : ℝ) (hb : 0 < b) (hba : b < a) (hab : a ≤ 24 * b) :
    a / b ≤ 1 + 24 * (Real.log a - Real.log b) := by
  have ha : 0 < a := by linarith
  have h1 : 1 - (a / b)⁻¹ ≤ Real.log (a / b) := Real.one_sub_inv_le_log_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h1
  have h3 : a / b ≤ 24 := by rw [div_le_iff₀ hb]; linarith
  have h4 : 1 < a / b := by rw [lt_div_iff₀ hb]; linarith
  have h5 : (a / b - 1) / 24 ≤ 1 - (a / b)⁻¹ := by
    have : 1 - (a / b)⁻¹ = (a / b - 1) / (a / b) := by field_simp
    rw [this]
    apply div_le_div_of_nonneg_left (by linarith) (by linarith) h3
  linarith

def Ex (R : ℝ) (j : ℕ) : Prop :=
  ∃ x : ℝ, 0 < x ∧
    2 * x * (Real.sqrt (R ^ 2 - x ^ 2) - Real.sqrt (R ^ 2 - xs (R ^ 2) j ^ 2)) = 1

lemma xs_zero (R : ℝ) (hR : 0 ≤ R) : xs (R ^ 2) 0 = R := by
  simp [xs, Real.sqrt_sq hR]

lemma xs_succ (R : ℝ) (k : ℕ) : xs (R ^ 2) (k + 1) =
    sSup {x : ℝ | 0 < x ∧ ph R (Real.sqrt (R ^ 2 - xs (R ^ 2) k ^ 2)) x = 1} := by
  simp only [xs, ph]

lemma seq_stage (R : ℝ) (hR : 3 ≤ R) (k : ℕ) (hk0 : 0 < xs (R ^ 2) k) (hkR : xs (R ^ 2) k ≤ R)
    (hE : Ex R k) :
    0 < xs (R ^ 2) (k + 1) ∧ xs (R ^ 2) (k + 1) < xs (R ^ 2) k ∧
      ph R (Real.sqrt (R ^ 2 - xs (R ^ 2) k ^ 2)) (xs (R ^ 2) (k + 1)) = 1 ∧
      R ≤ 512 * xs (R ^ 2) (k + 1) ^ 3 ∧ xs (R ^ 2) k ≤ 24 * xs (R ^ 2) (k + 1) :=
  stage R _ _ hR hk0 hkR hE (xs_succ R k)

lemma seq_pos (R : ℝ) (hR : 3 ≤ R) :
    ∀ k : ℕ, (∀ j < k, Ex R j) → 0 < xs (R ^ 2) k ∧ xs (R ^ 2) k ≤ R := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [xs_zero R (by linarith)]
    exact ⟨by linarith, le_refl _⟩
  | succ k ih =>
    intro hD
    have h1 := ih (fun j hj => hD j (by omega))
    have h2 := seq_stage R hR k h1.1 h1.2 (hD k (by omega))
    exact ⟨h2.1, by linarith [h2.2.1]⟩

lemma y_lin (R : ℝ) (hR : 3 ≤ R) :
    ∀ k : ℕ, (∀ j < k, Ex R j) → (k : ℝ) ≤ 2 * R * Real.sqrt (R ^ 2 - xs (R ^ 2) k ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.cast_zero]
    have := Real.sqrt_nonneg (R ^ 2 - xs (R ^ 2) 0 ^ 2)
    nlinarith
  | succ k ih =>
    intro hD
    have h0 := ih (fun j hj => hD j (by omega))
    have h1 := seq_pos R hR k (fun j hj => hD j (by omega))
    have h2 := seq_stage R hR k h1.1 h1.2 (hD k (by omega))
    have hph : 2 * xs (R ^ 2) (k + 1) * (Real.sqrt (R ^ 2 - xs (R ^ 2) (k + 1) ^ 2) -
        Real.sqrt (R ^ 2 - xs (R ^ 2) k ^ 2)) = 1 := h2.2.2.1
    have hb := h2.1
    have hbR : xs (R ^ 2) (k + 1) ≤ R := by linarith [h2.2.1]
    have hpos : 0 < Real.sqrt (R ^ 2 - xs (R ^ 2) (k + 1) ^ 2) -
        Real.sqrt (R ^ 2 - xs (R ^ 2) k ^ 2) := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ 2 * xs (R ^ 2) (k + 1)) hneg]
    have : 1 ≤ 2 * R * (Real.sqrt (R ^ 2 - xs (R ^ 2) (k + 1) ^ 2) -
        Real.sqrt (R ^ 2 - xs (R ^ 2) k ^ 2)) := by
      nlinarith
    push_cast
    nlinarith

lemma D_bdd (R : ℝ) (hR : 3 ≤ R) (k : ℕ) (hD : ∀ j < k, Ex R j) : (k : ℝ) ≤ 2 * R ^ 2 := by
  have h0 := y_lin R hR k hD
  have h1 := seq_pos R hR k hD
  have hyR : Real.sqrt (R ^ 2 - xs (R ^ 2) k ^ 2) ≤ R := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith
  nlinarith

lemma packed_spec (R : ℝ) (hR : 3 ≤ R) :
    (∀ j < packed (R ^ 2), Ex R j) ∧ ¬ Ex R (packed (R ^ 2)) := by
  have hbdd : BddAbove {k : ℕ | ∀ j < k, Ex R j} := by
    refine ⟨⌈2 * R ^ 2⌉₊, fun k hk => ?_⟩
    have := D_bdd R hR k hk
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hne : ({k : ℕ | ∀ j < k, Ex R j}).Nonempty := ⟨0, fun j hj => absurd hj (by omega)⟩
  have hmem : packed (R ^ 2) ∈ {k : ℕ | ∀ j < k, Ex R j} := Nat.sSup_mem hne hbdd
  refine ⟨hmem, fun hE => ?_⟩
  have hmem2 : packed (R ^ 2) + 1 ∈ {k : ℕ | ∀ j < k, Ex R j} := by
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact hmem j h
    · rw [h]; exact hE
  have := le_csSup hbdd hmem2
  have h2 : packed (R ^ 2) = sSup {k : ℕ | ∀ j < k, Ex R j} := rfl
  omega

lemma main_bound (R : ℝ) (hR : 3 ≤ R) :
    (1 / 4) * (Real.log R - Real.log (xs (R ^ 2) (packed (R ^ 2)))) ≤
        Real.pi * R ^ 2 / 2 - (packed (R ^ 2) : ℝ) ∧
    Real.pi * R ^ 2 / 2 - (packed (R ^ 2) : ℝ) ≤
        24 * (Real.log R - Real.log (xs (R ^ 2) (packed (R ^ 2)))) + 16 / 3 ∧
    R ≤ 512 * xs (R ^ 2) (packed (R ^ 2)) ^ 3 ∧ 3 * xs (R ^ 2) (packed (R ^ 2)) ^ 3 < 8 * R := by
  have hR0 : 0 < R := by linarith
  obtain ⟨hD, hnE⟩ := packed_spec R hR
  generalize hN : packed (R ^ 2) = N at hD hnE ⊢
  have hpos : ∀ j ≤ N, 0 < xs (R ^ 2) j ∧ xs (R ^ 2) j ≤ R := fun j hj =>
    seq_pos R hR j (fun i hi => hD i (by omega))
  have hst : ∀ j < N, 0 < xs (R ^ 2) (j + 1) ∧ xs (R ^ 2) (j + 1) < xs (R ^ 2) j ∧
      ph R (Real.sqrt (R ^ 2 - xs (R ^ 2) j ^ 2)) (xs (R ^ 2) (j + 1)) = 1 ∧
      R ≤ 512 * xs (R ^ 2) (j + 1) ^ 3 ∧ xs (R ^ 2) j ≤ 24 * xs (R ^ 2) (j + 1) := fun j hj =>
    seq_stage R hR j (hpos j hj.le).1 (hpos j hj.le).2 (hD j hj)
  have hxN := hpos N le_rfl
  have hterm : 3 * xs (R ^ 2) N ^ 3 < 8 * R :=
    term_ub R _ hR0 hxN.1 hxN.2 (fun h => hnE h)
  have hcube : R ≤ 512 * xs (R ^ 2) N ^ 3 := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      rw [xs_zero R hR0.le]
      nlinarith
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      exact (hst m (by omega)).2.2.2.1
  refine ⟨?_, ?_, hcube, hterm⟩
  all_goals
    have hY0 : Real.sqrt (R ^ 2 - xs (R ^ 2) 0 ^ 2) = 0 := by
      rw [xs_zero R hR0.le]; simp
    have hsum1 := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t : ℝ => 2 * Real.sqrt (R ^ 2 - t ^ 2)) (μ := MeasureTheory.volume) (n := N)
      (a := fun j => Real.sqrt (R ^ 2 - xs (R ^ 2) j ^ 2))
      (fun k _ => (g_cont R).intervalIntegrable _ _)
    have hsum2 := intervalIntegral.integral_add_adjacent_intervals
      (f := fun t : ℝ => 2 * Real.sqrt (R ^ 2 - t ^ 2)) (μ := MeasureTheory.volume)
      (a := Real.sqrt (R ^ 2 - xs (R ^ 2) 0 ^ 2)) (b := Real.sqrt (R ^ 2 - xs (R ^ 2) N ^ 2)) (c := R)
      ((g_cont R).intervalIntegrable _ _) ((g_cont R).intervalIntegrable _ _)
    simp only [hY0] at hsum1 hsum2
    have htot := total_area R hR0
    have hcap := cap_bounds R _ hR hxN.1 hxN.2
    have hlog : ∑ j ∈ Finset.range N, (Real.log (xs (R ^ 2) j) - Real.log (xs (R ^ 2) (j + 1))) =
        Real.log R - Real.log (xs (R ^ 2) N) := by
      rw [Finset.sum_range_sub' (fun j => Real.log (xs (R ^ 2) j)) N, xs_zero R hR0.le]
    have hcount : ∑ j ∈ Finset.range N, (1 : ℝ) = N := by simp
  · have hlow : ∑ j ∈ Finset.range N, (1 + (Real.log (xs (R ^ 2) j) - Real.log (xs (R ^ 2) (j + 1))) / 4) ≤
        ∑ j ∈ Finset.range N, ∫ t in Real.sqrt (R ^ 2 - xs (R ^ 2) j ^ 2)..Real.sqrt (R ^ 2 - xs (R ^ 2) (j + 1) ^ 2),
          2 * Real.sqrt (R ^ 2 - t ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have h1 := hst j hj'
      have h2 := hpos j hj'.le
      refine le_trans (term_lb _ _ h2.1 h1.1) ?_
      exact (step_int R _ _ h2.1 h2.2 h1.1 h1.2.1 hR0.le h1.2.2.1).1
    rw [Finset.sum_add_distrib, ← Finset.sum_div, hlog, hcount] at hlow
    have hcap0 := hcap.1
    nlinarith
  · have hup : ∑ j ∈ Finset.range N, ∫ t in Real.sqrt (R ^ 2 - xs (R ^ 2) j ^ 2)..Real.sqrt (R ^ 2 - xs (R ^ 2) (j + 1) ^ 2),
          2 * Real.sqrt (R ^ 2 - t ^ 2) ≤
        ∑ j ∈ Finset.range N, (1 + 24 * (Real.log (xs (R ^ 2) j) - Real.log (xs (R ^ 2) (j + 1)))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have h1 := hst j hj'
      have h2 := hpos j hj'.le
      refine le_trans (step_int R _ _ h2.1 h2.2 h1.1 h1.2.1 hR0.le h1.2.2.1).2 ?_
      exact term_upper _ _ h1.1 h1.2.1 h1.2.2.2.2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hlog, hcount] at hup
    have hc2 : 2 * xs (R ^ 2) N ^ 3 / R ≤ 16 / 3 := by
      rw [div_le_iff₀ hR0]; nlinarith
    have hcap1 := hcap.2
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_447970.main := by
  refine ⟨1 / 24, 100, by norm_num, by norm_num, 64, fun n hn => ?_⟩
  have hn' : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hn0 : (0 : ℝ) < n := by linarith
  have hnat : (n : ℝ) ≠ 0 := hn0.ne'
  have hpine : Real.pi ≠ 0 := hpi0.ne'
  have hc : 9 ≤ 2 * (n : ℝ) / Real.pi := by
    rw [le_div_iff₀ hpi0]; nlinarith
  set R := Real.sqrt (2 * (n : ℝ) / Real.pi) with hRdef
  have hRsq : R ^ 2 = 2 * (n : ℝ) / Real.pi := Real.sq_sqrt (by linarith)
  have hR3 : 3 ≤ R := by
    rw [hRdef]; apply Real.le_sqrt_of_sq_le; linarith
  have hR0 : 0 < R := by linarith
  have hnR : Real.pi * R ^ 2 / 2 = n := by
    rw [hRsq]; field_simp
  obtain ⟨hlo, hup, hcube, hterm⟩ := main_bound R hR3
  rw [← hRsq]
  rw [hnR] at hlo hup
  set x := xs (R ^ 2) (packed (R ^ 2)) with hx
  have hxpos : 0 < x := by
    have := seq_pos R hR3 (packed (R ^ 2)) (fun j hj => (packed_spec R hR3).1 j hj)
    exact this.1
  have hl1 : Real.log R ≤ Real.log 512 + 3 * Real.log x := by
    have := Real.log_le_log hR0 hcube
    rwa [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
  have hl2 : Real.log 3 + 3 * Real.log x ≤ Real.log 8 + Real.log R := by
    have := Real.log_le_log (by positivity) hterm.le
    rwa [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) hR0.ne',
      Real.log_pow] at this
  have h512 : Real.log 512 = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; norm_num
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have hlR : Real.log R = (Real.log 2 + Real.log n - Real.log Real.pi) / 2 := by
    rw [hRdef, Real.log_sqrt (by linarith), Real.log_div (mul_ne_zero two_ne_zero hnat) hpine,
      Real.log_mul (by norm_num) hn0.ne']
  have hlpi_hi : Real.log Real.pi ≤ 2 * Real.log 2 := by
    have := Real.log_le_log hpi0 hpi4
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
  have hlpi_lo : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith)
  have hl3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hln : Real.log 64 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hl2pos : 0.69 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  constructor
  · nlinarith
  · nlinarith
