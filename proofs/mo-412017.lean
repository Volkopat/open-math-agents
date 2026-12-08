import OMAStatements.S_mo_412017

open OMA.S_mo_412017

open Real in
lemma cos_sq_series (φ : ℝ) (h0 : 0 ≤ φ) (h2 : φ ≤ 2 * π) :
    HasSum (fun n : ℕ => Real.cos ((n:ℝ) * φ) / (n:ℝ) ^ 2)
      (π ^ 2 / 6 - π * φ / 2 + φ ^ 2 / 4) := by
  have hπpos := Real.pi_pos
  have h1 := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero
    (x := φ / (2 * π)) ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hb : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (φ / (2 * π))
      = (φ / (2 * π)) ^ 2 - φ / (2 * π) + 6⁻¹ := by
    have := bernoulliFun_two (φ / (2 * π))
    unfold bernoulliFun at this
    simpa using this
  rw [hb] at h1
  convert h1 using 1
  · funext n
    have : 2 * π * (n:ℝ) * (φ / (2 * π)) = (n:ℝ) * φ := by field_simp
    rw [this]
    ring
  · field_simp
    norm_num [Nat.factorial]
    ring

open Real in
lemma odd_cos_series (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    HasSum (fun m : ℕ => Real.cos ((2 * (m:ℝ) + 1) * θ) / (2 * (m:ℝ) + 1) ^ 2)
      (π * (π - 2 * θ) / 8) := by
  have hπpos := Real.pi_pos
  have hA := cos_sq_series θ h0 (by linarith)
  have hB := cos_sq_series (2 * θ) (by linarith) (by linarith)
  have hev : HasSum (fun m : ℕ => Real.cos (((2 * m : ℕ) : ℝ) * θ) / ((2 * m : ℕ) : ℝ) ^ 2)
      ((π ^ 2 / 6 - π * (2 * θ) / 2 + (2 * θ) ^ 2 / 4) / 4) := by
    have := hB.div_const 4
    have e : (fun m : ℕ => Real.cos (((2 * m : ℕ) : ℝ) * θ) / ((2 * m : ℕ) : ℝ) ^ 2)
        = fun i : ℕ => Real.cos ((i:ℝ) * (2 * θ)) / (i:ℝ) ^ 2 / 4 := by
      funext m
      push_cast
      by_cases hm : (m : ℝ) = 0
      · simp [hm]
      · have : 2 * (m:ℝ) * θ = (m:ℝ) * (2 * θ) := by ring
        rw [this]
        field_simp
        ring
    rw [e]
    exact this
  have hodd : Summable (fun m : ℕ => Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2) :=
    hA.summable.comp_injective (i := fun m : ℕ => 2 * m + 1) (by intro a b h; simpa using h)
  have hsum := HasSum.even_add_odd (f := fun n : ℕ => Real.cos ((n:ℝ) * θ) / (n:ℝ) ^ 2) hev hodd.hasSum
  have heq := hsum.unique hA
  have : HasSum (fun m : ℕ => Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2)
      (π * (π - 2 * θ) / 8) := by
    have h3 : ∑' m : ℕ, Real.cos (((2 * m + 1 : ℕ) : ℝ) * θ) / ((2 * m + 1 : ℕ) : ℝ) ^ 2
        = π * (π - 2 * θ) / 8 := by linarith [heq]
    rw [← h3]
    exact hodd.hasSum
  simpa using this

open Real in
lemma dist_hasSum (x y : ℝ) (hx : x ∈ Set.Icc 0 (2 * π)) (hy : y ∈ Set.Icc 0 (2 * π)) :
    HasSum (fun m : ℕ => Real.cos ((2 * (m:ℝ) + 1) * (x - y)) / (2 * (m:ℝ) + 1) ^ 2)
      (π * (π - 2 * min |x - y| (2 * π - |x - y|)) / 8) := by
  have hu0 : 0 ≤ |x - y| := abs_nonneg _
  have hu1 : |x - y| ≤ 2 * π := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have key : ∀ m : ℕ, Real.cos ((2 * (m:ℝ) + 1) * (x - y))
      = Real.cos ((2 * (m:ℝ) + 1) * min |x - y| (2 * π - |x - y|)) := by
    intro m
    have h1 : Real.cos ((2 * (m:ℝ) + 1) * (x - y)) = Real.cos ((2 * (m:ℝ) + 1) * |x - y|) := by
      rcases abs_cases (x - y) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]
      · rw [h, mul_neg, Real.cos_neg]
    rw [h1]
    rcases min_choice |x - y| (2 * π - |x - y|) with h | h
    · rw [h]
    · rw [h]
      have : (2 * (m:ℝ) + 1) * (2 * π - |x - y|)
          = ((2 * m + 1 : ℕ) : ℝ) * (2 * π) - (2 * (m:ℝ) + 1) * |x - y| := by
        push_cast; ring
      rw [this, Real.cos_nat_mul_two_pi_sub]
  have hθ0 : 0 ≤ min |x - y| (2 * π - |x - y|) := le_min hu0 (by linarith)
  have hθ1 : min |x - y| (2 * π - |x - y|) ≤ π := by
    by_cases h : |x - y| ≤ π
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have := odd_cos_series _ hθ0 hθ1
  simp only [key]
  exact this

lemma summable_odd_sq (M : ℝ) : Summable (fun m : ℕ => M / (2 * (m:ℝ) + 1) ^ 2) := by
  have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
    (i := fun m : ℕ => 2 * m + 1) (by intro a b h; simpa using h)
  have h2 := h.mul_left M
  refine h2.congr (fun m => ?_)
  simp [div_eq_mul_inv]

open Real in
lemma swap_int (g : ℕ → ℝ → ℝ) (hc : ∀ m, Continuous (g m)) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ m t, |g m t| ≤ M / (2 * (m:ℝ) + 1) ^ 2) :
    HasSum (fun m => ∫ t in (0:ℝ)..2 * π, g m t) (∫ t in (0:ℝ)..2 * π, ∑' m, g m t) := by
  have hs : Summable (fun m : ℕ => ‖(⟨g m, hc m⟩ : C(ℝ, ℝ)).restrict
      (⟨Set.uIcc 0 (2 * π), isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖) := by
    refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) (summable_odd_sq M)
    refine (ContinuousMap.norm_le _ (by positivity)).2 (fun x => ?_)
    simpa using hb m x
  exact intervalIntegral.hasSum_intervalIntegral_of_summable_norm
    (f := fun m => (⟨g m, hc m⟩ : C(ℝ, ℝ))) hs

lemma cont_tsum_odd (g : ℕ → ℝ → ℝ) (hc : ∀ m, Continuous (g m)) (M : ℝ)
    (hb : ∀ m t, |g m t| ≤ M / (2 * (m:ℝ) + 1) ^ 2) :
    Continuous (fun t => ∑' m, g m t) :=
  continuous_tsum hc (summable_odd_sq M) (fun m t => by simpa using hb m t)

open Real in
lemma sin_integral_zero (a : ℝ) (k : ℕ) :
    ∫ y in (0:ℝ)..2 * π, Real.exp (a * Real.cos y) * Real.sin ((k:ℝ) * y) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun y => Real.exp (a * Real.cos y) * Real.sin ((k:ℝ) * y)) (a := 0) (b := 2 * π) (2 * π)
  have e : ∀ y : ℝ, Real.exp (a * Real.cos (2 * π - y)) * Real.sin ((k:ℝ) * (2 * π - y))
      = -(Real.exp (a * Real.cos y) * Real.sin ((k:ℝ) * y)) := by
    intro y
    have : (k:ℝ) * (2 * π - y) = (k:ℝ) * (2 * π) - (k:ℝ) * y := by ring
    rw [this, Real.sin_nat_mul_two_pi_sub, Real.cos_two_pi_sub]
    ring
  simp only [e, intervalIntegral.integral_neg, sub_self, sub_zero] at h
  linarith

open Real in
lemma inner_cos (a : ℝ) (k : ℕ) (x : ℝ) :
    ∫ y in (0:ℝ)..2 * π, Real.cos ((k:ℝ) * (x - y)) * Real.exp (a * Real.cos y)
      = Real.cos ((k:ℝ) * x) * ∫ y in (0:ℝ)..2 * π, Real.exp (a * Real.cos y) * Real.cos ((k:ℝ) * y) := by
  have e : ∀ y : ℝ, Real.cos ((k:ℝ) * (x - y)) * Real.exp (a * Real.cos y)
      = Real.cos ((k:ℝ) * x) * (Real.exp (a * Real.cos y) * Real.cos ((k:ℝ) * y))
        + Real.sin ((k:ℝ) * x) * (Real.exp (a * Real.cos y) * Real.sin ((k:ℝ) * y)) := by
    intro y
    rw [mul_sub, Real.cos_sub]
    ring
  simp only [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, sin_integral_zero]
  · ring
  · exact (by fun_prop : Continuous fun y : ℝ => Real.cos ((k:ℝ) * x) * (Real.exp (a * Real.cos y) * Real.cos ((k:ℝ) * y))).intervalIntegrable _ _
  · exact (by fun_prop : Continuous fun y : ℝ => Real.sin ((k:ℝ) * x) * (Real.exp (a * Real.cos y) * Real.sin ((k:ℝ) * y))).intervalIntegrable _ _

lemma w_le (a y : ℝ) : Real.exp (a * Real.cos y) ≤ Real.exp |a| := by
  apply Real.exp_le_exp.2
  calc a * Real.cos y ≤ |a * Real.cos y| := le_abs_self _
    _ = |a| * |Real.cos y| := abs_mul _ _
    _ ≤ |a| * 1 := by gcongr; exact Real.abs_cos_le_one y
    _ = |a| := mul_one _

open Real in
lemma ck_bound (a k : ℝ) :
    |∫ y in (0:ℝ)..2 * π, Real.exp (a * Real.cos y) * Real.cos (k * y)| ≤ 2 * π * Real.exp |a| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (f := fun y => Real.exp (a * Real.cos y) * Real.cos (k * y)) (C := Real.exp |a|) (by
      intro y _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (a * Real.cos y) * |Real.cos (k * y)| ≤ Real.exp |a| * 1 := 
            mul_le_mul (w_le a y) (Real.abs_cos_le_one _) (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp |a| := mul_one _)
  rw [Real.norm_eq_abs] at this
  have h2 : |2 * π - 0| = 2 * π := by rw [sub_zero]; exact abs_of_pos (by positivity)
  rw [h2] at this
  linarith

open Real in
noncomputable def ck (a k : ℝ) : ℝ := ∫ y in (0:ℝ)..2 * π, Real.exp (a * Real.cos y) * Real.cos (k * y)

open Real in
lemma inner_eval (a x : ℝ) (hx : x ∈ Set.Icc 0 (2 * π)) :
    ∫ y in (0:ℝ)..2 * π, min |x - y| (2 * π - |x - y|)
        * (Real.exp (a * Real.cos x) * Real.exp (a * Real.cos y))
      = Real.exp (a * Real.cos x) * (π / 2 * (∫ y in (0:ℝ)..2 * π, Real.exp (a * Real.cos y))
        - 4 / π * ∑' m : ℕ, Real.cos ((2 * (m:ℝ) + 1) * x) * ck a (2 * (m:ℝ) + 1)
            / (2 * (m:ℝ) + 1) ^ 2) := by
  have hπ := Real.pi_pos
  set g : ℕ → ℝ → ℝ := fun m y =>
    Real.cos ((2 * (m:ℝ) + 1) * (x - y)) / (2 * (m:ℝ) + 1) ^ 2 * Real.exp (a * Real.cos y) with hgdef
  have hgc : ∀ m, Continuous (g m) := fun m => by simp only [hgdef]; fun_prop
  have hgb : ∀ m t, |g m t| ≤ Real.exp |a| / (2 * (m:ℝ) + 1) ^ 2 := by
    intro m t
    simp only [hgdef]
    rw [abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < (2 * (m:ℝ) + 1) ^ 2), div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc |Real.cos ((2 * (m:ℝ) + 1) * (x - t))| * Real.exp (a * Real.cos t)
        ≤ 1 * Real.exp |a| :=
          mul_le_mul (Real.abs_cos_le_one _) (w_le a t) (Real.exp_pos _).le zero_le_one
      _ = Real.exp |a| := one_mul _
  have hS := swap_int g hgc _ (Real.exp_pos |a|).le hgb
  have hT := cont_tsum_odd g hgc _ hgb
  have hgm : ∀ m : ℕ, ∫ y in (0:ℝ)..2 * π, g m y
      = Real.cos ((2 * (m:ℝ) + 1) * x) * ck a (2 * (m:ℝ) + 1) / (2 * (m:ℝ) + 1) ^ 2 := by
    intro m
    have e : ∀ y, g m y = (Real.cos (((2 * m + 1 : ℕ) : ℝ) * (x - y)) * Real.exp (a * Real.cos y))
        / (2 * (m:ℝ) + 1) ^ 2 := by
      intro y; simp only [hgdef]; push_cast; ring
    simp only [e]
    rw [intervalIntegral.integral_div, inner_cos a (2 * m + 1) x]
    push_cast
    unfold ck
    ring
  have hpt : ∀ y ∈ Set.uIcc (0:ℝ) (2 * π),
      min |x - y| (2 * π - |x - y|) * (Real.exp (a * Real.cos x) * Real.exp (a * Real.cos y))
      = Real.exp (a * Real.cos x) * (π / 2 * Real.exp (a * Real.cos y) - 4 / π * ∑' m, g m y) := by
    intro y hy
    rw [Set.uIcc_of_le (by positivity)] at hy
    have h := (dist_hasSum x y hx hy).tsum_eq
    have e : ∑' m, g m y = (∑' m : ℕ, Real.cos ((2 * (m:ℝ) + 1) * (x - y)) / (2 * (m:ℝ) + 1) ^ 2)
        * Real.exp (a * Real.cos y) := by
      simp only [hgdef]; exact tsum_mul_right
    rw [e, h]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← hS.tsum_eq, tsum_congr hgm]
  · exact (by fun_prop : Continuous fun y : ℝ => π / 2 * Real.exp (a * Real.cos y)).intervalIntegrable _ _
  · exact (hT.const_smul (4 / π)).intervalIntegrable _ _

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_412017.main := by
  intro a
  have hπ := Real.pi_pos
  set G : ℕ → ℝ → ℝ := fun m x =>
    Real.exp (a * Real.cos x) * (Real.cos ((2 * (m:ℝ) + 1) * x) * ck a (2 * (m:ℝ) + 1)
      / (2 * (m:ℝ) + 1) ^ 2) with hGdef
  have hGc : ∀ m, Continuous (G m) := fun m => by simp only [hGdef]; fun_prop
  have hGb : ∀ m t, |G m t| ≤ (Real.exp |a| * (2 * π * Real.exp |a|)) / (2 * (m:ℝ) + 1) ^ 2 := by
    intro m t
    simp only [hGdef]
    have hk : (0:ℝ) < (2 * (m:ℝ) + 1) ^ 2 := by positivity
    rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_mul, abs_of_pos hk, mul_div_assoc,
      mul_div_assoc]
    · have h1 : |Real.cos ((2 * (m:ℝ) + 1) * t)| * |ck a (2 * (m:ℝ) + 1)|
          ≤ 1 * (2 * π * Real.exp |a|) :=
        mul_le_mul (Real.abs_cos_le_one _) (ck_bound a _) (abs_nonneg _) zero_le_one
      have h2 : |Real.cos ((2 * (m:ℝ) + 1) * t)| * |ck a (2 * (m:ℝ) + 1)| / (2 * (m:ℝ) + 1) ^ 2
          ≤ (2 * π * Real.exp |a|) / (2 * (m:ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) hk.le
      rw [mul_div_assoc] at h2
      exact mul_le_mul (w_le a t) h2 (by positivity) (Real.exp_pos _).le
  have hS := swap_int G hGc _ (by positivity) hGb
  have hT := cont_tsum_odd G hGc _ hGb
  have hGm : ∀ m : ℕ, ∫ x in (0:ℝ)..2 * π, G m x
      = (ck a (2 * (m:ℝ) + 1)) ^ 2 / (2 * (m:ℝ) + 1) ^ 2 := by
    intro m
    have e : ∀ x, G m x = (Real.exp (a * Real.cos x) * Real.cos ((2 * (m:ℝ) + 1) * x))
        * (ck a (2 * (m:ℝ) + 1) / (2 * (m:ℝ) + 1) ^ 2) := by
      intro x; simp only [hGdef]; ring
    simp only [e]
    rw [intervalIntegral.integral_mul_const]
    unfold ck
    ring
  have hfun : ∀ x : ℝ, Real.exp (a * Real.cos x) * (π / 2 * (∫ y in (0:ℝ)..2 * π, Real.exp (a * Real.cos y))
        - 4 / π * ∑' m : ℕ, Real.cos ((2 * (m:ℝ) + 1) * x) * ck a (2 * (m:ℝ) + 1)
            / (2 * (m:ℝ) + 1) ^ 2)
      = π / 2 * (∫ y in (0:ℝ)..2 * π, Real.exp (a * Real.cos y)) * Real.exp (a * Real.cos x)
        - 4 / π * ∑' m, G m x := by
    intro x
    have : ∑' m, G m x = Real.exp (a * Real.cos x) * ∑' m : ℕ, Real.cos ((2 * (m:ℝ) + 1) * x)
        * ck a (2 * (m:ℝ) + 1) / (2 * (m:ℝ) + 1) ^ 2 := by
      simp only [hGdef]; exact tsum_mul_left
    rw [this]
    ring
  rw [intervalIntegral.integral_congr (fun x hx => inner_eval a x
    (by rwa [Set.uIcc_of_le (by positivity)] at hx))]
  simp only [hfun]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← hS.tsum_eq, tsum_congr hGm]
  · unfold ck
    ring
  · exact (by fun_prop : Continuous fun x : ℝ => π / 2 * (∫ y in (0:ℝ)..2 * π, Real.exp (a * Real.cos y))
      * Real.exp (a * Real.cos x)).intervalIntegrable _ _
  · exact (hT.const_smul (4 / π)).intervalIntegrable _ _
