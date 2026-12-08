import OMAStatements.S_mo_140702

open OMA.S_mo_140702

open MeasureTheory

lemma beta_aux (m : ℕ) : ∀ k : ℕ, ∫ t in (0:ℝ)..1, t ^ k * (1 - t) ^ m =
    ((k.factorial : ℝ) * m.factorial) / ((k + m + 1).factorial : ℝ) := by
  induction m with
  | zero =>
    intro k
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one]
    have h1 : ((k + 0 + 1).factorial : ℝ) = (k + 1) * k.factorial := by
      rw [add_zero, Nat.factorial_succ]; push_cast; ring
    rw [h1]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    simp
  | succ m ih =>
    intro k
    have e : ∀ t : ℝ, t ^ k * (1 - t) ^ (m + 1) = t ^ k * (1 - t) ^ m - t ^ (k + 1) * (1 - t) ^ m := by
      intro t; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), ih k, ih (k + 1)]
    have h1 : ((k + 1 + m + 1).factorial : ℝ) = (k + m + 2) * (k + m + 1).factorial := by
      rw [show k + 1 + m + 1 = (k + m + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    have h2 : ((k + (m + 1) + 1).factorial : ℝ) = (k + m + 2) * (k + m + 1).factorial := by
      rw [show k + (m + 1) + 1 = (k + m + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    rw [h1, h2, Nat.factorial_succ k, Nat.factorial_succ m]
    have : ((k + m + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

lemma coin_true {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : coin t {true} = ENNReal.ofReal t := by
  unfold coin
  rw [Set.projIcc_of_mem _ ht]
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton _)
    (by simp) (by simp)]
  simp only [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal]
  congr 1
  apply NNReal.eq
  simp [max_eq_left ht.1]
  rfl

lemma coin_false {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : coin t {false} = ENNReal.ofReal (1 - t) := by
  unfold coin
  rw [Set.projIcc_of_mem _ ht]
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton _)
    (by simp) (by simp)]
  simp only [unitInterval.toNNReal, ENNReal.ofReal, Real.toNNReal, unitInterval.symm]
  congr 1
  apply NNReal.eq
  simp [max_eq_left (sub_nonneg.mpr ht.2)]
  rfl

lemma digits_true_iff (p : ℕ → ℕ) (i : ℕ) : digits p i = true ↔ ∃ k, p k = i + 1 := by
  classical
  simp [digits]

lemma p_ge_one {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) (k : ℕ) : 1 ≤ p k :=
  le_trans h0 (hp.monotone (Nat.zero_le k))

lemma p_ge_succ {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) (k : ℕ) : k + 1 ≤ p k := by
  induction k with
  | zero => exact h0
  | succ k ih => exact lt_of_le_of_lt ih (hp (Nat.lt_succ_self k))

lemma count_ones {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) (k : ℕ) :
    ((Finset.range (p k - 1)).filter (fun i => digits p i = true)).card = k := by
  have : (Finset.range (p k - 1)).filter (fun i => digits p i = true) =
      (Finset.range k).image (fun j => p j - 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, digits_true_iff]
    constructor
    · rintro ⟨hi, j, hj⟩
      refine ⟨j, ?_, by omega⟩
      have h1 := p_ge_one hp h0 k
      exact hp.lt_iff_lt.mp (by omega)
    · rintro ⟨j, hj, rfl⟩
      have h1 := p_ge_one hp h0 j
      have h2 : p j < p k := hp hj
      exact ⟨by omega, j, by omega⟩
  rw [this, Finset.card_image_of_injOn, Finset.card_range]
  intro a _ b _ hab
  have h1 := p_ge_one hp h0 a
  have h2 := p_ge_one hp h0 b
  have hab' : p a - 1 = p b - 1 := hab
  exact hp.injective (by omega)

def cyl (p : ℕ → ℕ) (n : ℕ) : Set (ℕ → Bool) :=
  Set.pi ((Finset.range (n + 1) : Finset ℕ) : Set ℕ) (fun i => if i < n then {digits p i} else {false})

lemma cyl_measure {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    Measure.infinitePi (fun _ : ℕ => coin t) (cyl p (p k - 1)) =
      ENNReal.ofReal (t ^ k * (1 - t) ^ (p k - k)) := by
  have hk := p_ge_succ hp h0 k
  unfold cyl
  have hpi := Measure.infinitePi_pi (X := fun _ : ℕ => Bool) (μ := fun _ : ℕ => coin t)
    (s := Finset.range (p k - 1 + 1))
    (t := fun i => if i < p k - 1 then {digits p i} else {false})
    (fun i _ => by split_ifs <;> exact MeasurableSet.singleton _)
  rw [hpi]
  rw [Finset.prod_range_succ]
  rw [Finset.prod_congr rfl (fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]),
    if_neg (lt_irrefl _), coin_false ht]
  have e : ∀ i, coin t {digits p i} =
      if digits p i = true then ENNReal.ofReal t else ENNReal.ofReal (1 - t) := by
    intro i
    cases h : digits p i
    · simpa using coin_false ht
    · simpa using coin_true ht
  rw [Finset.prod_congr rfl (fun i _ => e i), Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    count_ones hp h0 k]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.range (p k - 1))
    (fun i => digits p i = true)
  rw [count_ones hp h0 k, Finset.card_range] at hc
  have : (Finset.filter (fun i => ¬digits p i = true) (Finset.range (p k - 1))).card = p k - 1 - k := by
    omega
  rw [this, ENNReal.ofReal_mul (pow_nonneg ht.1 _), ENNReal.ofReal_pow ht.1,
    ENNReal.ofReal_pow (sub_nonneg.mpr ht.2), mul_assoc, ← pow_succ]
  congr 3
  omega

lemma mem_cyl {p : ℕ → ℕ} {n : ℕ} {ω : ℕ → Bool} :
    ω ∈ cyl p n ↔ (∀ i < n, ω i = digits p i) ∧ ω n = false := by
  unfold cyl
  simp only [Set.mem_pi, Finset.coe_range, Set.mem_Iio]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h i (by omega)
      simpa [hi] using this
    · have := h n (by omega)
      simpa using this
  · rintro ⟨h1, h2⟩ i hi
    by_cases hin : i < n
    · simpa [hin] using h1 i hin
    · have : i = n := by omega
      subst this
      simpa using h2

lemma lexBelow_eq {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) :
    lexBelow (digits p) = ⋃ k, cyl p (p k - 1) := by
  ext ω
  simp only [lexBelow, Set.mem_ofPred_eq, Set.mem_iUnion, mem_cyl]
  constructor
  · rintro ⟨n, h1, h2, h3⟩
    obtain ⟨k, hk⟩ := (digits_true_iff p n).mp h3
    refine ⟨k, ?_, ?_⟩
    · intro i hi
      exact h1 i (by omega)
    · have : p k - 1 = n := by omega
      rw [this]; exact h2
  · rintro ⟨k, h1, h2⟩
    have h3 := p_ge_one hp h0 k
    refine ⟨p k - 1, h1, h2, ?_⟩
    rw [digits_true_iff]
    exact ⟨k, by omega⟩

lemma cyl_measurable (p : ℕ → ℕ) (n : ℕ) : MeasurableSet (cyl p n) := by
  unfold cyl
  exact MeasurableSet.pi (Finset.countable_toSet _)
    (fun i _ => by split_ifs <;> exact MeasurableSet.singleton _)

lemma cyl_disjoint {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) :
    Pairwise (Function.onFun Disjoint fun k => cyl p (p k - 1)) := by
  intro a b hab
  wlog h : a < b generalizing a b
  · exact (this hab.symm (lt_of_le_of_ne (not_lt.mp h) hab.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  rw [mem_cyl] at h1 h2
  have ha := p_ge_one hp h0 a
  have hlt : p a < p b := hp h
  have e1 := h1.2
  have e2 := h2.1 (p a - 1) (by omega)
  have e3 : digits p (p a - 1) = true := by
    rw [digits_true_iff]; exact ⟨a, by omega⟩
  rw [e1, e3] at e2
  exact Bool.false_ne_true e2

lemma lex_measure {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Measure.infinitePi (fun _ : ℕ => coin t) (lexBelow (digits p)) =
      ∑' k, ENNReal.ofReal (t ^ k * (1 - t) ^ (p k - k)) := by
  rw [lexBelow_eq hp h0, measure_iUnion (cyl_disjoint hp h0) (fun k => cyl_measurable p _)]
  exact tsum_congr (fun k => cyl_measure hp h0 ht k)

lemma term_eq {p : ℕ → ℕ} (hp : StrictMono p) (h0 : 0 < p 0) (k : ℕ) :
    ∫ t in (0:ℝ)..1, t ^ k * (1 - t) ^ (p k - k) =
      1 / (((p k : ℝ) + 1) * ((p k).choose k : ℝ)) := by
  have hk : k ≤ p k := by have := p_ge_succ hp h0 k; omega
  rw [beta_aux]
  have e : k + (p k - k) + 1 = p k + 1 := by omega
  rw [e, Nat.factorial_succ]
  have hc := Nat.choose_mul_factorial_mul_factorial hk
  have hc' : ((p k).choose k : ℝ) * k.factorial * (p k - k).factorial = (p k).factorial := by
    exact_mod_cast hc
  push_cast
  rw [← hc']
  have h1 : ((p k).choose k : ℝ) ≠ 0 := by
    have := Nat.choose_pos hk
    positivity
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((p k - k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_140702.main := by
  intro p hp h0
  have hfin : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ∑' k, ENNReal.ofReal (t ^ k * (1 - t) ^ (p k - k)) ≠ ⊤ := by
    intro t ht
    rw [← lex_measure hp h0 ht]
    have : IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => coin t)) := inferInstance
    exact measure_ne_top _ _
  have step1 : (∫ t in (0:ℝ)..1,
      ((Measure.infinitePi (fun _ : ℕ => coin t)) (lexBelow (digits p))).toReal) =
      ∫ t in (0:ℝ)..1, (∑' k, ENNReal.ofReal (t ^ k * (1 - t) ^ (p k - k))).toReal := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only
    rw [lex_measure hp h0 ht]
  rw [step1, intervalIntegral.integral_of_le zero_le_one,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
      ((Measurable.ennreal_toReal (Measurable.tsum (fun k =>
        (by fun_prop : Measurable (fun t : ℝ => t ^ k * (1 - t) ^ (p k - k))).ennreal_ofReal))).aestronglyMeasurable)]
  have step2 : (∫⁻ t in Set.Ioc (0:ℝ) 1,
      ENNReal.ofReal (∑' k, ENNReal.ofReal (t ^ k * (1 - t) ^ (p k - k))).toReal) =
      ∑' k, ENNReal.ofReal (1 / (((p k : ℝ) + 1) * ((p k).choose k : ℝ))) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun t =>
      ∑' k, ENNReal.ofReal (t ^ k * (1 - t) ^ (p k - k)))
      (fun t ht => ENNReal.ofReal_toReal (hfin t ⟨ht.1.le, ht.2⟩))]
    rw [lintegral_tsum (fun k =>
      (by fun_prop : Measurable (fun t : ℝ => t ^ k * (1 - t) ^ (p k - k))).ennreal_ofReal.aemeasurable)]
    refine tsum_congr (fun k => ?_)
    rw [← term_eq hp h0 k, intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal]
    · exact (Continuous.integrableOn_Ioc (by fun_prop))
    · refine Filter.eventually_of_mem (self_mem_ae_restrict measurableSet_Ioc) (fun t ht => ?_)
      exact mul_nonneg (pow_nonneg ht.1.le _) (pow_nonneg (sub_nonneg.mpr ht.2) _)
  rw [step2, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  refine tsum_congr (fun k => ?_)
  rw [ENNReal.toReal_ofReal]
  positivity
