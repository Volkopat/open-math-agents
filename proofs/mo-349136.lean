import OMAStatements.S_mo_349136

open OMA.S_mo_349136
open MeasureTheory ProbabilityTheory

lemma abs_le_one_of_prob {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Set X) :
    |(P A).toReal - (Q A).toReal| ≤ 1 := by
  have h1 : (P A).toReal ≤ 1 := by
    have := prob_le_one (μ := P) (s := A)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have h2 : (Q A).toReal ≤ 1 := by
    have := prob_le_one (μ := Q) (s := A)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have h3 : 0 ≤ (P A).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (Q A).toReal := ENNReal.toReal_nonneg
  rw [abs_le]; constructor <;> linarith

lemma bddAbove_tv {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    BddAbove (Set.range fun A : {A : Set X // MeasurableSet A} =>
      |(P A.1).toReal - (Q A.1).toReal|) :=
  ⟨1, by rintro _ ⟨A, rfl⟩; exact abs_le_one_of_prob P Q A.1⟩

lemma le_tv {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {A : Set X} (hA : MeasurableSet A) :
    |(P A).toReal - (Q A).toReal| ≤ tv P Q :=
  le_ciSup (f := fun A : {A : Set X // MeasurableSet A} =>
      |(P A.1).toReal - (Q A.1).toReal|) (bddAbove_tv P Q) ⟨A, hA⟩

lemma tv_le {X : Type*} [MeasurableSpace X] (P Q : Measure X) {c : ℝ}
    (h : ∀ A : Set X, MeasurableSet A → |(P A).toReal - (Q A).toReal| ≤ c) : tv P Q ≤ c :=
  ciSup_le (fun A => h A.1 A.2)

lemma tv_le_one {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : tv P Q ≤ 1 :=
  tv_le P Q (fun A _ => abs_le_one_of_prob P Q A)

lemma bddAbove_dob {X : Type*} [MeasurableSpace X] (K : Kernel X X) [IsMarkovKernel K] :
    BddAbove (Set.range fun p : X × X => tv (K p.1) (K p.2)) :=
  ⟨1, by rintro _ ⟨p, rfl⟩; exact tv_le_one _ _⟩

lemma tv_le_dob {X : Type*} [MeasurableSpace X] (K : Kernel X X) [IsMarkovKernel K] (x y : X) :
    tv (K x) (K y) ≤ dobrushin K :=
  le_ciSup (f := fun p : X × X => tv (K p.1) (K p.2)) (bddAbove_dob K) (x, y)

lemma dob_le {X : Type*} [MeasurableSpace X] [Nonempty X] (K : Kernel X X) {c : ℝ}
    (h : ∀ x y, tv (K x) (K y) ≤ c) : dobrushin K ≤ c :=
  ciSup_le (fun p => h p.1 p.2)

/-- The kernel `x ↦ (1-δ) δ_x + δ δ_0`. -/
noncomputable def sKer {E : Type*} [Zero E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (δ : ℝ) : Kernel E E where
  toFun x := ENNReal.ofReal (1 - δ) • Measure.dirac x + ENNReal.ofReal δ • Measure.dirac (0 : E)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact ((measurable_one.indicator hs).const_mul _).add measurable_const

lemma sKer_apply {E : Type*} [Zero E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (δ : ℝ) (x : E) {s : Set E} (hs : MeasurableSet s) :
    sKer δ x s = ENNReal.ofReal (1 - δ) * s.indicator 1 x
      + ENNReal.ofReal δ * s.indicator 1 (0 : E) := by
  show (ENNReal.ofReal (1 - δ) • Measure.dirac x + ENNReal.ofReal δ • Measure.dirac (0 : E)) s = _
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]

lemma sKer_markov {E : Type*} [Zero E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) : IsMarkovKernel (sKer (E := E) δ) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [sKer_apply δ x MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) h0]
  simp

lemma sKer_real {E : Type*} [Zero E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (x : E) {s : Set E} (hs : MeasurableSet s) :
    (sKer δ x s).toReal = (1 - δ) * (s.indicator (1 : E → ℝ) x)
      + δ * (s.indicator (1 : E → ℝ) (0 : E)) := by
  rw [sKer_apply δ x hs]
  have e1 : ∀ z : E, (s.indicator (1 : E → ENNReal) z).toReal = s.indicator (1 : E → ℝ) z := by
    intro z
    by_cases hz : z ∈ s <;> simp [hz]
  rw [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_mul, e1, e1,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0]
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    by_cases hz : x ∈ s <;> simp [hz]
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    by_cases hz : (0 : E) ∈ s <;> simp [hz]

lemma sKer_tv_le {E : Type*} [Zero E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) (x y : E) : tv (sKer δ x) (sKer δ y) ≤ 1 - δ := by
  have := sKer_markov (E := E) h0 h1
  refine tv_le _ _ (fun A hA => ?_)
  rw [sKer_real h0 h1 x hA, sKer_real h0 h1 y hA]
  have e : (1 - δ) * A.indicator (1 : E → ℝ) x + δ * A.indicator (1 : E → ℝ) 0
      - ((1 - δ) * A.indicator (1 : E → ℝ) y + δ * A.indicator (1 : E → ℝ) 0)
      = (1 - δ) * (A.indicator (1 : E → ℝ) x - A.indicator (1 : E → ℝ) y) := by ring
  rw [e, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ)]
  have hb : |A.indicator (1 : E → ℝ) x - A.indicator (1 : E → ℝ) y| ≤ 1 := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [hx, hy]
  nlinarith

lemma sKer_cond {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {δ : ℝ} (ε : ℝ) (hε : 0 ≤ ε) (x : E) :
    sKer δ x {y | ε < dist y x} ≤ ENNReal.ofReal δ := by
  have hs : MeasurableSet {y : E | ε < dist y x} :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet
  rw [sKer_apply δ x hs]
  have hx : x ∉ {y : E | ε < dist y x} := by simpa using hε
  rw [Set.indicator_of_notMem hx, mul_zero, zero_add]
  calc ENNReal.ofReal δ * Set.indicator {y : E | ε < dist y x} 1 (0 : E)
      ≤ ENNReal.ofReal δ * 1 := by
        gcongr
        by_cases hz : (0 : E) ∈ {y : E | ε < dist y x} <;> simp [hz]
    _ = ENNReal.ofReal δ := mul_one _

lemma sKer_dob {E : Type*} [NormedAddCommGroup E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) : dobrushin (sKer (E := E) δ) = 1 - δ := by
  have := sKer_markov (E := E) h0 h1
  apply le_antisymm
  · exact dob_le _ (fun x y => sKer_tv_le h0 h1 x y)
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hA : MeasurableSet ({0} : Set E) := measurableSet_singleton _
    have key := le_tv (sKer δ 0) (sKer δ v) hA
    rw [sKer_real h0 h1 0 hA, sKer_real h0 h1 v hA] at key
    have hv' : v ∉ ({0} : Set E) := by simpa using hv
    rw [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem hv'] at key
    simp only [Pi.one_apply] at key
    have : |(1 - δ) * 1 + δ * 1 - ((1 - δ) * 0 + δ * 1)| = 1 - δ := by
      rw [show (1 - δ) * 1 + δ * 1 - ((1 - δ) * 0 + δ * 1) = 1 - δ by ring]
      exact abs_of_nonneg (by linarith)
    rw [this] at key
    exact key.trans (tv_le_dob _ _ _)

lemma ball_mass {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure E) [IsProbabilityMeasure P] {ε δ : ℝ} (x : E)
    (h : P {y | ε < dist y x} ≤ ENNReal.ofReal δ) (h0 : 0 ≤ δ) :
    1 - δ ≤ (P (Metric.closedBall x ε)).toReal := by
  have e : {y : E | ε < dist y x} = (Metric.closedBall x ε)ᶜ := by
    ext y; simp [Metric.mem_closedBall]
  rw [e, prob_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet] at h
  have h2 : (1 - P (Metric.closedBall x ε)).toReal ≤ δ :=
    ENNReal.toReal_le_of_le_ofReal h0 h
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top] at h2
  simp at h2
  linarith

lemma dob_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {ε δ : ℝ} (hε : 0 < ε) (h0 : 0 ≤ δ)
    (K : Kernel E E) [IsMarkovKernel K]
    (hK : ∀ x : E, K x {y | ε < dist y x} ≤ ENNReal.ofReal δ) (N : ℕ) (hN : 0 < N) :
    1 - δ - δ / N ≤ dobrushin K := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set w : E := (3 * ε / ‖v‖) • v with hw
  have hwn : ‖w‖ = 3 * ε := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  let x : ℕ → E := fun j => (j : ℝ) • w
  have hxd : ∀ i j : ℕ, i ≠ j → 2 * ε < dist (x i) (x j) := by
    intro i j hij
    have : dist (x i) (x j) = |(i : ℝ) - j| * (3 * ε) := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, hwn, Real.norm_eq_abs]
    rw [this]
    have h1 : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases lt_or_gt_of_ne hij with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  let B : ℕ → Set E := fun j => Metric.closedBall (x j) ε
  have hBm : ∀ j, MeasurableSet (B j) := fun j => Metric.isClosed_closedBall.measurableSet
  have hBd : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have h1 : dist y (x i) ≤ ε := hy1
    have h2 : dist y (x j) ≤ ε := hy2
    have := hxd i j hij
    have := dist_triangle_left (x i) (x j) y
    linarith
  -- mass of `K (x 0)` on the other balls
  let s : Finset ℕ := Finset.Icc 1 N
  have hs : s.Nonempty := ⟨1, by simp [s]; omega⟩
  have hsum : ∑ j ∈ s, K (x 0) (B j) ≤ ENNReal.ofReal δ := by
    rw [← measure_biUnion_finset (s := s) (f := B) (fun i hi j hj hij => hBd i j hij)
      (fun j _ => hBm j)]
    refine (measure_mono ?_).trans (hK (x 0))
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨j, hj, hyj⟩ := hy
    have hj1 : j ≠ 0 := by simp [s] at hj; omega
    have h2 : dist y (x j) ≤ ε := hyj
    have h3 := hxd j 0 hj1
    have := dist_triangle (x j) y (x 0)
    rw [dist_comm (x j) y] at this
    show ε < dist y (x 0)
    linarith
  have hsumR : ∑ j ∈ s, (K (x 0) (B j)).toReal ≤ δ := by
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top _ _)]
    exact ENNReal.toReal_le_of_le_ofReal h0 hsum
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : (s.card : ℝ) = N := by simp [s]
  obtain ⟨j, hj, hjle⟩ := Finset.exists_le_of_sum_le (s := s) hs
    (f := fun j => (K (x 0) (B j)).toReal) (g := fun _ => δ / N)
    (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp; exact hsumR)
  have hj1 : j ≠ 0 := by simp [s] at hj; omega
  have hbig := ball_mass (K (x j)) (x j) (hK (x j)) h0
  have key := le_tv (K (x j)) (K (x 0)) (hBm j)
  have key2 : 1 - δ - δ / N ≤ |(K (x j) (B j)).toReal - (K (x 0) (B j)).toReal| := by
    refine le_trans ?_ (le_abs_self _)
    have : (K (x j) (B j)).toReal ≥ 1 - δ := hbig
    linarith
  exact key2.trans (key.trans (tv_le_dob K _ _))

theorem OMA.solution : type_of% @OMA.S_mo_349136.main := by
  intro E _ _ _ _ _ ε δ hε h0 h1
  refine ⟨⟨sKer δ, sKer_markov h0 h1, sKer_cond ε hε.le, (sKer_dob h0 h1).symm⟩, ?_⟩
  rintro r ⟨K, hKm, hK, rfl⟩
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  obtain ⟨N, hN⟩ := exists_nat_gt (δ / η)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have := dob_lower hε h0 K hK N hNpos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have : δ / N ≤ η := by
    rw [div_le_iff₀ hNr]
    rw [div_lt_iff₀ hη] at hN
    linarith
  linarith
