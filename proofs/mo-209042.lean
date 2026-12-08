import OMAStatements.S_mo_209042

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

lemma lint_exp_gauss {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (l : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * X ω)) ∂P = ENNReal.ofReal (Real.exp (v * l ^ 2 / 2)) := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (l * X ω)) ∂P
      = ∫⁻ x, ENNReal.ofReal (Real.exp (l * x)) ∂(gaussianReal 0 v) :=
    hX.lintegral_comp (f := fun x => ENNReal.ofReal (Real.exp (l * x))) (by fun_prop)
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal l)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  congr 1
  have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) l
  simpa [mgf, mul_comm] using this

lemma lint_exp_ge_one {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (l : ℝ) :
    1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (l * X ω)) ∂P := by
  rw [lint_exp_gauss hX l]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.one_le_exp
  positivity

lemma law_div_sqrt {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (n : ℕ) (hn : 1 ≤ n) (S : Set ℝ) (hS : MeasurableSet S) :
    P {ω | B (n : ℝ≥0) ω / Real.sqrt (n : ℝ) ∈ S} = gaussianReal 0 1 S := by
  have h1 : HasLaw (fun x : ℝ => x / Real.sqrt (n : ℝ)) (gaussianReal 0 1)
      (gaussianReal 0 (n : ℝ≥0)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_div_const]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : (n : ℝ≥0) / NNReal.mk (Real.sqrt (n : ℝ) ^ 2) (sq_nonneg _) = 1 := by
      apply NNReal.eq
      simp [Real.sq_sqrt hn'.le, hn'.ne']
    rw [zero_div, this]
  have h2 := h1.comp (hB.hasLaw_eval (n : ℝ≥0))
  have := h2.measure_eq (p := fun x => x ∈ S) hS
  simpa [Function.comp_def] using this

lemma indep_past {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (k N : ℕ) (hk : k ≤ N) :
    IndepFun (fun ω (j : Fin (k + 1)) => B ((j : ℕ) : ℝ≥0) ω)
      (fun ω => B (N : ℝ≥0) ω - B (k : ℝ≥0) ω) P := by
  have h := (hB.indepFun_shift (k : ℝ≥0)).symm
  have hρ : Measurable (fun (x : Set.Iic (k : ℝ≥0) → ℝ) (j : Fin (k + 1)) =>
      x ⟨((j : ℕ) : ℝ≥0), by
        have : (j : ℕ) ≤ k := Nat.lt_succ_iff.1 j.2
        exact Set.mem_Iic.2 (by exact_mod_cast this)⟩) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  have h2 := h.comp hρ (measurable_pi_apply ((N : ℝ≥0) - (k : ℝ≥0)))
  have e : (k : ℝ≥0) + ((N : ℝ≥0) - (k : ℝ≥0)) = (N : ℝ≥0) :=
    add_tsub_cancel_of_le (by exact_mod_cast hk)
  simpa [Function.comp_def, e] using h2

noncomputable def evd (k j : ℕ) (x : Fin (k + 1) → ℝ) : ℝ :=
  if h : j < k + 1 then x ⟨j, h⟩ else 0

lemma measurable_evd (k j : ℕ) : Measurable (evd k j) := by
  by_cases h : j < k + 1
  · have : evd k j = fun x => x ⟨j, h⟩ := by
      funext x; simp [evd, h]
    rw [this]
    exact measurable_pi_apply _
  · have : evd k j = fun _ => 0 := by
      funext x; simp [evd, h]
    rw [this]
    exact measurable_const

lemma evd_eq {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {k j : ℕ} (hj : j ≤ k) (ω : Ω) :
    evd k j (fun t : Fin (k + 1) => B ((t : ℕ) : ℝ≥0) ω) = B (j : ℝ≥0) ω := by
  have h : j < k + 1 := Nat.lt_succ_of_le hj
  simp [evd, h]

def Sset (k : ℕ) (c : ℝ) : Set (Fin (k + 1) → ℝ) :=
  {x | (∀ j, j < k → evd k j x < c) ∧ c ≤ evd k k x}

lemma measurableSet_Sset (k : ℕ) (c : ℝ) : MeasurableSet (Sset k c) := by
  have h1 : MeasurableSet {x : Fin (k + 1) → ℝ | ∀ j, j < k → evd k j x < c} := by
    have : {x : Fin (k + 1) → ℝ | ∀ j, j < k → evd k j x < c}
        = ⋂ j : ℕ, ⋂ (_ : j < k), {x | evd k j x < c} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_evd k j) measurable_const
  exact h1.inter (measurableSet_le measurable_const (measurable_evd k k))

noncomputable def Phi (k : ℕ) (c l : ℝ) (x : Fin (k + 1) → ℝ) : ℝ≥0∞ :=
  (Sset k c).indicator (fun x => ENNReal.ofReal (Real.exp (l * evd k k x))) x

lemma measurable_Phi (k : ℕ) (c l : ℝ) : Measurable (Phi k c l) := by
  unfold Phi
  refine Measurable.indicator ?_ (measurableSet_Sset k c)
  exact (Real.measurable_exp.comp (measurable_const.mul (measurable_evd k k))).ennreal_ofReal

def Aset {Ω : Type} (B : ℝ≥0 → Ω → ℝ) (k : ℕ) (c : ℝ) : Set Ω :=
  {ω | (fun t : Fin (k + 1) => B ((t : ℕ) : ℝ≥0) ω) ∈ Sset k c}

lemma mem_Aset {Ω : Type} {B : ℝ≥0 → Ω → ℝ} {k : ℕ} {c : ℝ} {ω : Ω} :
    ω ∈ Aset B k c ↔ (∀ j, j < k → B (j : ℝ≥0) ω < c) ∧ c ≤ B (k : ℝ≥0) ω := by
  simp only [Aset, Sset, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · have := evd_eq (B := B) (ω := ω) hj.le
      rw [← this]; exact h1 j hj
    · have := evd_eq (B := B) (ω := ω) (le_refl k)
      rw [← this]; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [evd_eq hj.le]; exact h1 j hj
    · rw [evd_eq (le_refl k)]; exact h2

lemma term_bound {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) {k N : ℕ} (hk : k ≤ N) (c l : ℝ) (hl : 0 ≤ l) :
    ENNReal.ofReal (Real.exp (l * c)) * P (Aset B k c) ≤
      ∫⁻ ω, (Aset B k c).indicator (fun ω => ENNReal.ofReal (Real.exp (l * B (N : ℝ≥0) ω))) ω ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hXae : AEMeasurable (fun ω (t : Fin (k + 1)) => B ((t : ℕ) : ℝ≥0) ω) P :=
    aemeasurable_pi_lambda _ (fun t => hB.aemeasurable _)
  have hDae : AEMeasurable (fun ω => B (N : ℝ≥0) ω - B (k : ℝ≥0) ω) P :=
    (hB.aemeasurable _).sub (hB.aemeasurable _)
  have hψ : Measurable (fun d : ℝ => ENNReal.ofReal (Real.exp (l * d))) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  have hind := (indep_past hB k N hk).comp (measurable_Phi k c l) hψ
  have hAnull : NullMeasurableSet (Aset B k c) P :=
    hXae.nullMeasurable (measurableSet_Sset k c)
  have hpt : ∀ ω, (Aset B k c).indicator
      (fun ω => ENNReal.ofReal (Real.exp (l * B (N : ℝ≥0) ω))) ω =
      (Phi k c l ∘ (fun ω (t : Fin (k + 1)) => B ((t : ℕ) : ℝ≥0) ω)) ω *
        ((fun d : ℝ => ENNReal.ofReal (Real.exp (l * d))) ∘
          (fun ω => B (N : ℝ≥0) ω - B (k : ℝ≥0) ω)) ω := by
    intro ω
    by_cases hω : ω ∈ Aset B k c
    · rw [Set.indicator_of_mem hω]
      have hω' : (fun t : Fin (k + 1) => B ((t : ℕ) : ℝ≥0) ω) ∈ Sset k c := hω
      simp only [Function.comp_apply, Phi, Set.indicator_of_mem hω']
      rw [evd_eq (le_refl k), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    · rw [Set.indicator_of_notMem hω]
      have hω' : (fun t : Fin (k + 1) => B ((t : ℕ) : ℝ≥0) ω) ∉ Sset k c := hω
      simp [Phi, Set.indicator_of_notMem hω']
  have hmul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    ((measurable_Phi k c l).comp_aemeasurable hXae) (hψ.comp_aemeasurable hDae) hind
  have hlaw := hB.hasLaw_sub (N : ℝ≥0) (k : ℝ≥0)
  have h1 : 1 ≤ ∫⁻ ω, ((fun d : ℝ => ENNReal.ofReal (Real.exp (l * d))) ∘
      (fun ω => B (N : ℝ≥0) ω - B (k : ℝ≥0) ω)) ω ∂P :=
    lint_exp_ge_one (X := fun ω => B (N : ℝ≥0) ω - B (k : ℝ≥0) ω) hlaw l
  have h2 : ENNReal.ofReal (Real.exp (l * c)) * P (Aset B k c) ≤
      ∫⁻ ω, (Phi k c l ∘ (fun ω (t : Fin (k + 1)) => B ((t : ℕ) : ℝ≥0) ω)) ω ∂P := by
    have h3 : ∀ ω, (Aset B k c).indicator (fun _ => ENNReal.ofReal (Real.exp (l * c))) ω ≤
        (Phi k c l ∘ (fun ω (t : Fin (k + 1)) => B ((t : ℕ) : ℝ≥0) ω)) ω := by
      intro ω
      by_cases hω : ω ∈ Aset B k c
      · have hω' : (fun t : Fin (k + 1) => B ((t : ℕ) : ℝ≥0) ω) ∈ Sset k c := hω
        rw [Set.indicator_of_mem hω]
        simp only [Function.comp_apply, Phi, Set.indicator_of_mem hω']
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.2
        rw [evd_eq (le_refl k)]
        exact mul_le_mul_of_nonneg_left (mem_Aset.1 hω).2 hl
      · rw [Set.indicator_of_notMem hω]; exact bot_le
    calc ENNReal.ofReal (Real.exp (l * c)) * P (Aset B k c)
        = ∫⁻ ω, (Aset B k c).indicator (fun _ => ENNReal.ofReal (Real.exp (l * c))) ω ∂P := by
          rw [lintegral_indicator_const₀ hAnull]
      _ ≤ _ := lintegral_mono h3
  calc ENNReal.ofReal (Real.exp (l * c)) * P (Aset B k c)
      ≤ ∫⁻ ω, (Phi k c l ∘ (fun ω (t : Fin (k + 1)) => B ((t : ℕ) : ℝ≥0) ω)) ω ∂P := h2
    _ = (∫⁻ ω, (Phi k c l ∘ (fun ω (t : Fin (k + 1)) => B ((t : ℕ) : ℝ≥0) ω)) ω ∂P) * 1 := (mul_one _).symm
    _ ≤ (∫⁻ ω, (Phi k c l ∘ (fun ω (t : Fin (k + 1)) => B ((t : ℕ) : ℝ≥0) ω)) ω ∂P) *
        ∫⁻ ω, ((fun d : ℝ => ENNReal.ofReal (Real.exp (l * d))) ∘
          (fun ω => B (N : ℝ≥0) ω - B (k : ℝ≥0) ω)) ω ∂P := by gcongr
    _ = _ := by
      rw [← hmul]
      exact (lintegral_congr fun ω => (hpt ω).symm)

lemma maxineq {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (N : ℕ) (c l : ℝ) (hl : 0 ≤ l) :
    ENNReal.ofReal (Real.exp (l * c)) *
        P {ω | ∃ k ∈ Finset.range (N + 1), c ≤ B (k : ℝ≥0) ω} ≤
      ENNReal.ofReal (Real.exp ((N : ℝ) * l ^ 2 / 2)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (l * B (N : ℝ≥0) ω)) with hg
  have hgae : AEMeasurable g P := by
    have := hB.aemeasurable (N : ℝ≥0)
    exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).ennreal_ofReal.comp_aemeasurable
      this
  have hnull : ∀ k : ℕ, NullMeasurableSet (Aset B k c) P := by
    intro k
    have hXae : AEMeasurable (fun ω (t : Fin (k + 1)) => B ((t : ℕ) : ℝ≥0) ω) P :=
      aemeasurable_pi_lambda _ (fun t => hB.aemeasurable _)
    exact hXae.nullMeasurable (measurableSet_Sset k c)
  have hsub : {ω | ∃ k ∈ Finset.range (N + 1), c ≤ B (k : ℝ≥0) ω} ⊆
      ⋃ k ∈ Finset.range (N + 1), Aset B k c := by
    intro ω hω
    obtain ⟨k, hk, hck⟩ := hω
    have hex : ∃ m : ℕ, c ≤ B (m : ℝ≥0) ω := ⟨k, hck⟩
    classical
    have hmin := Nat.find_min' hex hck
    have hle : Nat.find hex ≤ N := le_trans hmin (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    simp only [Set.mem_iUnion]
    refine ⟨Nat.find hex, Finset.mem_range.2 (Nat.lt_succ_of_le hle), ?_⟩
    rw [mem_Aset]
    exact ⟨fun j hj => not_le.1 (Nat.find_min hex hj), Nat.find_spec hex⟩
  have hdisj : ∀ ω, (∑ k ∈ Finset.range (N + 1),
      (Aset B k c).indicator g ω) ≤ g ω := by
    intro ω
    by_cases hex : ∃ k ∈ Finset.range (N + 1), ω ∈ Aset B k c
    · obtain ⟨k0, hk0, hω0⟩ := hex
      rw [Finset.sum_eq_single_of_mem k0 hk0]
      · rw [Set.indicator_of_mem hω0]
      · intro k _ hne
        apply Set.indicator_of_notMem
        intro hωk
        rcases lt_or_gt_of_ne hne with h | h
        · have h1 := (mem_Aset.1 hω0).1 k h
          have h2 := (mem_Aset.1 hωk).2
          exact absurd h2 (not_le.2 h1)
        · have h1 := (mem_Aset.1 hωk).1 k0 h
          have h2 := (mem_Aset.1 hω0).2
          exact absurd h2 (not_le.2 h1)
    · push Not at hex
      rw [Finset.sum_eq_zero]
      · exact bot_le
      · intro k hk
        rw [Set.indicator_of_notMem (hex k hk)]
  calc ENNReal.ofReal (Real.exp (l * c)) *
        P {ω | ∃ k ∈ Finset.range (N + 1), c ≤ B (k : ℝ≥0) ω}
      ≤ ENNReal.ofReal (Real.exp (l * c)) * ∑ k ∈ Finset.range (N + 1), P (Aset B k c) := by
        gcongr
        exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ = ∑ k ∈ Finset.range (N + 1), ENNReal.ofReal (Real.exp (l * c)) * P (Aset B k c) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (N + 1), ∫⁻ ω, (Aset B k c).indicator g ω ∂P := by
        apply Finset.sum_le_sum
        intro k hk
        exact term_bound hB (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) c l hl
    _ = ∫⁻ ω, ∑ k ∈ Finset.range (N + 1), (Aset B k c).indicator g ω ∂P := by
        rw [lintegral_finsetSum']
        intro k _
        exact hgae.indicator₀ (hnull k)
    _ ≤ ∫⁻ ω, g ω ∂P := lintegral_mono hdisj
    _ = ENNReal.ofReal (Real.exp ((N : ℝ) * l ^ 2 / 2)) := by
        have := lint_exp_gauss (hB.hasLaw_eval (N : ℝ≥0)) l
        simpa [hg] using this

theorem OMA.solution : type_of% @OMA.S_mo_209042.main := by
  intro a ha Ω mΩ P B hB n hn
  have hpre : IsPreBrownianReal B P := hB.toIsPreBrownianReal
  have := hpre.isGaussianProcess.isProbabilityMeasure
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  constructor
  · rw [← law_div_sqrt hpre n hn (Set.Ioi a) measurableSet_Ioi]
    apply measure_mono
    intro ω hω
    exact ⟨n, Finset.mem_Icc.2 ⟨le_refl n, by omega⟩, hω⟩
  · set E := {ω | ∃ k ∈ Finset.Icc n (2 * n), a < B (k : ℝ≥0) ω / Real.sqrt (k : ℝ)} with hE
    set c : ℝ := a * Real.sqrt (n : ℝ) with hc
    set l : ℝ := a / (2 * Real.sqrt (n : ℝ)) with hl
    have hl0 : 0 ≤ l := by positivity
    have hsub : E ⊆ {ω | ∃ k ∈ Finset.range (2 * n + 1), c ≤ B (k : ℝ≥0) ω} := by
      rintro ω ⟨k, hk, hωk⟩
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.1 hk
      refine ⟨k, Finset.mem_range.2 (by omega), ?_⟩
      have hkpos : (0 : ℝ) < Real.sqrt (k : ℝ) :=
        Real.sqrt_pos.2 (by exact_mod_cast (lt_of_lt_of_le hn hk1))
      have h1 : a * Real.sqrt (k : ℝ) < B (k : ℝ≥0) ω := by
        rw [lt_div_iff₀ hkpos] at hωk
        linarith
      have h2 : Real.sqrt (n : ℝ) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hk1)
      have h3 : a * Real.sqrt (n : ℝ) ≤ a * Real.sqrt (k : ℝ) :=
        mul_le_mul_of_nonneg_left h2 ha.le
      exact (h3.trans h1.le)
    have hmax := maxineq hpre (2 * n) c l hl0
    have e1 : l * c = a ^ 2 / 2 := by
      rw [hl, hc]; field_simp
    have e2 : ((2 * n : ℕ) : ℝ) * l ^ 2 / 2 = a ^ 2 / 4 := by
      rw [hl]
      push_cast
      field_simp
      rw [hsq]
      ring
    rw [e1, e2] at hmax
    set G := {ω | ∃ k ∈ Finset.range (2 * n + 1), c ≤ B (k : ℝ≥0) ω} with hG
    have hPG : P E ≤ P G := measure_mono hsub
    refine hPG.trans ?_
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hmax
    rw [← ofReal_measureReal]
    rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hmax
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 < Real.exp (a ^ 2 / 2) := Real.exp_pos _
    have e3 : Real.exp (-(a ^ 2) / 4) * Real.exp (a ^ 2 / 2) = Real.exp (a ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← e3, mul_comm] at hmax
    exact le_of_mul_le_mul_right hmax hpos
