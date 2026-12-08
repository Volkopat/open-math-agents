import OMAStatements.S_mo_472380

open OMA.S_mo_472380 MeasureTheory ProbabilityTheory

noncomputable def zbar {Ω : Type} {M : ℕ} (zs : Fin M → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ j, zs j ω) / M

noncomputable def Vv {Ω : Type} {M : ℕ} (zs : Fin M → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ j, (zs j ω - zbar zs ω) ^ 2) / ((M : ℝ) - 1)

lemma gm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (h : HasLaw X (gaussianReal 0 1) P) [IsProbabilityMeasure P] :
    MemLp X 2 P ∧ ∫ ω, X ω ∂P = 0 ∧ ∫ ω, X ω ^ 2 ∂P = 1 := by
  have hm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by simp)
  have hm' : MemLp (id : ℝ → ℝ) 2 (P.map X) := by rw [h.map_eq]; exact hm
  have hL : MemLp X 2 P := hm'.comp_of_map h.aemeasurable
  have h1 : ∫ ω, X ω ∂P = 0 := by
    rw [h.integral_eq, integral_id_gaussianReal]
  refine ⟨hL, h1, ?_⟩
  have hv := variance_eq_sub hL
  have hv2 : Var[X; P] = 1 := by
    rw [h.variance_eq, variance_id_gaussianReal]
    simp
  have : ∫ ω, (X ^ 2) ω ∂P = 1 := by
    have h1' : P[X] = 0 := h1
    rw [h1', hv2] at hv
    linarith
  simpa using this

lemma sumsq {M : ℕ} (hM : (M : ℝ) ≠ 0) (a : Fin M → ℝ) :
    ∑ j, (a j - (∑ i, a i) / M) ^ 2 = ∑ j, a j ^ 2 - (∑ i, a i) ^ 2 / M := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma zbar_mom {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 2 ≤ M) (zs : Fin M → Ω → ℝ)
    (hpair : ∀ i j, i ≠ j → IndepFun (zs i) (zs j) P)
    (hL : ∀ j, MemLp (zs j) 2 P) (h1 : ∀ j, ∫ ω, zs j ω ∂P = 0)
    (h2 : ∀ j, ∫ ω, zs j ω ^ 2 ∂P = 1) :
    Integrable (zbar zs) P ∧ Integrable (fun ω => zbar zs ω ^ 2) P ∧ ∫ ω, zbar zs ω ∂P = 0 ∧
      ∫ ω, zbar zs ω ^ 2 ∂P = 1 / M ∧ Integrable (Vv zs) P ∧ ∫ ω, Vv zs ω ∂P = 1 := by
  have hMpos : (0 : ℝ) < M := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hI : ∀ j, Integrable (zs j) P := fun j => (hL j).integrable one_le_two
  have hI2 : ∀ j, Integrable (fun ω => zs j ω ^ 2) P := fun j => (hL j).integrable_sq
  have hint : ∀ i j, Integrable (fun ω => zs i ω * zs j ω) P := fun i j =>
    (hL i).integrable_mul (hL j)
  have hcross : ∀ i j, ∫ ω, zs i ω * zs j ω ∂P = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      rw [← h2 i]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp [sq])
    · simp only [hij, if_false]
      rw [(hpair i j hij).integral_fun_mul_eq_mul_integral (hI i).aestronglyMeasurable
        (hI j).aestronglyMeasurable, h1 i, zero_mul]
  have hsum : Integrable (fun ω => ∑ j, zs j ω) P := integrable_finsetSum _ (fun j _ => hI j)
  have hzb : zbar zs = fun ω => (∑ j, zs j ω) / M := rfl
  have hs2 : ∀ ω, (∑ j, zs j ω) ^ 2 = ∑ i, ∑ j, zs i ω * zs j ω := fun ω => by
    rw [sq, Finset.sum_mul_sum]
  have hs2i : Integrable (fun ω => (∑ j, zs j ω) ^ 2) P := by
    simp_rw [hs2]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))
  have hs2v : ∫ ω, (∑ j, zs j ω) ^ 2 ∂P = M := by
    simp_rw [hs2]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
    have : ∀ i, ∫ ω, ∑ j, zs i ω * zs j ω ∂P = 1 := by
      intro i
      rw [integral_finsetSum _ (fun j _ => hint i j)]
      simp [hcross]
    simp [this]
  have hQ : Integrable (fun ω => ∑ j, zs j ω ^ 2) P :=
    integrable_finsetSum _ (fun j _ => hI2 j)
  have hQv : ∫ ω, ∑ j, zs j ω ^ 2 ∂P = M := by
    rw [integral_finsetSum _ (fun j _ => hI2 j)]
    simp [h2]
  have hV : Vv zs = fun ω => (∑ j, zs j ω ^ 2 - (∑ j, zs j ω) ^ 2 / M) / ((M : ℝ) - 1) := by
    funext ω
    simp only [Vv, zbar]
    rw [sumsq hMpos.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hzb]; exact hsum.div_const _
  · have : (fun ω => zbar zs ω ^ 2) = fun ω => (∑ j, zs j ω) ^ 2 / (M : ℝ) ^ 2 := by
      funext ω; simp only [zbar]; rw [div_pow]
    rw [this]; exact hs2i.div_const _
  · rw [hzb, integral_div, integral_finsetSum _ (fun j _ => hI j)]
    simp [h1]
  · have : (fun ω => zbar zs ω ^ 2) = fun ω => (∑ j, zs j ω) ^ 2 / (M : ℝ) ^ 2 := by
      funext ω; simp only [zbar]; rw [div_pow]
    rw [this, integral_div, hs2v]
    field_simp
  · rw [hV]; exact (hQ.sub (hs2i.div_const _)).div_const _
  · rw [hV, integral_div, integral_sub hQ (hs2i.div_const _), integral_div, hs2v, hQv]
    field_simp

lemma meas_zbar {Ω : Type} {m : MeasurableSpace Ω} {M : ℕ} (zs : Fin M → Ω → ℝ)
    (hz : ∀ j, Measurable (zs j)) : Measurable (zbar zs) := by
  unfold zbar
  exact (Finset.measurable_sum _ (fun j _ => hz j)).div_const _

lemma meas_Vv {Ω : Type} {m : MeasurableSpace Ω} {M : ℕ} (zs : Fin M → Ω → ℝ)
    (hz : ∀ j, Measurable (zs j)) : Measurable (Vv zs) := by
  unfold Vv
  exact (Finset.measurable_sum _ (fun j _ => ((hz j).sub (meas_zbar zs hz)).pow_const 2)).div_const _

lemma core {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (zs : Fin M → Ω → ℝ) (X S : Ω → ℝ) (μ : ℝ)
    (hXm : Measurable X) (hSm : Measurable S) (hS0 : ∀ ω, 0 ≤ S ω)
    (hD : MemLp (fun ω => X ω - μ) 2 P) (hSi : Integrable S P)
    (hzm : ∀ j, Measurable (zs j))
    (hzb1 : Integrable (zbar zs) P) (hzb2 : Integrable (fun ω => zbar zs ω ^ 2) P)
    (hzb0 : ∫ ω, zbar zs ω ∂P = 0) (hzb3 : ∫ ω, zbar zs ω ^ 2 ∂P = 1 / M)
    (hVi : Integrable (Vv zs) P) (hV1 : ∫ ω, Vv zs ω ∂P = 1)
    (i1 : IndepFun (fun ω => (X ω - μ) * Real.sqrt (S ω)) (zbar zs) P)
    (i2 : IndepFun S (fun ω => zbar zs ω ^ 2) P)
    (i3 : IndepFun S (Vv zs) P) :
    MemLp (fun ω => (X ω + Real.sqrt (S ω) * zbar zs ω) - μ) 2 P ∧
    Integrable (fun ω => S ω * Vv zs ω) P ∧
    ∫ ω, ((X ω + Real.sqrt (S ω) * zbar zs ω) - μ) ^ 2 ∂P
      = ∫ ω, (X ω - μ) ^ 2 ∂P + (∫ ω, S ω ∂P) * (1 / M) ∧
    ∫ ω, S ω * Vv zs ω ∂P = ∫ ω, S ω ∂P := by
  have hDi : Integrable (fun ω => (X ω - μ) ^ 2) P := hD.integrable_sq
  have hzbm : Measurable (zbar zs) := meas_zbar zs hzm
  have hDm : Measurable (fun ω => X ω - μ) := hXm.sub_const μ
  have hDS : Integrable (fun ω => (X ω - μ) * Real.sqrt (S ω)) P := by
    refine Integrable.mono' (hDi.add hSi) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (hDm.mul hSm.sqrt).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h := Real.sq_sqrt (hS0 ω)
      have h2 := sq_abs (X ω - μ)
      show |X ω - μ| * Real.sqrt (S ω) ≤ (X ω - μ) ^ 2 + S ω
      nlinarith [sq_nonneg (|X ω - μ| - Real.sqrt (S ω)), abs_nonneg (X ω - μ),
        Real.sqrt_nonneg (S ω), sq_nonneg (X ω - μ), hS0 ω]
  have h1 : Integrable (fun ω => (X ω - μ) * Real.sqrt (S ω) * zbar zs ω) P :=
    i1.integrable_mul hDS hzb1
  have h2 : Integrable (fun ω => S ω * zbar zs ω ^ 2) P := i2.integrable_mul hSi hzb2
  have hexp : ∀ ω, ((X ω + Real.sqrt (S ω) * zbar zs ω) - μ) ^ 2
      = (X ω - μ) ^ 2 + 2 * ((X ω - μ) * Real.sqrt (S ω) * zbar zs ω)
        + S ω * zbar zs ω ^ 2 := by
    intro ω
    have h := Real.sq_sqrt (hS0 ω)
    linear_combination (zbar zs ω ^ 2) * h
  have hint : Integrable (fun ω => ((X ω + Real.sqrt (S ω) * zbar zs ω) - μ) ^ 2) P := by
    simp_rw [hexp]
    exact (hDi.add (h1.const_mul 2)).add h2
  have hmeas : Measurable (fun ω => (X ω + Real.sqrt (S ω) * zbar zs ω) - μ) :=
    ((hXm.add (hSm.sqrt.mul hzbm))).sub_const μ
  have hc : ∫ ω, (X ω - μ) * Real.sqrt (S ω) * zbar zs ω ∂P = 0 := by
    rw [i1.integral_fun_mul_eq_mul_integral hDS.aestronglyMeasurable hzb1.aestronglyMeasurable,
      hzb0, mul_zero]
  have hd : ∫ ω, S ω * zbar zs ω ^ 2 ∂P = (∫ ω, S ω ∂P) * (1 / M) := by
    rw [i2.integral_fun_mul_eq_mul_integral hSi.aestronglyMeasurable hzb2.aestronglyMeasurable,
      hzb3]
  refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2 hint,
    i3.integrable_mul hSi hVi, ?_, ?_⟩
  · simp_rw [hexp]
    rw [integral_add (f := fun ω => (X ω - μ) ^ 2 + 2 * ((X ω - μ) * Real.sqrt (S ω) * zbar zs ω))
      (g := fun ω => S ω * zbar zs ω ^ 2) (hDi.add (h1.const_mul 2)) h2,
      integral_add (f := fun ω => (X ω - μ) ^ 2)
      (g := fun ω => 2 * ((X ω - μ) * Real.sqrt (S ω) * zbar zs ω)) hDi (h1.const_mul 2),
      integral_const_mul, hc, hd]
    ring
  · rw [i3.integral_fun_mul_eq_mul_integral hSi.aestronglyMeasurable hVi.aestronglyMeasurable,
      hV1, mul_one]

lemma meas_step {Ω : Type} {m : MeasurableSpace Ω} {M : ℕ} (zs : Fin M → Ω → ℝ)
    (hz : ∀ j, Measurable (zs j)) {x s : Ω → ℝ} (hx : Measurable x) (hs : Measurable s) :
    Measurable (fun ω => x ω + Real.sqrt (s ω) * zbar zs ω) ∧
      Measurable (fun ω => s ω * Vv zs ω) :=
  ⟨hx.add (hs.sqrt.mul (meas_zbar zs hz)), hs.mul (meas_Vv zs hz)⟩

lemma meas_comb {Ω : Type} {m : MeasurableSpace Ω} {x s : Ω → ℝ} (μ : ℝ)
    (hx : Measurable x) (hs : Measurable s) :
    Measurable (fun ω => (x ω - μ) * Real.sqrt (s ω)) :=
  (hx.sub_const μ).mul hs.sqrt

lemma meas_zb2 {Ω : Type} {m : MeasurableSpace Ω} {M : ℕ} (zs : Fin M → Ω → ℝ)
    (hz : ∀ j, Measurable (zs j)) : Measurable (fun ω => zbar zs ω ^ 2) :=
  (meas_zbar zs hz).pow_const 2

noncomputable abbrev mA {Ω : Type} {M : ℕ} (Z : ℕ → Fin M → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ p ∈ {p : ℕ × Fin M | p.1 < n},
    MeasurableSpace.comap (fun ω => Z p.1 p.2 ω) (inferInstance : MeasurableSpace ℝ)

noncomputable abbrev mB {Ω : Type} {M : ℕ} (Z : ℕ → Fin M → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ p ∈ {p : ℕ × Fin M | p.1 = n},
    MeasurableSpace.comap (fun ω => Z p.1 p.2 ω) (inferInstance : MeasurableSpace ℝ)

lemma mA_le {Ω : Type} [mΩ : MeasurableSpace Ω] {M : ℕ} (Z : ℕ → Fin M → Ω → ℝ)
    (hz : ∀ n j, Measurable (Z n j)) (n : ℕ) : mA Z n ≤ mΩ :=
  iSup₂_le fun p _ => (hz p.1 p.2).comap_le

lemma mA_mono {Ω : Type} {M : ℕ} (Z : ℕ → Fin M → Ω → ℝ) {m n : ℕ} (h : m ≤ n) :
    mA Z m ≤ mA Z n :=
  iSup₂_le fun p hp => le_iSup₂ (f := fun (p : ℕ × Fin M) (_ : p ∈ {p : ℕ × Fin M | p.1 < n}) =>
    MeasurableSpace.comap (fun ω => Z p.1 p.2 ω) (inferInstance : MeasurableSpace ℝ)) p
      (lt_of_lt_of_le hp h)

lemma meas_A_Z {Ω : Type} {M : ℕ} (Z : ℕ → Fin M → Ω → ℝ) {n k : ℕ} (hk : k < n)
    (j : Fin M) : @Measurable Ω ℝ (mA Z n) _ (Z k j) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun (p : ℕ × Fin M) (_ : p ∈ {p : ℕ × Fin M | p.1 < n}) =>
    MeasurableSpace.comap (fun ω => Z p.1 p.2 ω) (inferInstance : MeasurableSpace ℝ)) (k, j) hk)

lemma meas_B_Z {Ω : Type} {M : ℕ} (Z : ℕ → Fin M → Ω → ℝ) (n : ℕ)
    (j : Fin M) : @Measurable Ω ℝ (mB Z n) _ (Z n j) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun (p : ℕ × Fin M) (_ : p ∈ {p : ℕ × Fin M | p.1 = n}) =>
    MeasurableSpace.comap (fun ω => Z p.1 p.2 ω) (inferInstance : MeasurableSpace ℝ)) (n, j) rfl)

lemma measA {Ω : Type} [MeasurableSpace Ω] {M : ℕ} (μ v : ℝ) (Z : ℕ → Fin M → Ω → ℝ) :
    ∀ n, @Measurable Ω ℝ (mA Z n) _ (fun ω => (state M μ v Z n ω).1) ∧
      @Measurable Ω ℝ (mA Z n) _ (fun ω => (state M μ v Z n ω).2) := by
  intro n
  induction n with
  | zero =>
    exact ⟨@measurable_const _ _ _ (mA Z 0) _, @measurable_const _ _ _ (mA Z 0) _⟩
  | succ n ih =>
    have hx := Measurable.mono ih.1 (mA_mono Z (Nat.le_succ n)) le_rfl
    have hs := Measurable.mono ih.2 (mA_mono Z (Nat.le_succ n)) le_rfl
    exact @meas_step Ω (mA Z (n + 1)) M (fun j => Z n j) (fun j => meas_A_Z Z (Nat.lt_succ_self n) j)
      _ _ hx hs

lemma indepAB {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (Z : ℕ → Fin M → Ω → ℝ) (hz : ∀ n j, Measurable (Z n j))
    (hind : iIndepFun (fun p : ℕ × Fin M => Z p.1 p.2) P) (n : ℕ) :
    Indep (mA Z n) (mB Z n) P := by
  have hd : Disjoint {p : ℕ × Fin M | p.1 < n} {p : ℕ × Fin M | p.1 = n} :=
    Set.disjoint_left.2 fun p h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2
      omega
  exact indep_iSup_of_disjoint
    (m := fun p : ℕ × Fin M => MeasurableSpace.comap (fun ω => Z p.1 p.2 ω)
      (inferInstance : MeasurableSpace ℝ))
    (fun p => (hz p.1 p.2).comap_le) hind.iIndep hd

lemma indepFun_AB {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {M : ℕ}
    (Z : ℕ → Fin M → Ω → ℝ) (hz : ∀ n j, Measurable (Z n j))
    (hind : iIndepFun (fun p : ℕ × Fin M => Z p.1 p.2) P) (n : ℕ) {f g : Ω → ℝ}
    (hf : @Measurable Ω ℝ (mA Z n) _ f) (hg : @Measurable Ω ℝ (mB Z n) _ g) :
    IndepFun f g P := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left (indepAB Z hz hind n) hf.comap_le)
    hg.comap_le

theorem OMA.solution : type_of% @OMA.S_mo_472380.main := by
  intro M hM μ v hv Ω _ P _ Z hz hind hlaw n
  have hmom : ∀ n j, MemLp (Z n j) 2 P ∧ ∫ ω, Z n j ω ∂P = 0 ∧ ∫ ω, Z n j ω ^ 2 ∂P = 1 :=
    fun n j => gm (hlaw n j)
  have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have key : ∀ n : ℕ,
      MemLp (fun ω => (state M μ v Z n ω).1 - μ) 2 P ∧
      Integrable (fun ω => (state M μ v Z n ω).2) P ∧
      (∀ ω, 0 ≤ (state M μ v Z n ω).2) ∧
      ∫ ω, ((state M μ v Z n ω).1 - μ) ^ 2 ∂P = n * v / M ∧
      ∫ ω, (state M μ v Z n ω).2 ∂P = v := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [state, sub_self]
        exact MemLp.zero
      · simp only [state]
        exact integrable_const _
      · intro ω
        exact hv.le
      · simp [state]
      · simp [state]
    | succ n ih =>
      obtain ⟨hD, hSi, hS0, hE1, hE2⟩ := ih
      have hpair : ∀ i j, i ≠ j → IndepFun (Z n i) (Z n j) P := fun i j hij =>
        hind.indepFun (i := (n, i)) (j := (n, j)) (by simp [hij])
      obtain ⟨hzb1, hzb2, hzb0, hzb3, hVi, hV1⟩ := zbar_mom (P := P) hM (fun j => Z n j) hpair
        (fun j => (hmom n j).1) (fun j => (hmom n j).2.1) (fun j => (hmom n j).2.2)
      have hxA := (measA (M := M) μ v Z n).1
      have hsA := (measA (M := M) μ v Z n).2
      have hxm : Measurable (fun ω => (state M μ v Z n ω).1) :=
        Measurable.mono hxA (mA_le Z hz n) le_rfl
      have hsm : Measurable (fun ω => (state M μ v Z n ω).2) :=
        Measurable.mono hsA (mA_le Z hz n) le_rfl
      have hzB : ∀ j, @Measurable Ω ℝ (mB Z n) _ (Z n j) := fun j => meas_B_Z Z n j
      have i1 := indepFun_AB Z hz hind n
        (@meas_comb Ω (mA Z n) _ _ μ hxA hsA) (@meas_zbar Ω (mB Z n) M (fun j => Z n j) hzB)
      have i2 := indepFun_AB Z hz hind n hsA
        (@meas_zb2 Ω (mB Z n) M (fun j => Z n j) hzB)
      have i3 := indepFun_AB Z hz hind n hsA (@meas_Vv Ω (mB Z n) M (fun j => Z n j) hzB)
      obtain ⟨c1, c2, c3, c4⟩ := core (P := P) (fun j => Z n j) (fun ω => (state M μ v Z n ω).1)
        (fun ω => (state M μ v Z n ω).2) μ hxm hsm hS0 hD hSi (fun j => hz n j) hzb1 hzb2 hzb0
        hzb3 hVi hV1 i1 i2 i3
      refine ⟨c1, c2, ?_, ?_, ?_⟩
      · intro ω
        exact mul_nonneg (hS0 ω) (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hM1)
      · have e : ∫ ω, ((state M μ v Z (n + 1) ω).1 - μ) ^ 2 ∂P
            = ∫ ω, (((state M μ v Z n ω).1 + Real.sqrt ((state M μ v Z n ω).2) *
              zbar (fun j => Z n j) ω) - μ) ^ 2 ∂P := rfl
        rw [e, c3, hE1, hE2]
        push_cast
        ring
      · have e : ∫ ω, (state M μ v Z (n + 1) ω).2 ∂P
            = ∫ ω, (state M μ v Z n ω).2 * Vv (fun j => Z n j) ω ∂P := rfl
        rw [e, c4, hE2]
  exact ⟨(key n).2.2.2.1, (key n).2.2.2.2⟩
