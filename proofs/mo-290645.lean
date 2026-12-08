import OMAStatements.S_mo_290645

open Matrix OMA.S_mo_290645 MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.S_mo_290645

lemma lmax_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : ∀ i, ∑ j, |A i j| ≤ r) : lmax A ≤ r := by
  unfold lmax
  split_ifs with hA
  · apply Real.iSup_le _ hr0
    intro i
    set v := hA.eigenvectorBasis i with hv
    have hmul := hA.mulVec_eigenvectorBasis i
    have hne : ∃ k, v k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h0 : v = 0 := by ext k; exact hcon k
      have := (hA.eigenvectorBasis).orthonormal.1 i
      rw [← hv, h0] at this
      simp at this
    obtain ⟨k0, hk0⟩ := hne
    have : Nonempty (Fin n) := ⟨k0⟩
    obtain ⟨k, hk⟩ := Finite.exists_max (fun k => |v k|)
    have hkpos : 0 < |v k| := lt_of_lt_of_le (abs_pos.2 hk0) (hk k0)
    have h1 : hA.eigenvalues i * v k = ∑ j, A k j * v j := by
      have := congrFun hmul k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      rw [← this]
    have h2 : |hA.eigenvalues i| * |v k| ≤ r * |v k| := by
      calc |hA.eigenvalues i| * |v k| = |∑ j, A k j * v j| := by rw [← abs_mul, h1]
        _ ≤ ∑ j, |A k j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |A k j| * |v k| := by
            apply Finset.sum_le_sum
            intro j _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)
        _ = (∑ j, |A k j|) * |v k| := by rw [Finset.sum_mul]
        _ ≤ r * |v k| := mul_le_mul_of_nonneg_right (hr k) hkpos.le
    have h3 := le_of_mul_le_mul_right h2 hkpos
    exact le_trans (le_abs_self _) h3
  · exact hr0

lemma le_lmax {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    (∑ i, ∑ j, A i j) / n ≤ lmax A := by
  unfold lmax
  rw [dif_pos hA]
  have hLle : ∀ i, hA.eigenvalues i ≤ ⨆ i, hA.eigenvalues i := fun i =>
    le_ciSup (Set.finite_range _).bddAbove i
  set L := ⨆ i, hA.eigenvalues i with hL
  set b := hA.eigenvectorBasis with hb
  set x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ)) with hx
  set y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A *ᵥ (fun _ => (1:ℝ))) with hy
  have hs1 := b.sum_inner_mul_inner x x
  have hs2 := b.sum_inner_mul_inner x y
  have hsym : ∀ i j, A i j = A j i := by
    intro i j
    have := hA.apply j i
    simpa using this
  have hxb : ∀ i, inner ℝ x (b i) = ∑ k, b i k := by
    intro i
    simp [hx, PiLp.inner_apply]
  have hbx : ∀ i, inner ℝ (b i) x = ∑ k, b i k := by
    intro i
    simp [hx, PiLp.inner_apply]
  have hby : ∀ i, inner ℝ (b i) y = hA.eigenvalues i * ∑ k, b i k := by
    intro i
    have hm := hA.mulVec_eigenvectorBasis i
    have h1 : ∑ k, (A *ᵥ (⇑(b i))) k = hA.eigenvalues i * ∑ k, b i k := by
      rw [hm]
      simp [Finset.mul_sum]
      rfl
    rw [← h1]
    simp only [Matrix.mulVec, dotProduct, hy, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    simp only [mul_one]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro c _
    rw [hsym a c]
  have hxx : inner ℝ x x = (n : ℝ) := by
    simp only [hx, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hxy : inner ℝ x y = ∑ i, ∑ j, A i j := by
    simp [hy, hx, PiLp.inner_apply, Matrix.mulVec, dotProduct]
  have hle : ∑ i, ∑ j, A i j ≤ L * n := by
    rw [← hxy, ← hs2, ← hxx, ← hs1, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hxb, hby, hbx]
    have : 0 ≤ (∑ k, b i k) * (∑ k, b i k) := mul_self_nonneg _
    nlinarith [hLle i]
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  linarith

lemma unif_facts {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (h : μ.map f = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    AEMeasurable f μ ∧ (∀ᵐ ω ∂μ, f ω ∈ Set.Icc (0 : ℝ) 1) ∧ ∫ ω, f ω ∂μ = 1 / 2 := by
  have hf : AEMeasurable f μ := by
    by_contra hcon
    rw [Measure.map_of_not_aemeasurable hcon] at h
    have := congrArg (fun m => m Set.univ) h
    simp at this
  refine ⟨hf, ?_, ?_⟩
  · refine (ae_map_iff hf measurableSet_Icc).1 ?_
    rw [h]
    exact ae_restrict_mem measurableSet_Icc
  · have h1 := integral_map (μ := μ) hf (f := fun x : ℝ => x) aestronglyMeasurable_id
    rw [h] at h1
    rw [← h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp only [integral_id]
    norm_num

lemma hoeff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {κ : Type} [Fintype κ] (Y : κ → Ω → ℝ) (hind : iIndepFun Y μ)
    (hm : ∀ k, AEMeasurable (Y k) μ) (hb : ∀ k, ∀ᵐ ω ∂μ, Y k ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ k, ∫ ω, Y k ω ∂μ = 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ k, (Y k ω - 1 / 2)} ≤
      Real.exp (-t ^ 2 / (2 * ((Fintype.card κ : ℝ) / 4))) := by
  have hind' : iIndepFun (fun k ω => Y k ω - ∫ ω', Y k ω' ∂μ) μ :=
    hind.comp (fun k x => x - ∫ ω', Y k ω' ∂μ) (fun k => by fun_prop)
  have hsub : ∀ k ∈ (Finset.univ : Finset κ), HasSubgaussianMGF (fun ω => Y k ω - ∫ ω', Y k ω' ∂μ)
      ((‖(1:ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro k _
    have := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hm k) (hb k)
    simpa using this
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind' hsub ht
  have hset : {ω | t ≤ ∑ k, (Y k ω - 1 / 2)} = {ω | t ≤ ∑ k ∈ Finset.univ, (Y k ω - ∫ ω', Y k ω' ∂μ)} := by
    ext ω
    simp [hmean]
  rw [hset]
  convert h using 3
  simp
  norm_num
  ring

lemma hoeff2 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {κ : Type} [Fintype κ] (Y : κ → Ω → ℝ) (hind : iIndepFun Y μ)
    (hm : ∀ k, AEMeasurable (Y k) μ) (hb : ∀ k, ∀ᵐ ω ∂μ, Y k ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ k, ∫ ω, Y k ω ∂μ = 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ k, Y k ω - (Fintype.card κ : ℝ) / 2|} ≤
      2 * Real.exp (-t ^ 2 / (2 * ((Fintype.card κ : ℝ) / 4))) := by
  have h1 := hoeff μ Y hind hm hb hmean ht
  have hind' : iIndepFun (fun k ω => 1 - Y k ω) μ :=
    hind.comp (fun k x => 1 - x) (fun k => by fun_prop)
  have hm' : ∀ k, AEMeasurable (fun ω => 1 - Y k ω) μ := fun k => (hm k).const_sub 1
  have hb' : ∀ k, ∀ᵐ ω ∂μ, (1 - Y k ω) ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    filter_upwards [hb k] with ω hω
    exact ⟨by linarith [hω.2], by linarith [hω.1]⟩
  have hmean' : ∀ k, ∫ ω, (1 - Y k ω) ∂μ = 1 / 2 := by
    intro k
    have hint : Integrable (Y k) μ := Integrable.of_mem_Icc 0 1 (hm k) (hb k)
    rw [integral_sub (integrable_const _) hint, hmean k]
    simp
    norm_num
  have h2 := hoeff μ (fun k ω => 1 - Y k ω) hind' hm' hb' hmean' ht
  have hsub : {ω | t ≤ |∑ k, Y k ω - (Fintype.card κ : ℝ) / 2|} ⊆
      {ω | t ≤ ∑ k, (Y k ω - 1 / 2)} ∪ {ω | t ≤ ∑ k, ((1 - Y k ω) - 1 / 2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have e1 : ∑ k, (Y k ω - 1 / 2) = ∑ k, Y k ω - (Fintype.card κ : ℝ) / 2 := by
      rw [Finset.sum_sub_distrib]; simp; ring
    have e2 : ∑ k, ((1 - Y k ω) - 1 / 2) = -(∑ k, Y k ω - (Fintype.card κ : ℝ) / 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; simp; ring
    rw [e1, e2]
    rcases le_abs'.1 hω with h | h
    · right; linarith
    · left; exact h
  calc μ.real {ω | t ≤ |∑ k, Y k ω - (Fintype.card κ : ℝ) / 2|}
      ≤ μ.real ({ω | t ≤ ∑ k, (Y k ω - 1 / 2)} ∪ {ω | t ≤ ∑ k, ((1 - Y k ω) - 1 / 2)}) :=
        measureReal_mono hsub
    _ ≤ μ.real {ω | t ≤ ∑ k, (Y k ω - 1 / 2)} + μ.real {ω | t ≤ ∑ k, ((1 - Y k ω) - 1 / 2)} :=
        measureReal_union_le _ _
    _ ≤ _ := by linarith

lemma mat_apply_diag {n : ℕ} (U : Fin n → Fin n → ℝ) (i : Fin n) : mat n U i i = 0 := by
  simp [mat]

lemma mat_isHermitian {n : ℕ} (U : Fin n → Fin n → ℝ) : (mat n U).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, mat, star_trivial]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h; simp
  · simp [h, h.not_gt]

lemma mat_apply_ne {n : ℕ} (U : Fin n → Fin n → ℝ) (i j : Fin n) (h : j ≠ i) :
    mat n U i j = U (min i j) (max i j) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [mat, h'.not_gt, h', min_eq_right h'.le, max_eq_left h'.le]
  · simp [mat, h', min_eq_left h'.le, max_eq_right h'.le]

lemma rowsum_eq {n : ℕ} (U : Fin n → Fin n → ℝ) (i : Fin n) :
    ∑ j, mat n U i j = ∑ k : {j : Fin n // j ≠ i}, U (min i k) (max i k) := by
  rw [← Finset.sum_erase _ (mat_apply_diag U i)]
  rw [Finset.sum_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (by intro x; simp)]
  apply Finset.sum_congr rfl
  intro k _
  exact mat_apply_ne U i k k.2

lemma row_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) (U : Fin n → Fin n → Ω → ℝ)
    (hind : iIndepFun (fun p : Idx n => U p.1.1 p.1.2) μ)
    (hunif : ∀ (i j : Fin n), i < j → μ.map (U i j) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ j, mat n (fun a b => U a b ω) i j - ((n : ℝ) - 1) / 2|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (((n : ℝ) - 1) / 4))) := by
  let g : {j : Fin n // j ≠ i} → Idx n := fun k =>
    ⟨(min i k, max i k), min_lt_max.2 (fun h => k.2 h.symm)⟩
  have hg : Function.Injective g := by
    intro k k' h
    have h1 : min i k = min i k' := congrArg (fun p : Idx n => p.1.1) h
    have h2 : max i k = max i k' := congrArg (fun p : Idx n => p.1.2) h
    apply Subtype.ext
    have hk := k.2
    have hk' := k'.2
    rcases lt_or_gt_of_ne hk with a | a <;> rcases lt_or_gt_of_ne hk' with b | b
    · simp [min_eq_right a.le, min_eq_right b.le] at h1; exact h1
    · simp [min_eq_right a.le, min_eq_left b.le, max_eq_left a.le, max_eq_right b.le] at h1 h2
      exfalso
      first | exact hk' h1 | exact hk' h1.symm | exact hk h1
    · simp [min_eq_left a.le, min_eq_right b.le, max_eq_right a.le, max_eq_left b.le] at h1 h2
      exfalso
      first | exact hk' h1 | exact hk' h1.symm
    · simp [max_eq_right a.le, max_eq_right b.le] at h2; exact h2
  have hY := hind.precomp hg
  have hfac := fun k : {j : Fin n // j ≠ i} => unif_facts (μ := μ) (hunif (min i k) (max i k)
    (min_lt_max.2 (fun h => k.2 h.symm)))
  have key := hoeff2 μ (fun (k : {j : Fin n // j ≠ i}) ω => U (min i k) (max i k) ω) hY
    (fun k => (hfac k).1) (fun k => (hfac k).2.1) (fun k => (hfac k).2.2) ht
  have hcard : (Fintype.card {j : Fin n // j ≠ i} : ℝ) = (n : ℝ) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp
    rw [Nat.cast_sub (by omega)]
    simp
  rw [hcard] at key
  have e : ∀ ω, ∑ j, mat n (fun a b => U a b ω) i j = ∑ k : {j : Fin n // j ≠ i}, U (min i k) (max i k) ω :=
    fun ω => rowsum_eq _ i
  simp only [e]
  exact key

lemma mat_nonneg {n : ℕ} (u : Fin n → Fin n → ℝ) (hu : ∀ i j, i < j → 0 ≤ u i j) (i j : Fin n) :
    0 ≤ mat n u i j := by
  unfold mat
  split_ifs with h1 h2
  · exact hu i j h1
  · exact hu j i h2
  · exact le_rfl

lemma pointwise {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hnε : 1 ≤ ε * n)
    (u : Fin n → Fin n → ℝ) (hu : ∀ i j, i < j → 0 ≤ u i j)
    (hrow : ∀ i, |∑ j, mat n u i j - ((n : ℝ) - 1) / 2| < ε * n / 2) :
    |lmax (mat n u) / n - 1 / 2| ≤ ε := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hup : lmax (mat n u) ≤ ((n : ℝ) - 1) / 2 + ε * n / 2 := by
    apply lmax_le _ _ (by nlinarith)
    intro i
    have h1 : ∑ j, |mat n u i j| = ∑ j, mat n u i j :=
      Finset.sum_congr rfl (fun j _ => abs_of_nonneg (mat_nonneg u hu i j))
    rw [h1]
    have := (abs_lt.1 (hrow i)).2
    linarith
  have hlow : ((n : ℝ) - 1) / 2 - ε * n / 2 ≤ lmax (mat n u) := by
    have h1 := le_lmax hn (mat n u) (mat_isHermitian u)
    have h2 : (n : ℝ) * (((n : ℝ) - 1) / 2 - ε * n / 2) ≤ ∑ i, ∑ j, mat n u i j := by
      have : ∑ _i : Fin n, (((n : ℝ) - 1) / 2 - ε * n / 2) ≤ ∑ i, ∑ j, mat n u i j := by
        apply Finset.sum_le_sum
        intro i _
        have := (abs_lt.1 (hrow i)).1
        linarith
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have h3 : ((n : ℝ) - 1) / 2 - ε * n / 2 ≤ (∑ i, ∑ j, mat n u i j) / n := by
      rw [le_div_iff₀ hnpos]; linarith
    linarith
  rw [abs_le]
  constructor
  · have : ((n : ℝ) - 1) / 2 - ε * n / 2 ≤ lmax (mat n u) := hlow
    have h4 : (1 / 2 - ε) * n ≤ lmax (mat n u) := by nlinarith
    have : 1 / 2 - ε ≤ lmax (mat n u) / n := by rw [le_div_iff₀ hnpos]; exact h4
    linarith
  · have h4 : lmax (mat n u) ≤ (1 / 2 + ε) * n := by nlinarith
    have : lmax (mat n u) / n ≤ 1 / 2 + ε := by rw [div_le_iff₀ hnpos]; exact h4
    linarith

lemma fixed_n {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hnε : 1 ≤ ε * n) (U : Fin n → Fin n → Ω → ℝ)
    (hind : iIndepFun (fun p : Idx n => U p.1.1 p.1.2) μ)
    (hunif : ∀ (i j : Fin n), i < j → μ.map (U i j) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    μ.real {ω | ε < |lmax (mat n (fun i j => U i j ω)) / n - 1 / 2|} ≤
      n * (2 * Real.exp (-(ε ^ 2 * n / 2))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE0 : ∀ᵐ ω ∂μ, ∀ i j : Fin n, i < j → 0 ≤ U i j ω := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases h : i < j
    · filter_upwards [(unif_facts (hunif i j h)).2.1] with ω hω _ using hω.1
    · exact ae_of_all _ (fun ω h' => absurd h' h)
  set t : ℝ := ε * n / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  set B : Fin n → Set Ω := fun i =>
    {ω | t ≤ |∑ j, mat n (fun a b => U a b ω) i j - ((n : ℝ) - 1) / 2|} with hB
  have hsub : {ω | ε < |lmax (mat n (fun i j => U i j ω)) / n - 1 / 2|} ⊆
      {ω | ¬ ∀ i j : Fin n, i < j → 0 ≤ U i j ω} ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), B i := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, Set.mem_iUnion, not_exists] at hcon
    obtain ⟨h0, hB'⟩ := hcon
    have := pointwise (n := n) (by omega) hnε (fun i j => U i j ω) h0 (fun i => by
      have := hB' i (Finset.mem_univ i)
      simp only [hB, Set.mem_ofPred_eq, not_le] at this
      exact this)
    exact absurd hω (not_lt.2 this)
  have hnull : μ.real {ω | ¬ ∀ i j : Fin n, i < j → 0 ≤ U i j ω} = 0 := by
    rw [measureReal_def]
    have hE0' := ae_iff.1 hE0
    rw [hE0']
    simp
  have hBi : ∀ i, μ.real (B i) ≤ 2 * Real.exp (-(ε ^ 2 * n / 2)) := by
    intro i
    refine (row_bound μ hn U hind hunif i ht0).trans ?_
    gcongr
    have hpos : 0 < 2 * (((n : ℝ) - 1) / 4) := by linarith
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hpos]
    rw [ht]
    nlinarith [sq_nonneg ε, mul_pos hε hnpos, mul_pos (mul_pos hε hε) hnpos]
  calc μ.real {ω | ε < |lmax (mat n (fun i j => U i j ω)) / n - 1 / 2|}
      ≤ μ.real ({ω | ¬ ∀ i j : Fin n, i < j → 0 ≤ U i j ω} ∪
          ⋃ i ∈ (Finset.univ : Finset (Fin n)), B i) := measureReal_mono hsub
    _ ≤ μ.real {ω | ¬ ∀ i j : Fin n, i < j → 0 ≤ U i j ω} +
          μ.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), B i) := measureReal_union_le _ _
    _ ≤ 0 + ∑ i ∈ (Finset.univ : Finset (Fin n)), μ.real (B i) := by
        rw [hnull]
        gcongr
        exact measureReal_biUnion_finset_le _ _
    _ ≤ 0 + ∑ _i ∈ (Finset.univ : Finset (Fin n)), 2 * Real.exp (-(ε ^ 2 * n / 2)) := by
        gcongr with i _
        exact hBi i
    _ = n * (2 * Real.exp (-(ε ^ 2 * n / 2))) := by simp

end OMA.S_mo_290645

theorem OMA.solution : type_of% @OMA.S_mo_290645.main := by
  intro Ω _ P _ U hind hunif ε hε
  set c : ℝ := ε ^ 2 / 2 with hc
  have hcpos : 0 < c := by positivity
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun m : ℕ => (c * m) * Real.exp (-(c * m))) atTop (𝓝 0) :=
    h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hcpos)
  have h3 : Tendsto (fun m : ℕ => (m : ℝ) * (2 * Real.exp (-(ε ^ 2 * m / 2)))) atTop (𝓝 0) := by
    have := h2.const_mul (2 / c)
    rw [mul_zero] at this
    refine this.congr (fun m => ?_)
    have : ε ^ 2 * (m : ℝ) / 2 = c * m := by rw [hc]; ring
    rw [this]
    field_simp
  apply squeeze_zero' (Eventually.of_forall (fun n => measureReal_nonneg)) _ h3
  rw [eventually_atTop]
  refine ⟨⌈1 / ε⌉₊ + 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnε : 1 ≤ ε * n := by
    have h : 1 / ε ≤ (n : ℝ) := by
      calc 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ n := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ n)
    rw [div_le_iff₀ hε] at h
    linarith
  exact fixed_n (P n) hn2 hε hnε (U n) (hind n) (hunif n)

