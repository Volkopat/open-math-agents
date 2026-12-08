import OMAStatements.S_mo_128276

open OMA.S_mo_128276 MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

noncomputable section

def dl128 (n : ℕ) : ℝ≥0 := ((2 : ℝ≥0) ^ n)⁻¹

def GoodP128 (n : ℕ) (g : ℝ≥0 → ℝ) : Prop :=
  ∀ k < 2 ^ n, |g (((k + 1 : ℕ) : ℝ≥0) * dl128 n) - g ((k : ℝ≥0) * dl128 n)| ≤
    Real.sqrt (dl128 n)

lemma dl128_pos (n : ℕ) : 0 < dl128 n := by
  unfold dl128
  positivity

lemma dl128_coe (n : ℕ) : ((dl128 n : ℝ≥0) : ℝ) = ((2 : ℝ) ^ n)⁻¹ := by
  simp [dl128]

lemma isClosed_goodC128 (n : ℕ) : IsClosed {f : C(ℝ≥0, ℝ) | GoodP128 n f} := by
  have : {f : C(ℝ≥0, ℝ) | GoodP128 n f} = ⋂ k ∈ Finset.range (2 ^ n),
      {f : C(ℝ≥0, ℝ) | |f (((k + 1 : ℕ) : ℝ≥0) * dl128 n) - f ((k : ℝ≥0) * dl128 n)| ≤
        Real.sqrt (dl128 n)} := by
    ext f
    simp [GoodP128]
  rw [this]
  refine isClosed_biInter fun k _ => isClosed_le ?_ continuous_const
  exact ((continuous_eval_const _).sub (continuous_eval_const _)).abs

def Eset128 : Set C(ℝ≥0, ℝ) := {f | ∀ N, ∃ n ≥ N, ¬ GoodP128 n f}

lemma measurable_E128 : MeasurableSet[borel C(ℝ≥0, ℝ)] Eset128 := by
  let _ : MeasurableSpace C(ℝ≥0, ℝ) := borel _
  have : BorelSpace C(ℝ≥0, ℝ) := ⟨rfl⟩
  have : Eset128 = ⋂ N : ℕ, ⋃ n ∈ Set.Ici N, {f : C(ℝ≥0, ℝ) | GoodP128 n f}ᶜ := by
    ext f
    simp [Eset128]
  rw [this]
  exact MeasurableSet.iInter fun N => MeasurableSet.biUnion (Set.to_countable _)
    fun n _ => (isClosed_goodC128 n).measurableSet.compl

lemma not_C1_128 {f : C(ℝ≥0, ℝ)} (hf : f ∈ Eset128) : ¬ IsC1Path f := by
  intro hc
  have hd : DifferentiableOn ℝ (fun x : ℝ => f x.toNNReal) (Set.Ici 0) :=
    hc.differentiableOn (by norm_num)
  have hcont : ContinuousOn (derivWithin (fun x : ℝ => f x.toNNReal) (Set.Ici 0)) (Set.Ici 0) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hcont.mono Set.Icc_subset_Ici_self)
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 (by simp))
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f y.toNNReal - f x.toNNReal| ≤ C * |y - x| := by
    intro x hx y hy
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => f x.toNNReal) (f' := derivWithin (fun x : ℝ => f x.toNNReal) (Set.Ici 0))
      (s := Set.Icc (0 : ℝ) 1) (C := C)
      (fun z hz => ((hd z (Set.Icc_subset_Ici_self hz)).hasDerivWithinAt).mono
        Set.Icc_subset_Ici_self) hC (convex_Icc 0 1) hx hy
    simpa [Real.norm_eq_abs] using this
  obtain ⟨n, hn, hnot⟩ := hf ⌈C ^ 2⌉₊
  unfold GoodP128 at hnot
  push Not at hnot
  obtain ⟨k, hk, hbad⟩ := hnot
  have hδ : (0 : ℝ) < ((dl128 n : ℝ≥0) : ℝ) := by exact_mod_cast dl128_pos n
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hkk : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk
  have hb : (((k : ℝ≥0) * dl128 n : ℝ≥0) : ℝ) = (k : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    simp [dl128_coe]
  have ha : ((((k + 1 : ℕ) : ℝ≥0) * dl128 n : ℝ≥0) : ℝ) = ((k : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹ := by
    simp [dl128_coe]
  have hbmem : (((k : ℝ≥0) * dl128 n : ℝ≥0) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hb]
    constructor
    · positivity
    · rw [← div_eq_mul_inv, div_le_one h2n]
      linarith
  have hamem : ((((k + 1 : ℕ) : ℝ≥0) * dl128 n : ℝ≥0) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ha]
    constructor
    · positivity
    · rw [← div_eq_mul_inv, div_le_one h2n]
      exact hkk
  have key := hlip _ hbmem _ hamem
  rw [Real.toNNReal_coe, Real.toNNReal_coe] at key
  have hdiff : |((((k + 1 : ℕ) : ℝ≥0) * dl128 n : ℝ≥0) : ℝ) -
      (((k : ℝ≥0) * dl128 n : ℝ≥0) : ℝ)| = ((dl128 n : ℝ≥0) : ℝ) := by
    rw [ha, hb, dl128_coe]
    have : ((k : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹ - (k : ℝ) * ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
      ring
    rw [this, abs_of_pos (by positivity)]
  rw [hdiff] at key
  have h3 := lt_of_lt_of_le hbad key
  set s := Real.sqrt ((dl128 n : ℝ≥0) : ℝ) with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hδ
  have hss : s * s = ((dl128 n : ℝ≥0) : ℝ) := Real.mul_self_sqrt hδ.le
  have h4 : 1 < C * s := by
    by_contra hcon
    push Not at hcon
    have : C * ((dl128 n : ℝ≥0) : ℝ) ≤ s := by
      rw [← hss]
      nlinarith
    linarith
  have h5 : 1 < C ^ 2 * ((dl128 n : ℝ≥0) : ℝ) := by
    rw [← hss]
    nlinarith
  have h6 : C ^ 2 ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have h7 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  rw [dl128_coe] at h5
  have h8 : C ^ 2 * ((2 : ℝ) ^ n)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one h2n]
    linarith
  linarith

lemma gauss_scale128 (n : ℕ) :
    gaussianReal 0 (dl128 n) (Set.Icc (-Real.sqrt (dl128 n)) (Real.sqrt (dl128 n))) =
      gaussianReal 0 1 (Set.Icc (-1) 1) := by
  have hδ : (0 : ℝ) < ((dl128 n : ℝ≥0) : ℝ) := by exact_mod_cast dl128_pos n
  have hspos : 0 < Real.sqrt ((dl128 n : ℝ≥0) : ℝ) := Real.sqrt_pos.2 hδ
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt (dl128 n))
  have hv : (NNReal.mk (Real.sqrt (dl128 n) ^ 2) (sq_nonneg _) * 1 : ℝ≥0) = dl128 n := by
    apply NNReal.eq
    simp [Real.sq_sqrt hδ.le]
  rw [hv, mul_zero] at h
  rw [← h, Measure.map_apply (measurable_const_mul _) measurableSet_Icc]
  congr 1
  rw [Set.preimage_const_mul_Icc₀ _ _ hspos]
  rw [neg_div, div_self hspos.ne']

lemma p_lt_one128 : gaussianReal 0 1 (Set.Icc (-1) 1) < 1 := by
  have hac := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hne : gaussianReal 0 1 (Set.Icc (-1 : ℝ) 1)ᶜ ≠ 0 := by
    intro h0
    have := hac h0
    have h1 : volume (Set.Icc (-1 : ℝ) 1)ᶜ = ⊤ := by
      have : (Set.Icc (-1 : ℝ) 1)ᶜ ⊇ Set.Ioi 1 := by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le]
        intro _
        exact hx
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞) = volume (Set.Ioi (1 : ℝ)) := by simp
        _ ≤ _ := measure_mono this
    rw [h1] at this
    exact ENNReal.top_ne_zero this
  have hcomp := prob_compl_eq_one_sub (μ := gaussianReal 0 1) (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
  rw [hcomp] at hne
  exact tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 hne)

lemma prob_good128 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (n : ℕ) :
    P {ω | GoodP128 n (B · ω)} = (gaussianReal 0 1 (Set.Icc (-1) 1)) ^ (2 ^ n) := by
  set t : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * dl128 n with ht
  have htm : Monotone t := fun a b hab => by
    simp only [ht]
    exact mul_le_mul_left (Nat.cast_le.2 hab) _
  have hind := hB.toIsPreBrownianReal.hasIndepIncrements.nat htm
  have hset : {ω | GoodP128 n (B · ω)} = ⋂ i ∈ Finset.range (2 ^ n),
      (fun ω => B (t (i + 1)) ω - B (t i) ω) ⁻¹' Set.Icc (-Real.sqrt (dl128 n))
        (Real.sqrt (dl128 n)) := by
    ext ω
    simp [GoodP128, abs_le, ht]
  rw [hset]
  rw [hind.measure_inter_preimage_eq_mul (Finset.range (2 ^ n))
    (sets := fun _ => Set.Icc (-Real.sqrt (dl128 n)) (Real.sqrt (dl128 n)))
    (fun _ _ => measurableSet_Icc)]
  rw [Finset.prod_congr rfl (g := fun _ => gaussianReal 0 1 (Set.Icc (-1) 1))]
  · simp
  · intro i _
    have hl := hB.toIsPreBrownianReal.hasLaw_sub (t (i + 1)) (t i)
    have hnd : nndist (t (i + 1)).1 (t i).1 = dl128 n := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq]
      change |((t (i + 1) : ℝ≥0) : ℝ) - ((t i : ℝ≥0) : ℝ)| = _
      simp only [ht]
      push_cast
      rw [dl128_coe]
      have : ((i : ℝ) + 1) * ((2 : ℝ) ^ n)⁻¹ - (i : ℝ) * ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
        ring
      rw [this, abs_of_pos (by positivity)]
    rw [hnd] at hl
    have := hl.measure_eq (p := fun x => x ∈ Set.Icc (-Real.sqrt (dl128 n)) (Real.sqrt (dl128 n)))
      measurableSet_Icc
    rw [← gauss_scale128 n]
    exact this

lemma ae_not_good128 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ N, ∃ n ≥ N, ¬ GoodP128 n (B · ω) := by
  have hp := p_lt_one128
  have hsum : ∑' n : ℕ, P {ω | GoodP128 n (B · ω)} ≠ ∞ := by
    simp_rw [prob_good128 hB]
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_)
      (?_ : ∑' n : ℕ, (gaussianReal 0 1 (Set.Icc (-1) 1)) ^ n < ⊤))
    · exact pow_le_pow_of_le_one zero_le hp.le (Nat.lt_two_pow_self).le
    · rw [ENNReal.tsum_geometric]
      refine ENNReal.inv_lt_top.2 ?_
      exact tsub_pos_of_lt hp
  have h0 := measure_limsup_atTop_eq_zero (μ := P) (s := fun n => {ω | GoodP128 n (B · ω)}) hsum
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
  rw [mem_limsup_iff_frequently_mem] at hω
  have : ∀ᶠ n in atTop, ¬ GoodP128 n (B · ω) := by
    simpa [Filter.Frequently] using hω
  intro N
  obtain ⟨n, hn1, hn2⟩ := (this.and (eventually_ge_atTop N)).exists
  exact ⟨n, hn2, hn1⟩

theorem OMA.solution : type_of% @OMA.S_mo_128276.main := by
  intro Ω mΩ P hP B hB
  refine ⟨Eset128, ∅, measurable_E128, isClosed_empty, ?_, ?_⟩
  · intro f hf hc
    exact absurd hc (not_C1_128 hf)
  · have h1 : P {ω | ∃ f ∈ (∅ : Set C(ℝ≥0, ℝ)), ∀ t, B t ω = f t} = 0 := by simp
    rw [h1]
    by_contra hcon
    have h0 : P {ω | ∃ f ∈ Eset128, ∀ t, B t ω = f t} = 0 := by
      simpa using hcon
    have hae : ∀ᵐ ω ∂P, False := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hB.cont, ae_not_good128 hB]
        with ω h1 h2 h3
      exact h1 ⟨⟨fun t => B t ω, h2⟩, h3, fun t => rfl⟩
    have := (ae_iff.1 hae)
    simp at this

end
