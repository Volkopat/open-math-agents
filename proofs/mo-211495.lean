import OMAStatements.S_mo_211495

open Filter Set MeasureTheory
open scoped Topology
open OMA.S_mo_211495

private lemma ofReal_le_eVariationOn {f : ℝ → ℝ} {a b p q M : ℝ}
    (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (hpq : p ≤ q) (hM : 0 ≤ M)
    (hfp : f p = 0) (hfq : f q = M) :
    ENNReal.ofReal M ≤ eVariationOn f (Icc a b) := by
  let u : ℕ → ℝ := fun i => if i = 0 then p else q
  have hu : Monotone u := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j
        exact le_rfl
      · simpa [u, hj] using hpq
    · have hj : j ≠ 0 := by omega
      simp [u, hi, hj]
  have hus : ∀ i, u i ∈ Icc a b := by
    intro i
    by_cases hi : i = 0
    · simpa [u, hi] using hp
    · simpa [u, hi] using hq
  unfold eVariationOn
  refine le_iSup_of_le ⟨1, u, hu, hus⟩ ?_
  simp [u, hfp, hfq, edist_dist, Real.dist_eq, abs_of_nonneg hM]

theorem OMA.solution : type_of% @OMA.S_mo_211495.main := by
  classical
  intro f a b x₀ _ _ _ _ _ hx₀ _ G hG
  rcases hx₀ with ⟨hax, hxb⟩
  let r : ℝ := min (x₀ - a) (b - x₀)
  have hr : 0 < r := by
    exact lt_min (sub_pos.mpr hax) (sub_pos.mpr hxb)
  have hra : r ≤ x₀ - a := by
    exact min_le_left _ _
  have hrb : r ≤ b - x₀ := by
    exact min_le_right _ _
  let t : ℕ → ℝ := fun N => r / ((N : ℝ) + 1)
  have hden (N : ℕ) : (0 : ℝ) < (N : ℝ) + 1 := by
    positivity
  have htpos (N : ℕ) : 0 < t N := by
    exact div_pos hr (hden N)
  have htr (N : ℕ) : t N ≤ r := by
    change r / ((N : ℝ) + 1) ≤ r
    apply (div_le_iff₀ (hden N)).2
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith [mul_nonneg hr.le hN]
  have hp_mem (N : ℕ) : x₀ - t N ∈ Icc a b := by
    have ht := htr N
    have ht0 := (htpos N).le
    exact ⟨by linarith, by linarith⟩
  have hq_mem (N : ℕ) : x₀ + t N ∈ Icc a b := by
    have ht := htr N
    have ht0 := (htpos N).le
    exact ⟨by linarith, by linarith⟩
  have hpq (N : ℕ) : x₀ - t N < x₀ + t N := by
    linarith [htpos N]
  have hden_top : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden_top
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [t, div_eq_mul_inv, mul_zero] using hinv.const_mul r
  have hp : Tendsto (fun N : ℕ => x₀ - t N) atTop (𝓝 x₀) := by
    simpa using tendsto_const_nhds.sub ht
  have hq : Tendsto (fun N : ℕ => x₀ + t N) atTop (𝓝 x₀) := by
    simpa using tendsto_const_nhds.add ht
  have hp0 : ∀ N, x₀ - t N ≠ x₀ := by
    intro N
    have hlt : x₀ - t N < x₀ := by
      linarith [htpos N]
    exact hlt.ne
  have hq0 : ∀ N, x₀ + t N ≠ x₀ := by
    intro N
    have hlt : x₀ < x₀ + t N := by
      linarith [htpos N]
    exact hlt.ne'
  have eventually_ne (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 x₀))
      (hu0 : ∀ N, u N ≠ x₀) (x : ℝ) : ∀ᶠ N in atTop, u N ≠ x := by
    by_cases hx : x = x₀
    · subst x
      exact Filter.Eventually.of_forall hu0
    · have hmem : x₀ ∈ ({x}ᶜ : Set ℝ) := by
        simpa using (Ne.symm hx)
      filter_upwards [hu.eventually (isOpen_compl_singleton.mem_nhds hmem)] with N hN
      simpa only [mem_compl_iff, mem_singleton_iff] using hN
  let H : (N : ℕ) → (Fin (2 * N + 1) → ℂ) → ℝ → ℝ := fun N d x =>
    if x₀ - t N = x then 0
    else if x₀ + t N = x then (N : ℝ)
    else G N d x
  have hHG : ∀ x, ∀ᶠ N in atTop, ∀ d, H N d x = G N d x := by
    intro x
    filter_upwards [eventually_ne (fun N => x₀ - t N) hp hp0 x,
      eventually_ne (fun N => x₀ + t N) hq hq0 x] with N hNp hNq
    intro d
    simp [H, hNp, hNq]
  have hHpoint : ∀ x, Tendsto (fun N => H N (data f N) x) atTop (𝓝 (f x)) := by
    intro x
    refine (tendsto_congr' ?_).2 (hG x)
    filter_upwards [hHG x] with N hN
    exact hN (data f N)
  have hHp (N : ℕ) (d : Fin (2 * N + 1) → ℂ) :
      H N d (x₀ - t N) = 0 := by
    simp [H]
  have hHq (N : ℕ) (d : Fin (2 * N + 1) → ℂ) :
      H N d (x₀ + t N) = (N : ℝ) := by
    simp [H, (hpq N).ne]
  have hvar (N : ℕ) :
      (N : ENNReal) ≤ eVariationOn (H N (data f N)) (Icc a b) := by
    have h := ofReal_le_eVariationOn
      (f := H N (data f N)) (a := a) (b := b)
      (p := x₀ - t N) (q := x₀ + t N) (M := (N : ℝ))
      (hp_mem N) (hq_mem N) (hpq N).le (Nat.cast_nonneg N)
      (hHp N (data f N)) (hHq N (data f N))
    simpa using h
  refine ⟨H, hHG, hHpoint, ?_⟩
  refine ENNReal.tendsto_nhds_top (fun M => ?_)
  filter_upwards [eventually_gt_atTop M] with N hN
  have hMN : (M : ENNReal) < (N : ENNReal) := by
    exact_mod_cast hN
  exact hMN.trans_le (hvar N)
