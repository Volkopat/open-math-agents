import OMAStatements.S_mo_136511

open OMA.S_mo_136511
open MeasureTheory Set
open scoped ENNReal

namespace OMA.H136511

noncomputable def phi (N : ℕ) (m : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨min ((m : ℝ) / N) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩

noncomputable def S {X : Type} [MetricSpace X] (f : Icc (0 : ℝ) 1 → X) (N : ℕ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.range N, edist (f (phi N (m + 1))) (f (phi N m))

lemma sum_le_S {X : Type} [MetricSpace X] (f : Icc (0 : ℝ) 1 → X) (N : ℕ) (j : ℕ → ℕ)
    (hj : Monotone j) (hjN : ∀ i, j i ≤ N) (n : ℕ) :
    ∑ i ∈ Finset.range n, edist (f (phi N (j (i + 1)))) (f (phi N (j i))) ≤ S f N := by
  have key : ∀ n, ∑ i ∈ Finset.range n, edist (f (phi N (j (i + 1)))) (f (phi N (j i))) ≤
      ∑ m ∈ Finset.Ico (j 0) (j n), edist (f (phi N m)) (f (phi N (m + 1))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : edist (f (phi N (j (n + 1)))) (f (phi N (j n))) ≤
          ∑ m ∈ Finset.Ico (j n) (j (n + 1)), edist (f (phi N m)) (f (phi N (m + 1))) := by
        rw [edist_comm]
        exact edist_le_Ico_sum_edist (fun m => f (phi N m)) (hj (Nat.le_succ n))
      calc _ ≤ _ := add_le_add ih h1
        _ = _ := Finset.sum_Ico_consecutive _ (hj (Nat.zero_le n)) (hj (Nat.le_succ n))
  refine (key n).trans ?_
  unfold S
  calc _ ≤ ∑ m ∈ Finset.range N, edist (f (phi N m)) (f (phi N (m + 1))) := by
        apply Finset.sum_le_sum_of_subset
        intro m hm
        rw [Finset.mem_Ico] at hm
        rw [Finset.mem_range]
        exact lt_of_lt_of_le hm.2 (hjN n)
    _ = _ := by
        apply Finset.sum_congr rfl
        intro m _
        exact edist_comm _ _

lemma phi_mono (N : ℕ) : Monotone (phi N) := by
  intro a b hab
  show min ((a : ℝ) / N) 1 ≤ min ((b : ℝ) / N) 1
  apply min_le_min_right
  exact div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)

lemma S_mono {X : Type} [MetricSpace X] (f : Icc (0 : ℝ) 1 → X) (k : ℕ) :
    S f (2 ^ k) ≤ S f (2 ^ (k + 1)) := by
  have h := sum_le_S f (2 ^ (k + 1)) (fun i => min (2 * i) (2 ^ (k + 1)))
    (fun a b hab => min_le_min_right _ (by omega)) (fun i => min_le_right _ _) (2 ^ k)
  have hphi : ∀ m, m ≤ 2 ^ k → phi (2 ^ k) m = phi (2 ^ (k + 1)) (min (2 * m) (2 ^ (k + 1))) := by
    intro m hm
    have : min (2 * m) (2 ^ (k + 1)) = 2 * m := by
      rw [pow_succ]; omega
    rw [this]
    apply Subtype.ext
    show min ((m : ℝ) / ((2 ^ k : ℕ) : ℝ)) 1 = min (((2 * m : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) 1
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  unfold S
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hphi i (by omega), hphi (i + 1) (by omega)]

lemma phi_tendsto (t : Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun k : ℕ => phi (2 ^ k) ⌊((2 ^ k : ℕ) : ℝ) * (t : ℝ)⌋₊) Filter.atTop
      (nhds t) := by
  rw [tendsto_subtype_rng]
  have hlow : Filter.Tendsto (fun k : ℕ => (t : ℝ) - (1 / 2) ^ k) Filter.atTop (nhds (t : ℝ)) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
  · intro k
    have hN : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have h1 : ((2 : ℝ) ^ k) * (t : ℝ) - 1 ≤ (⌊((2 ^ k : ℕ) : ℝ) * (t : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (((2 ^ k : ℕ) : ℝ) * (t : ℝ))
      push_cast at this ⊢
      linarith
    show (t : ℝ) - (1 / 2) ^ k ≤ min ((⌊((2 ^ k : ℕ) : ℝ) * (t : ℝ)⌋₊ : ℝ) / ((2 ^ k : ℕ) : ℝ)) 1
    apply le_min
    · rw [le_div_iff₀ hN]
      push_cast
      have : ((1 / 2 : ℝ) ^ k) * (2 ^ k) = 1 := by
        rw [← mul_pow]; norm_num
      push_cast at h1
      nlinarith
    · have := t.2.2
      have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      linarith [t.2.2]
  · intro k
    have hN : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    show min ((⌊((2 ^ k : ℕ) : ℝ) * (t : ℝ)⌋₊ : ℝ) / ((2 ^ k : ℕ) : ℝ)) 1 ≤ (t : ℝ)
    refine le_trans (min_le_left _ _) ?_
    rw [div_le_iff₀ hN]
    have := Nat.floor_le (mul_nonneg hN.le t.2.1)
    linarith

lemma var_eq {X : Type} [MetricSpace X] (f : Icc (0 : ℝ) 1 → X) (hf : Continuous f) :
    eVariationOn f univ = ⨆ k : ℕ, S f (2 ^ k) := by
  apply le_antisymm
  · refine iSup_le fun p => ?_
    obtain ⟨n, u, hu, -⟩ := p
    show ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤ _
    have hlim : Filter.Tendsto (fun k : ℕ => ∑ i ∈ Finset.range n,
        edist (f (phi (2 ^ k) ⌊((2 ^ k : ℕ) : ℝ) * ((u (i + 1) : Icc (0 : ℝ) 1) : ℝ)⌋₊))
          (f (phi (2 ^ k) ⌊((2 ^ k : ℕ) : ℝ) * ((u i : Icc (0 : ℝ) 1) : ℝ)⌋₊)))
        Filter.atTop (nhds (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)))) := by
      apply tendsto_finsetSum
      intro i _
      exact Filter.Tendsto.edist (hf.continuousAt.tendsto.comp (phi_tendsto _))
        (hf.continuousAt.tendsto.comp (phi_tendsto _))
    refine le_of_tendsto' hlim fun k => ?_
    refine le_trans ?_ (le_iSup _ k)
    apply sum_le_S f (2 ^ k) (fun i => ⌊((2 ^ k : ℕ) : ℝ) * ((u i : Icc (0 : ℝ) 1) : ℝ)⌋₊)
    · intro a b hab
      apply Nat.floor_mono
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hu hab
    · intro i
      apply Nat.floor_le_of_le
      have := (u i).2.2
      have h2 : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by positivity
      nlinarith
  · refine iSup_le fun k => ?_
    refine le_iSup_of_le (⟨2 ^ k, ⟨phi (2 ^ k), phi_mono _, fun _ => mem_univ _⟩⟩ :
      ℕ × { u : ℕ → Icc (0 : ℝ) 1 // Monotone u ∧ ∀ i, u i ∈ (univ : Set (Icc (0 : ℝ) 1)) }) ?_
    exact le_rfl

noncomputable def dy (k : ℕ) : OMA.S_mo_136511.Partition (2 ^ k) :=
  ⟨fun j => phi (2 ^ k) j, fun _ _ hab => phi_mono (2 ^ k) (Fin.le_def.mp hab)⟩

end OMA.H136511

open OMA.H136511 in
theorem OMA.solution : type_of% @OMA.S_mo_136511.main := by
  intro G X _ _ _ _ μ T γ hT hγ
  have hfc : ∀ g, Continuous (T g ∘ γ) := fun g =>
    hT.comp (continuous_const.prodMk hγ)
  have hmeas : ∀ a b : Time, Measurable (fun g => edist (T g (γ a)) (T g (γ b))) := by
    intro a b
    apply Continuous.measurable
    exact Continuous.edist (hT.comp (continuous_id.prodMk continuous_const))
      (hT.comp (continuous_id.prodMk continuous_const))
  have hSm : ∀ N, Measurable (fun g => S (T g ∘ γ) N) := by
    intro N
    unfold S
    exact Finset.measurable_sum _ fun m _ => hmeas _ _
  have hmono : Monotone (fun (k : ℕ) g => S (T g ∘ γ) (2 ^ k)) :=
    monotone_nat_of_le_succ fun k g => S_mono (T g ∘ γ) k
  have hint : ∀ k, ∫⁻ g, S (T g ∘ γ) (2 ^ k) ∂μ =
      partitionSum (fun a b ↦ ∫⁻ g, edist (T g (γ a)) (T g (γ b)) ∂μ) (2 ^ k)
        (dy k) := by
    intro k
    unfold S partitionSum
    simp only [Function.comp_apply]
    rw [lintegral_finsetSum _ fun m _ => hmeas _ _]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have e1 : atIndex (dy k :
        OMA.S_mo_136511.Partition (2 ^ k)) (i + 1) = phi (2 ^ k) (i + 1) := by
      have h : min (i + 1) (2 ^ k) = i + 1 := Nat.min_eq_left (by omega)
      show phi (2 ^ k) (min (i + 1) (2 ^ k)) = _
      rw [h]
    have e2 : atIndex (dy k :
        OMA.S_mo_136511.Partition (2 ^ k)) i = phi (2 ^ k) i := by
      have h : min i (2 ^ k) = i := Nat.min_eq_left (by omega)
      show phi (2 ^ k) (min i (2 ^ k)) = _
      rw [h]
    rw [e1, e2]
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun u => ?_
    unfold partitionSum
    rw [← lintegral_finsetSum _ fun m _ => hmeas _ _]
    apply lintegral_mono
    intro g
    exact eVariationOn.sum_le
      (fun a b hab => u.2 (Fin.clamp_monotone hab)) (fun _ => mem_univ _)
  · have : ∀ g, eVariationOn (T g ∘ γ) univ = ⨆ k : ℕ, S (T g ∘ γ) (2 ^ k) :=
      fun g => var_eq _ (hfc g)
    simp_rw [this]
    rw [lintegral_iSup (fun k => hSm (2 ^ k)) hmono]
    refine iSup_le fun k => ?_
    rw [hint k]
    exact le_iSup₂ (f := fun (n : ℕ) (u : OMA.S_mo_136511.Partition n) => partitionSum _ n u) (2 ^ k) _
