import OMAStatements.S_mo_233773

open OMA.S_mo_233773 Filter Topology

section MDP

variable {S A : Type} [Fintype S] [Fintype A] (P : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)

lemma mdp_mono (pi : S → A → ℝ) (hpi : IsPol pi) (hP0 : ∀ s a s', 0 ≤ P s a s') (hγ : 0 ≤ γ)
    {w w' : S → ℝ} (h : ∀ s, w s ≤ w' s) (s : S) :
    step P r γ pi w s ≤ step P r γ pi w' s := by
  unfold step
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ ((hpi s).1 a)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hγ
  apply Finset.sum_le_sum
  intro s' _
  exact mul_le_mul_of_nonneg_left (h s') (hP0 s a s')

lemma mdp_shift (hP1 : ∀ s a, ∑ s', P s a s' = 1) (pi : S → A → ℝ) (hpi : IsPol pi)
    (w : S → ℝ) (c : ℝ) (s : S) :
    step P r γ pi (fun s => w s + c) s = step P r γ pi w s + γ * c := by
  unfold step
  have h1 : ∀ a, ∑ s', P s a s' * (w s' + c) = ∑ s', P s a s' * w s' + c := by
    intro a
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP1, one_mul]
  have h2 : ∑ a, pi s a * (r s a + γ * ∑ s', P s a s' * (w s' + c)) =
      ∑ a, pi s a * (r s a + γ * ∑ s', P s a s' * w s') + ∑ a, pi s a * (γ * c) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [h1]
    ring
  rw [h2, ← Finset.sum_mul, (hpi s).2, one_mul]

lemma mdp_lip (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ : 0 ≤ γ)
    (pi : S → A → ℝ) (hpi : IsPol pi) {w w' : S → ℝ} {c : ℝ}
    (h : ∀ s, |w s - w' s| ≤ c) (s : S) :
    |step P r γ pi w s - step P r γ pi w' s| ≤ γ * c := by
  have hc : ∀ s, w s ≤ (fun s => w' s + c) s := fun s => by
    have := (abs_le.1 (h s)).2
    simp only
    linarith
  have hc' : ∀ s, w' s ≤ (fun s => w s + c) s := fun s => by
    have := (abs_le.1 (h s)).1
    simp only
    linarith
  have e1 := mdp_mono P r γ pi hpi hP0 hγ hc s
  have e2 := mdp_mono P r γ pi hpi hP0 hγ hc' s
  rw [mdp_shift P r γ hP1 pi hpi] at e1 e2
  rw [abs_le]
  constructor <;> linarith

lemma mdp_iter (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1) (hγ : 0 ≤ γ)
    (pi : S → A → ℝ) (hpi : IsPol pi) (n : ℕ) {w w' : S → ℝ} {c : ℝ}
    (h : ∀ s, |w s - w' s| ≤ c) :
    ∀ s, |(step P r γ pi)^[n] w s - (step P r γ pi)^[n] w' s| ≤ γ ^ n * c := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro s
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have := mdp_lip P r γ hP0 hP1 hγ pi hpi ih s
    calc _ ≤ γ * (γ ^ n * c) := this
      _ = γ ^ (n + 1) * c := by ring

lemma mdp_tendsto (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (pi : S → A → ℝ) (hpi : IsPol pi) (w : S → ℝ) (s : S) :
    Tendsto (fun n : ℕ => (step P r γ pi)^[n] w s) atTop (𝓝 (Val P r γ pi s)) := by
  have hex : ∀ s, ∃ L, Tendsto (fun n : ℕ => (step P r γ pi)^[n] (fun _ => (0 : ℝ)) s)
      atTop (𝓝 L) := by
    intro s
    set c0 := ∑ s, |step P r γ pi (fun _ => (0 : ℝ)) s| with hc0
    have hb : ∀ s, |step P r γ pi (fun _ => (0 : ℝ)) s - (fun _ => (0 : ℝ)) s| ≤ c0 := by
      intro s
      simp only [sub_zero]
      exact Finset.single_le_sum (f := fun s => |step P r γ pi (fun _ => (0 : ℝ)) s|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
    have hcs : CauchySeq (fun n : ℕ => (step P r γ pi)^[n] (fun _ => (0 : ℝ)) s) := by
      apply cauchySeq_of_le_geometric γ c0 hγ1
      intro n
      have := mdp_iter P r γ hP0 hP1 hγ0 pi hpi n hb s
      rw [← Function.iterate_succ_apply] at this
      rw [Real.dist_eq]
      calc _ = |(step P r γ pi)^[n.succ] (fun _ => (0 : ℝ)) s -
            (step P r γ pi)^[n] (fun _ => (0 : ℝ)) s| := by rw [abs_sub_comm]
        _ ≤ γ ^ n * c0 := this
        _ = c0 * γ ^ n := by ring
    exact cauchySeq_tendsto_of_complete hcs
  have hlim : Tendsto (fun n : ℕ => (step P r γ pi)^[n] (fun _ => (0 : ℝ)) s) atTop
      (𝓝 (Val P r γ pi s)) := tendsto_nhds_limUnder (hex s)
  set cw := ∑ s, |w s| with hcw
  have hb : ∀ s, |w s - (fun _ => (0 : ℝ)) s| ≤ cw := by
    intro s
    simp only [sub_zero]
    exact Finset.single_le_sum (f := fun s => |w s|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  have h0 : Tendsto (fun n : ℕ => (step P r γ pi)^[n] w s -
      (step P r γ pi)^[n] (fun _ => (0 : ℝ)) s) atTop (𝓝 0) := by
    have hg : Tendsto (fun n : ℕ => γ ^ n * cw) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const cw
    refine squeeze_zero_norm (fun n => ?_) hg
    rw [Real.norm_eq_abs]
    exact mdp_iter P r γ hP0 hP1 hγ0 pi hpi n hb s
  have := h0.add hlim
  rw [zero_add] at this
  exact this.congr (fun n => by ring)

lemma mdp_fixed (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (pi : S → A → ℝ) (hpi : IsPol pi) (s : S) :
    step P r γ pi (Val P r γ pi) s = Val P r γ pi s := by
  have ht := fun s' => mdp_tendsto P r γ hP0 hP1 hγ0 hγ1 pi hpi (fun _ => (0 : ℝ)) s'
  have h1 : Tendsto (fun n : ℕ => step P r γ pi
      ((step P r γ pi)^[n] (fun _ => (0 : ℝ))) s) atTop (𝓝 (step P r γ pi (Val P r γ pi) s)) := by
    unfold step
    refine tendsto_finsetSum _ (fun a _ => Tendsto.const_mul _ (Tendsto.const_add _
      (Tendsto.const_mul _ (tendsto_finsetSum _ (fun s' _ => Tendsto.const_mul _ (ht s'))))))
  have h2 : Tendsto (fun n : ℕ => step P r γ pi
      ((step P r γ pi)^[n] (fun _ => (0 : ℝ))) s) atTop (𝓝 (Val P r γ pi s)) := by
    have := (tendsto_add_atTop_iff_nat 1).2 (ht s)
    refine this.congr (fun n => ?_)
    rw [Function.iterate_succ_apply']
  exact tendsto_nhds_unique h1 h2

lemma mdp_unique (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (pi : S → A → ℝ) (hpi : IsPol pi) (w : S → ℝ)
    (hw : ∀ s, step P r γ pi w s = w s) (s : S) : Val P r γ pi s = w s := by
  have hfix : (step P r γ pi)^[0] w = w := rfl
  have hall : ∀ n : ℕ, (step P r γ pi)^[n] w = w := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext s
      exact hw s
  have := mdp_tendsto P r γ hP0 hP1 hγ0 hγ1 pi hpi w s
  simp only [hall] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds)

lemma mdp_ge_val (hP0 : ∀ s a s', 0 ≤ P s a s') (hP1 : ∀ s a, ∑ s', P s a s' = 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (pi : S → A → ℝ) (hpi : IsPol pi) (w : S → ℝ)
    (hw : ∀ s, w s ≤ step P r γ pi w s) (s : S) : w s ≤ Val P r γ pi s := by
  have hall : ∀ n : ℕ, ∀ s, w s ≤ (step P r γ pi)^[n] w s := by
    intro n
    induction n with
    | zero => intro s; exact le_rfl
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply']
      exact le_trans (hw s) (mdp_mono P r γ pi hpi hP0 hγ0 ih s)
  exact ge_of_tendsto (mdp_tendsto P r γ hP0 hP1 hγ0 hγ1 pi hpi w s)
    (Eventually.of_forall (fun n => hall n s))

end MDP

theorem OMA.solution : type_of% @OMA.S_mo_233773.main := by
  intro S A _ _ _ P r γ hP0 hP1 hγ0 hγ1 pi hopt
  classical
  obtain ⟨hpi, hmax⟩ := hopt
  obtain ⟨v, hv⟩ : ∃ v : S → ℝ, v = Val P r γ pi := ⟨_, rfl⟩
  have hfix : ∀ s, step P r γ pi v s = v s := by
    intro s
    rw [hv]
    exact mdp_fixed P r γ hP0 hP1 hγ0 hγ1 pi hpi s
  have hQ : ∀ s0 a0, r s0 a0 + γ * ∑ s', P s0 a0 s' * v s' ≤ v s0 := by
    intro s0 a0
    by_contra hlt
    push Not at hlt
    obtain ⟨σ, hσ⟩ : ∃ σ : S → A → ℝ, ∀ s a,
        σ s a = if s = s0 then (if a = a0 then 1 else 0) else pi s a := ⟨_, fun _ _ => rfl⟩
    have hpol : IsPol σ := by
      intro s
      by_cases hs : s = s0
      · refine ⟨fun a => ?_, ?_⟩
        · rw [hσ]
          split_ifs <;> norm_num
        · simp [hσ, hs]
      · refine ⟨fun a => ?_, ?_⟩
        · rw [hσ]
          simp only [hs, if_false]
          exact (hpi s).1 a
        · simp only [hσ, hs, if_false]
          exact (hpi s).2
    have h0 : step P r γ σ v s0 = r s0 a0 + γ * ∑ s', P s0 a0 s' * v s' := by
      unfold step
      simp [hσ]
    have h1 : ∀ s, v s ≤ step P r γ σ v s := by
      intro s
      by_cases hs : s = s0
      · subst hs
        rw [h0]
        exact hlt.le
      · have : step P r γ σ v s = step P r γ pi v s := by
          unfold step
          simp only [hσ, hs, if_false]
        rw [this, hfix]
    have h2 := mdp_ge_val P r γ hP0 hP1 hγ0 hγ1 σ hpol v h1
    have h4 : step P r γ σ v s0 ≤ step P r γ σ (Val P r γ σ) s0 :=
      mdp_mono P r γ σ hpol hP0 hγ0 h2 s0
    rw [mdp_fixed P r γ hP0 hP1 hγ0 hγ1 σ hpol s0] at h4
    have h5 := hmax σ hpol s0
    rw [← hv] at h5
    linarith
  have hsupp : ∀ s a, 0 < pi s a → r s a + γ * ∑ s', P s a s' * v s' = v s := by
    intro s a ha
    by_contra hne
    have hlt : r s a + γ * ∑ s', P s a s' * v s' < v s := lt_of_le_of_ne (hQ s a) hne
    have hsum : ∑ a', pi s a' * (r s a' + γ * ∑ s', P s a' s' * v s') <
        ∑ a', pi s a' * v s := by
      apply Finset.sum_lt_sum
      · intro a' _
        exact mul_le_mul_of_nonneg_left (hQ s a') ((hpi s).1 a')
      · exact ⟨a, Finset.mem_univ a, mul_lt_mul_of_pos_left hlt ha⟩
    rw [← Finset.sum_mul, (hpi s).2, one_mul] at hsum
    have := hfix s
    unfold step at this
    linarith
  refine ⟨?_, ?_⟩
  · have : ∀ s, ∃ a, 0 < pi s a := by
      intro s
      by_contra hno
      push Not at hno
      have h0 : ∀ a, pi s a = 0 := fun a => le_antisymm (hno a) ((hpi s).1 a)
      have := (hpi s).2
      simp [h0] at this
    choose d hd using this
    exact ⟨d, hd⟩
  · intro d hd
    have hpol : IsPol (det d) := by
      intro s
      refine ⟨fun a => ?_, ?_⟩
      · unfold det
        split_ifs <;> norm_num
      · simp [det]
    have hstep : ∀ s, step P r γ (det d) v s = v s := by
      intro s
      unfold step det
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hsupp s (d s) (hd s)
    have hval : ∀ s, Val P r γ (det d) s = v s :=
      mdp_unique P r γ hP0 hP1 hγ0 hγ1 (det d) hpol v hstep
    refine ⟨hpol, fun σ hσ s => ?_⟩
    rw [hval s, hv]
    exact hmax σ hσ s
