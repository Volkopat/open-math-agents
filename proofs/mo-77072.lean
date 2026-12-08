import OMAStatements.S_mo_77072

open OMA.S_mo_77072

theorem OMA.solution : type_of% @OMA.S_mo_77072.main := by
  intro p _ n hn
  dsimp only
  rintro ⟨f, hf, himg⟩
  have hcompact : IsCompact (Metric.closedBall (0 : Fin n → ℚ_[p]) 1) :=
    isCompact_closedBall _ _
  have himage : IsCompact (f '' Metric.closedBall (0 : Fin n → ℚ_[p]) 1) :=
    hcompact.image_of_continuousOn hf
  rw [himg] at himage
  have hclosed : IsClosed (Metric.closedBall (0 : Fin n → ℚ_[p]) 1 \ {0}) :=
    himage.isClosed
  let q : ℚ_[p] := (p : ℚ_[p])
  have hq : ‖q‖ < 1 := by
    simpa [q] using (Padic.norm_p_lt_one (p := p))
  have hq0 : q ≠ 0 := by
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    dsimp [q]
    exact_mod_cast hp0
  have htend : Filter.Tendsto (fun k : ℕ => q ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  let u : ℕ → (Fin n → ℚ_[p]) := fun k _ => q ^ k
  have hu : Filter.Tendsto u Filter.atTop (nhds 0) := by
    apply tendsto_pi_nhds.2
    intro i
    simpa [u] using htend
  have humem : ∀ k : ℕ,
      u k ∈ Metric.closedBall (0 : Fin n → ℚ_[p]) 1 \ {0} := by
    intro k
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)).2
      intro i
      change ‖q ^ k‖ ≤ 1
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg q) hq.le
    · simp only [Set.mem_singleton_iff]
      intro hzero
      have hpow : q ^ k = 0 := by
        simpa [u] using congrFun hzero (⟨0, by omega⟩ : Fin n)
      exact (pow_ne_zero k hq0) hpow
  have hzero : (0 : Fin n → ℚ_[p]) ∈
      Metric.closedBall (0 : Fin n → ℚ_[p]) 1 \ {0} :=
    hclosed.mem_of_tendsto hu (Filter.Eventually.of_forall humem)
  exact hzero.2 rfl
