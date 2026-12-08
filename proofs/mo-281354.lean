import OMAStatements.S_mo_281354

open OMA.S_mo_281354 Metric Laplacian InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_281354.main := by
  intro N _ c ρ hρ f M hM h K hK hKc
  obtain ⟨δ, hδ, hsub⟩ := hKc.exists_cthickening_subset_open isOpen_ball hK
  let ψ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    { rIn := δ / 4, rOut := δ / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := ψ.contDiff
  have hlap : Continuous (Δ (⇑ψ)) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine continuous_finsetSum _ (fun i _ => ?_)
    have h2 := hψ.continuous_iteratedFDeriv (m := 2) (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => EuclideanSpace ℝ (Fin N)) ℝ
      ![(stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))) i,
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin N))) i]).continuous.comp h2
  have hcs : HasCompactSupport (Δ (⇑ψ)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (δ / 2))
      (fun x hx => ?_)
    have hx' : x ∉ tsupport ψ := by
      rw [ψ.tsupport_eq]
      exact hx
    have hev : (ψ : EuclideanSpace ℝ (Fin N) → ℝ) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      have := notMem_tsupport_iff_eventuallyEq.mp hx'
      exact this
    have := (laplacian_congr_nhds hev).eq_of_nhds
    rw [this]
    simp
  obtain ⟨S, hS⟩ := hlap.bounded_above_of_compact_support hcs
  refine ⟨M * S, fun x hx => ?_⟩
  have hR : closedBall x δ ⊆ ball c ρ := (closedBall_subset_cthickening hx δ).trans hsub
  have hdiff : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin N) => ψ (y - x)) :=
    hψ.comp (contDiff_id.sub contDiff_const)
  have key := h x (hK hx) δ hδ hR (δ / 4) (by positivity) (by linarith)
    (fun y => ψ (y - x)) hdiff (fun y => ψ.nonneg) ?_ ?_
  · have hl : Δ (fun y : EuclideanSpace ℝ (Fin N) => ψ (y - x)) = fun y => (Δ (⇑ψ)) (y - x) := by
      rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
        laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      ext y
      simp [iteratedFDeriv_comp_sub]
    have hb : (⨆ y, |(Δ (fun y : EuclideanSpace ℝ (Fin N) => ψ (y - x))) y|) ≤ S := by
      refine ciSup_le (fun y => ?_)
      rw [hl]
      have := hS (y - x)
      simpa using this
    calc |f x| ≤ _ := key
      _ ≤ M * S := by gcongr
  · have hsup : Function.support (fun y : EuclideanSpace ℝ (Fin N) => ψ (y - x)) ⊆
        closedBall x (δ / 2) := by
      intro y hy
      have : y - x ∈ Function.support ψ := hy
      rw [ψ.support_eq] at this
      rw [mem_closedBall, dist_eq_norm]
      have := mem_ball_zero_iff.mp this
      exact this.le
    have := closure_minimal hsup isClosed_closedBall
    refine this.trans ?_
    intro y hy
    rw [mem_closedBall] at hy
    rw [mem_ball]
    linarith
  · intro y hy
    apply ψ.one_of_mem_closedBall
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    simpa [ψ] using hy
