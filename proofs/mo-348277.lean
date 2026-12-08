import OMAStatements.S_mo_348277

open OMA.S_mo_348277 Filter Topology Uniformity

theorem OMA.solution : type_of% @OMA.S_mo_348277.main := by
  intro 𝕜 E _ _ _ _ _ _ _ _ _ _ _ _ e f _ hbasis K hK U hU
  let P : ℕ → E →L[𝕜] E := fun N => ∑ n ∈ Finset.range N, (f n).smulRight (e n)
  have hP : ∀ N x, P N x = ∑ n ∈ Finset.range N, f n x • e n := by
    intro N x
    simp [P]
  have hEq : UniformEquicontinuous (fun N => (P N : E → E)) := by
    refine PolynormableSpace.banach_steinhaus (𝕜₂ := 𝕜) (𝓕 := P) ?_
    intro x
    have h := (hbasis x).isVonNBounded_range 𝕜
    simpa [hP] using h
  -- choose small neighbourhoods
  obtain ⟨V1, hV1, hV1U⟩ := exists_nhds_zero_half hU
  obtain ⟨V2, hV2, hV2V⟩ := exists_nhds_zero_half hV1
  set V3 : Set E := V2 ∩ V1 ∩ (-V2) ∩ (-V1) with hV3
  have hV3n : V3 ∈ 𝓝 (0 : E) :=
    inter_mem (inter_mem (inter_mem hV2 hV1) (neg_mem_nhds_zero E hV2)) (neg_mem_nhds_zero E hV1)
  have hV3neg : ∀ v ∈ V3, -v ∈ V2 := by
    intro v hv
    have : v ∈ -V2 := hv.1.2
    simpa using this
  have hV3V2 : ∀ v ∈ V3, v ∈ V2 := fun v hv => hv.1.1.1
  have hV3V1 : ∀ v ∈ V3, v ∈ V1 := fun v hv => hv.1.1.2
  let D : Set (E × E) := {p | p.2 - p.1 ∈ V3}
  have hD : D ∈ 𝓤 E := by
    rw [uniformity_eq_comap_nhds_zero]
    exact ⟨V3, hV3n, subset_rfl⟩
  have hEv := hEq D hD
  have hd : {xy : E × E | ∀ N, (P N xy.1, P N xy.2) ∈ D} ∈ 𝓤 E := hEv
  obtain ⟨t, htfin, hKt⟩ := hK ({xy : E × E | ∀ N, (P N xy.1, P N xy.2) ∈ D} ∩ D)
    (inter_mem hd hD)
  have hconv : ∀ᶠ N in atTop, ∀ y ∈ t, P N y - y ∈ V2 := by
    rw [Filter.eventually_all_finite htfin]
    intro y _
    have h1 : Tendsto (fun N => P N y - y) atTop (𝓝 0) := by
      have := (hbasis y).sub_const y
      simpa [hP] using this
    exact h1 hV2
  obtain ⟨N, hN⟩ := hconv.exists
  refine ⟨P N, ?_, ?_⟩
  · have hle : LinearMap.range (P N : E →ₗ[𝕜] E) ≤
        Submodule.span 𝕜 (e '' (Finset.range N : Set ℕ)) := by
      rintro _ ⟨x, rfl⟩
      show P N x ∈ _
      rw [hP]
      refine Submodule.sum_mem _ fun n hn => ?_
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (e '' (Finset.range N : Set ℕ))) :=
      FiniteDimensional.span_of_finite 𝕜 ((Finset.range N).finite_toSet.image e)
    exact Submodule.finiteDimensional_of_le hle
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hKt hx)
    have hxy1 : (P N x, P N y) ∈ D := hxy.1 N
    have hxy2 : y - x ∈ V3 := hxy.2
    have hxy3 : P N y - P N x ∈ V3 := hxy1
    have e1 : P N x - P N y ∈ V2 := by
      have := hV3neg _ hxy3
      simpa using this
    have e2 : P N y - y ∈ V2 := hN y hy
    have e12 : (P N x - P N y) + (P N y - y) ∈ V1 := hV2V _ e1 _ e2
    have e123 := hV1U _ e12 _ (hV3V1 _ hxy2)
    have heq : (P N x - P N y) + (P N y - y) + (y - x) = P N x - x := by abel
    rw [heq] at e123
    exact e123
