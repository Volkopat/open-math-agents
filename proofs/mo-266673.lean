import OMAStatements.S_mo_266673

open OMA.S_mo_266673
open scoped Manifold ContDiff Topology
open Filter

lemma mo266673_extend {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (p : X) (h : X → ℂ)
    (hd : ∀ x, x ≠ p → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h x)
    (hm : MeromorphicAt (h ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    (hn : 0 ≤ meromorphicOrderAt (h ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) :
    ∃ h' : X → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h' ∧ (∀ x, x ≠ p → h' x = h x) ∧
      (0 < meromorphicOrderAt (h ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) → h' p = 0) := by
  classical
  set e := extChartAt 𝓘(ℂ) p with he
  obtain ⟨G, hG, hEq⟩ := hm.meromorphicOrderAt_nonneg_iff.1 hn
  refine ⟨fun x => if x = p then G (e p) else h x, ?_, ?_, ?_⟩
  · -- differentiability
    have hsrc : e.source ∈ 𝓝 p := by
      rw [he, extChartAt_source]
      exact chart_source_mem_nhds _ p
    have hT : Tendsto e (𝓝[≠] p) (𝓝[≠] (e p)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuousAt_extChartAt p).tendsto).mono_left nhdsWithin_le_nhds
      · have : ∀ᶠ x in 𝓝[≠] p, x ∈ e.source := eventually_nhdsWithin_of_eventually_nhds hsrc
        filter_upwards [this, self_mem_nhdsWithin] with x hx hxp
        intro hxe
        exact hxp (e.injOn hx (mem_extChartAt_source p) hxe)
    have h1 : ∀ᶠ x in 𝓝[≠] p, h x = G (e x) := by
      have h2 := hT.eventually hEq
      have : ∀ᶠ x in 𝓝[≠] p, x ∈ e.source := eventually_nhdsWithin_of_eventually_nhds hsrc
      filter_upwards [h2, this] with x hx hxs
      simpa [e.left_inv hxs] using hx
    have h3 : ∀ᶠ x in 𝓝 p, x ≠ p → h x = G (e x) := by
      rw [eventually_nhdsWithin_iff] at h1
      exact h1
    have hGd : DifferentiableAt ℂ G (e p) := hG.differentiableAt
    have hGm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => G (e x)) p :=
      hGd.comp_mdifferentiableAt (mdifferentiableAt_extChartAt (mem_chart_source ℂ p))
    intro x
    by_cases hx : x = p
    · subst hx
      refine hGm.congr_of_eventuallyEq ?_
      filter_upwards [h3] with y hy
      by_cases hyp : y = x
      · simp [hyp]
      · simp [hyp, hy hyp]
    · have hopen : ∀ᶠ y in 𝓝 x, y ≠ p := isOpen_ne.mem_nhds hx
      refine (hd x hx).congr_of_eventuallyEq ?_
      filter_upwards [hopen] with y hy
      simp [hy]
  · intro x hx
    simp [hx]
  · intro hpos
    simp only [if_true]
    have hT1 : Tendsto (h ∘ e.symm) (𝓝[≠] (e p)) (𝓝 0) :=
      tendsto_zero_of_meromorphicOrderAt_pos hpos
    have hT2 : Tendsto G (𝓝[≠] (e p)) (𝓝 (G (e p))) :=
      hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hT3 : Tendsto (h ∘ e.symm) (𝓝[≠] (e p)) (𝓝 (G (e p))) :=
      hT2.congr' (EventuallyEq.symm hEq)
    exact tendsto_nhds_unique hT3 hT1

theorem OMA.solution : type_of% @OMA.S_mo_266673.main := by
  intro X _ _ _ _ _ _ p f g hf hg hfp hgp hfg
  set e := extChartAt 𝓘(ℂ) p with he
  have hprod : (f ∘ e.symm) * (g ∘ e.symm) =ᶠ[𝓝[≠] (e p)] fun _ => (1 : ℂ) := by
    have htar : e.target ∈ 𝓝 (e p) := extChartAt_target_mem_nhds p
    have h1 : ∀ᶠ y in 𝓝[≠] (e p), y ∈ e.target :=
      eventually_nhdsWithin_of_eventually_nhds htar
    filter_upwards [h1, self_mem_nhdsWithin] with y hy hyp
    have hne : e.symm y ≠ p := by
      intro h
      apply hyp
      have := e.right_inv hy
      rw [h] at this
      exact this.symm
    simpa using hfg _ hne
  have hord : meromorphicOrderAt (f ∘ e.symm) (e p) + meromorphicOrderAt (g ∘ e.symm) (e p) = 0 := by
    have h1 := meromorphicOrderAt_mul hfp hgp
    rw [← h1, meromorphicOrderAt_congr hprod]
    exact (meromorphicOrderAt_const (e p) (1 : ℂ)).trans (by simp)
  by_cases ha : 0 ≤ meromorphicOrderAt (f ∘ e.symm) (e p)
  · obtain ⟨f', hf', hff', -⟩ := mo266673_extend p f hf hfp ha
    refine ⟨f' p, fun x hx => ?_⟩
    rw [← hff' x hx]
    exact MDifferentiable.apply_eq_of_compactSpace (I := 𝓘(ℂ)) hf' x p
  · push Not at ha
    have hb : 0 < meromorphicOrderAt (g ∘ e.symm) (e p) := by
      generalize meromorphicOrderAt (f ∘ e.symm) (e p) = a at ha hord
      generalize meromorphicOrderAt (g ∘ e.symm) (e p) = b at hord
      induction a using WithTop.recTopCoe with
      | top => simp at ha
      | coe a =>
        induction b using WithTop.recTopCoe with
        | top => simp at hord
        | coe b =>
          norm_cast at hord ha ⊢
          omega
    obtain ⟨g', hg', hgg', hg0⟩ := mo266673_extend p g hg hgp hb.le
    have h0 := hg0 hb
    refine ⟨0, fun x hx => ?_⟩
    exfalso
    have : g x = 0 := by
      rw [← hgg' x hx]
      rw [MDifferentiable.apply_eq_of_compactSpace (I := 𝓘(ℂ)) hg' x p, h0]
    have := hfg x hx
    simp_all
