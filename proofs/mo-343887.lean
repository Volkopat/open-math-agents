import OMAStatements.S_mo_343887

open OMA.S_mo_343887 MeasureTheory ProbabilityTheory

lemma fwd_aux {α β Y : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure α) (F : α → β) (hF : Measurable F)
    (h : β → Y) (hh : Measurable h) (ω : Kernel Y α)
    (hω : IsDisint μ (fun x => h (F x)) ω) : IsDisint (μ.map F) h (ω.map F) := by
  obtain ⟨hM, hfib, hint⟩ := hω
  have hmap : (μ.map F).map h = μ.map (fun x => h (F x)) := Measure.map_map hh hF
  refine ⟨Kernel.IsMarkovKernel.map ω hF, ?_, ?_⟩
  · rw [hmap]
    filter_upwards [hfib] with y hy
    rw [Kernel.map_apply' ω hF y (hh (measurableSet_singleton y))]
    exact hy
  · intro A hA
    rw [hmap, Measure.map_apply hF hA, hint (F ⁻¹' A) (hF hA)]
    refine lintegral_congr (fun y => ?_)
    rw [Kernel.map_apply' ω hF y hA]

lemma null_aux {β : Type*} [MeasurableSpace β] (ν : Measure β) {S S' G : Set β}
    (hG : ∀ᵐ p ∂ν, p ∈ G) (hSS : ∀ p ∈ G, p ∈ S ↔ p ∈ S') : ν S = ν S' := by
  apply measure_congr
  filter_upwards [hG] with p hp
  exact propext (hSS p hp)

lemma bwd_aux {α β Y : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure α) [IsProbabilityMeasure μ] (F : α → β)
    (hF : Measurable F) (G : β → α) (hG : Measurable G) (hGF : ∀ x, G (F x) = x)
    (h : β → Y) (hh : Measurable h) (hGraph : MeasurableSet {p : β | F (G p) = p})
    (κ : Kernel Y β) (hκ : IsDisint (μ.map F) h κ) :
    ∃ ω : Kernel Y α, IsDisint μ (fun x => h (F x)) ω ∧
      ∀ᵐ y ∂((μ.map F).map h), κ y = (ω y).map F := by
  obtain ⟨hM, hfib, hint⟩ := hκ
  set γ := μ.map F with hγ
  have hmap : γ.map h = μ.map (fun x => h (F x)) := Measure.map_map hh hF
  set Gr : Set β := {p | F (G p) = p} with hGr
  have hGc : γ Grᶜ = 0 := by
    rw [hγ, Measure.map_apply hF hGraph.compl]
    have : F ⁻¹' Grᶜ = ∅ := by
      ext x; simp [hGr, hGF]
    rw [this]; simp
  have hae : ∀ᵐ y ∂(γ.map h), κ y Grᶜ = 0 := by
    have h1 := hint Grᶜ hGraph.compl
    rw [hGc] at h1
    have h2 := (lintegral_eq_zero_iff (Kernel.measurable_coe κ hGraph.compl)).1 h1.symm
    exact h2
  have hae' : ∀ᵐ y ∂(γ.map h), ∀ᵐ p ∂(κ y), p ∈ Gr := by
    filter_upwards [hae] with y hy
    exact hy
  have hFG : ∀ᵐ y ∂(γ.map h), κ y = (κ.map G y).map F := by
    filter_upwards [hae'] with y hy
    rw [Kernel.map_apply κ hG y, Measure.map_map hF hG]
    have : (F ∘ G) =ᵐ[κ y] id := by
      filter_upwards [hy] with p hp
      exact hp
    rw [Measure.map_congr this, Measure.map_id]
  refine ⟨κ.map G, ⟨Kernel.IsMarkovKernel.map κ hG, ?_, ?_⟩, hFG⟩
  · rw [← hmap]
    filter_upwards [hfib, hae'] with y hy hy2
    show (κ.map G y) ((h ∘ F) ⁻¹' {y}) = 1
    rw [Kernel.map_apply' κ hG y ((hh.comp hF) (measurableSet_singleton y))]
    rw [← hy]
    apply null_aux (κ y) hy2
    intro p hp
    have hp' : F (G p) = p := hp
    simp [Set.mem_preimage, hp']
  · intro A hA
    have h1 := hint (G ⁻¹' A) (hG hA)
    rw [hγ, Measure.map_apply hF (hG hA)] at h1
    have h2 : F ⁻¹' (G ⁻¹' A) = A := by
      ext x; simp [hGF]
    rw [h2] at h1
    rw [h1, ← hγ, hmap]
    refine lintegral_congr (fun y => ?_)
    rw [Kernel.map_apply' κ hG y hA]

theorem OMA.solution : type_of% @OMA.S_mo_343887.main := by
  intro d Y _ _ μ _ T hT h hh
  have hF : Measurable (fun x : EuclideanSpace ℝ (Fin d) => (x, T x)) :=
    measurable_id.prodMk hT
  refine ⟨fun ω hω => fwd_aux μ _ hF h hh ω hω, fun κ hκ => ?_⟩
  refine bwd_aux μ (fun x => (x, T x)) hF Prod.fst measurable_fst (fun x => rfl) h hh ?_ κ hκ
  exact measurableSet_eq_fun (measurable_fst.prodMk (hT.comp measurable_fst)) measurable_id
