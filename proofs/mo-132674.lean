import OMAStatements.S_mo_132674

open OMA.S_mo_132674

theorem mo132674_samePair_refl {X : Type} [TopologicalSpace X] (f : X → ℂ) (D : Set X) (s : ℂ) :
    SamePair f D s s :=
  ⟨Homeomorph.refl _, fun _ => Iff.rfl⟩

theorem mo132674_samePair_symm {X : Type} [TopologicalSpace X] {f : X → ℂ} {D : Set X} {s t : ℂ}
    (h : SamePair f D s t) : SamePair f D t s := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x => ?_⟩
  have := he (e.symm x)
  simpa using this.symm

theorem mo132674_samePair_trans {X : Type} [TopologicalSpace X] {f : X → ℂ} {D : Set X}
    {r s t : ℂ} (h1 : SamePair f D r s) (h2 : SamePair f D s t) : SamePair f D r t := by
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  exact ⟨e1.trans e2, fun x => (he1 x).trans (he2 (e1 x))⟩

theorem mo132674_chart_same {X : Type} [TopologicalSpace X] (f : X → ℂ) (D : Set X) (t : ℂ)
    (h : PairChart f D t) :
    ∃ U : Set ℂ, IsOpen U ∧ t ∈ U ∧ ∀ s ∈ U, SamePair f D s t := by
  obtain ⟨U, hUo, htU, e, he1, heD⟩ := h
  refine ⟨U, hUo, htU, fun s hs => ?_⟩
  have hmem : ∀ x : (f ⁻¹' {s} : Set X), x.1 ∈ (f ⁻¹' U : Set X) := by
    intro x
    have h2 : f x.1 = s := x.2
    show f x.1 ∈ U
    rw [h2]
    exact hs
  have hsub : Continuous (fun x : (f ⁻¹' {s} : Set X) =>
      (⟨x.1, hmem x⟩ : (f ⁻¹' U : Set X))) :=
    Continuous.subtype_mk continuous_subtype_val _
  have hψmem : ∀ y : (f ⁻¹' {t} : Set X),
      f (e.symm (⟨s, hs⟩, y)).1 = s := by
    intro y
    have := he1 (e.symm (⟨s, hs⟩, y))
    rw [e.apply_symm_apply] at this
    exact this.symm
  have hφc : Continuous (fun x : (f ⁻¹' {s} : Set X) => (e ⟨x.1, hmem x⟩).2) :=
    continuous_snd.comp (e.continuous.comp hsub)
  have hψc : Continuous (fun y : (f ⁻¹' {t} : Set X) =>
      (⟨(e.symm (⟨s, hs⟩, y)).1, hψmem y⟩ : (f ⁻¹' {s} : Set X))) :=
    Continuous.subtype_mk
      (continuous_subtype_val.comp
        (e.symm.continuous.comp (Continuous.prodMk continuous_const continuous_id))) _
  refine ⟨⟨⟨fun x => (e ⟨x.1, hmem x⟩).2,
    fun y => ⟨(e.symm (⟨s, hs⟩, y)).1, hψmem y⟩, ?_, ?_⟩, hφc, hψc⟩, ?_⟩
  · intro x
    apply Subtype.ext
    have h3 : ((e ⟨x.1, hmem x⟩).1 : ℂ) = s := by
      rw [he1]
      exact x.2
    have h4 : (⟨s, hs⟩, (e ⟨x.1, hmem x⟩).2) = e ⟨x.1, hmem x⟩ :=
      Prod.ext (Subtype.ext h3.symm) rfl
    show (e.symm (⟨s, hs⟩, (e ⟨x.1, hmem x⟩).2)).1 = x.1
    rw [h4, e.symm_apply_apply]
  · intro y
    show (e ⟨(e.symm (⟨s, hs⟩, y)).1, _⟩).2 = y
    have : (e (e.symm (⟨s, hs⟩, y))).2 = y := by rw [e.apply_symm_apply]
    exact this
  · intro x
    exact heD ⟨x.1, hmem x⟩

theorem mo132674_main_A {X : Type} [TopologicalSpace X] (f : X → ℂ) (D : Set X)
    (E : Set ℂ) (hE : E.Finite) (hch : ∀ t ∉ E, PairChart f D t) :
    ∀ s ∉ E, ∀ t ∉ E, SamePair f D s t := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have hconn : IsPreconnected Eᶜ :=
    (hE.countable.isConnected_compl_of_one_lt_rank hrank).isPreconnected
  intro b hb t0 ht0
  by_contra hne
  choose U hUo hxU hUs using fun s : {s : ℂ // s ∉ E} => mo132674_chart_same f D s.1 (hch s.1 s.2)
  let u : Set ℂ := ⋃ s : {s : ℂ // s ∉ E ∧ SamePair f D s t0}, U ⟨s.1, s.2.1⟩
  let v : Set ℂ := ⋃ s : {s : ℂ // s ∉ E ∧ ¬ SamePair f D s t0}, U ⟨s.1, s.2.1⟩
  have huo : IsOpen u := isOpen_iUnion fun s => hUo _
  have hvo : IsOpen v := isOpen_iUnion fun s => hUo _
  have hcover : Eᶜ ⊆ u ∪ v := by
    intro s hs
    by_cases hst : SamePair f D s t0
    · left
      exact Set.mem_iUnion.2 ⟨⟨s, hs, hst⟩, hxU ⟨s, hs⟩⟩
    · right
      exact Set.mem_iUnion.2 ⟨⟨s, hs, hst⟩, hxU ⟨s, hs⟩⟩
  have h1 : (Eᶜ ∩ u).Nonempty :=
    ⟨t0, ht0, Set.mem_iUnion.2 ⟨⟨t0, ht0, mo132674_samePair_refl f D t0⟩, hxU ⟨t0, ht0⟩⟩⟩
  have h2 : (Eᶜ ∩ v).Nonempty :=
    ⟨b, hb, Set.mem_iUnion.2 ⟨⟨b, hb, hne⟩, hxU ⟨b, hb⟩⟩⟩
  obtain ⟨z, -, hzu, hzv⟩ := hconn u v huo hvo hcover h1 h2
  obtain ⟨⟨a, ha, hat⟩, hza⟩ := Set.mem_iUnion.1 hzu
  obtain ⟨⟨c, hc, hct⟩, hzc⟩ := Set.mem_iUnion.1 hzv
  have e1 := hUs ⟨a, ha⟩ z hza
  have e2 := hUs ⟨c, hc⟩ z hzc
  exact hct (mo132674_samePair_trans (mo132674_samePair_trans
    (mo132674_samePair_symm e2) e1) hat)

theorem OMA.solution : type_of% @OMA.S_mo_132674.main := by
  intro X _ f D E hE hch
  have hA := mo132674_main_A f D E hE hch
  refine ⟨hA, fun t₀ ht₀ t ht => ?_⟩
  obtain ⟨U, hUo, hxU, hUs⟩ := mo132674_chart_same f D t₀ ht₀
  have hinf : (U \ E).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hU : U.Finite := hE.subset hemp
    have h0 := hUo.measure_pos MeasureTheory.volume ⟨t₀, hxU⟩
    rw [hU.measure_zero MeasureTheory.volume] at h0
    exact lt_irrefl _ h0
  obtain ⟨s, hsU, hsE⟩ := hinf
  exact mo132674_samePair_trans (mo132674_samePair_symm (hUs s hsU)) (hA s hsE t ht)
