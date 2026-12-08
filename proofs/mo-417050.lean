import OMAStatements.S_mo_417050

open OMA.S_mo_417050

lemma red_iff (V : Finset P) (T : Affine.Triangle ℝ P) (i : Fin 3) :
    T.circumcenter ∈ reducedCell V (Finset.univ.image T.points) (T.points i) ↔
      ∀ m ∈ V, m ∉ Set.range T.points → T.circumradius ≤ dist m T.circumcenter := by
  simp only [reducedCell, halfSpace, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_sdiff,
    Finset.mem_image, Finset.mem_univ, true_and]
  have hi : dist T.circumcenter (T.points i) = T.circumradius := by
    rw [dist_comm]; exact T.dist_circumcenter_eq_circumradius i
  constructor
  · intro h m hm hnot
    have hnot' : ¬ ∃ a, T.points a = m := fun ⟨a, ha⟩ => hnot ⟨a, ha⟩
    have := h m ⟨hm, hnot'⟩
    rw [hi, dist_comm] at this
    exact this
  · intro h m ⟨hm, hnot⟩
    have hnot' : m ∉ Set.range T.points := fun ⟨a, ha⟩ => hnot ⟨a, ha⟩
    rw [hi, dist_comm]
    exact h m hm hnot'

lemma vor_iff (V : Finset P) (T : Affine.Triangle ℝ P) (i : Fin 3) :
    T.circumcenter ∈ voronoiCell V (T.points i) ↔
      ∀ m ∈ V, m ∉ Set.range T.points → T.circumradius ≤ dist m T.circumcenter := by
  simp only [voronoiCell, halfSpace, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_erase]
  have hi : dist T.circumcenter (T.points i) = T.circumradius := by
    rw [dist_comm]; exact T.dist_circumcenter_eq_circumradius i
  constructor
  · intro h m hm hnot
    have hne : m ≠ T.points i := fun he => hnot ⟨i, he.symm⟩
    have := h m ⟨hne, hm⟩
    rw [hi, dist_comm] at this
    exact this
  · intro h m ⟨hne, hm⟩
    rw [hi, dist_comm]
    by_cases hr : m ∈ Set.range T.points
    · obtain ⟨a, rfl⟩ := hr
      rw [T.dist_circumcenter_eq_circumradius a]
    · exact h m hm hr

theorem OMA.solution : type_of% @OMA.S_mo_417050.main := by
  intro V T _
  refine ⟨fun i => ?_, ?_, fun i j => ?_, fun i => red_iff V T i⟩
  · rw [vor_iff V T i, red_iff V T i]
  · rw [vor_iff V T 0, vor_iff V T 1, vor_iff V T 2, red_iff V T 0, red_iff V T 1,
      red_iff V T 2]
  · rw [red_iff V T i, red_iff V T j]
