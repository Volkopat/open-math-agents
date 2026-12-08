import OMAStatements.S_mo_420992

open OMA.S_mo_420992

theorem oma_le_frattini {G : Type} [Group G] [Finite G]
    (hns : ¬ Group.IsSolvable G)
    (hmin : ∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H)
    (M : Subgroup G) [M.Normal] (hM : M ≠ ⊤) : M ≤ frattini G := by
  simp only [frattini, Order.radical, le_iInf_iff]
  intro K hK
  by_contra hMK
  have hsup : K ⊔ M = ⊤ := by
    apply hK.2
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    exact hMK (h ▸ le_sup_right)
  have : Group.IsSolvable K := hmin K hK.1
  have : Group.IsSolvable M := hmin M hM
  have hsurj : Function.Surjective ((QuotientGroup.mk' M).comp K.subtype) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
    have hg : g ∈ (K ⊔ M : Subgroup G) := by rw [hsup]; trivial
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hg
    obtain ⟨k, hk, m, hm, rfl⟩ := hg
    refine ⟨⟨k, hk⟩, ?_⟩
    simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, QuotientGroup.mk'_apply]
    rw [QuotientGroup.mk_mul_of_mem k hm]
  have : Group.IsSolvable (G ⧸ M) := Group.isSolvable_of_surjective hsurj
  have : Group.IsSolvable G := (Group.isSolvable_iff_subgroup_quotient M).mpr ⟨inferInstance, inferInstance⟩
  exact hns this

theorem oma_solvable_of_range {G Q : Type} [Group G] [Group Q] (K : Subgroup G) (φ : K →* Q)
    [Group.IsSolvable K] (H : Subgroup Q) (h : φ.range = H) : Group.IsSolvable H := by
  have hs : Group.IsSolvable φ.range := Group.isSolvable_of_surjective φ.rangeRestrict_surjective
  rw [h] at hs
  exact hs

theorem oma_comap_ne_top {G : Type} [Group G] (Φ : Subgroup G) [Φ.Normal] (N : Subgroup (G ⧸ Φ))
    (hc : N.comap (QuotientGroup.mk' Φ) = ⊤) : N = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Φ q
  have : g ∈ N.comap (QuotientGroup.mk' Φ) := by rw [hc]; trivial
  exact this

theorem oma_forward {G : Type} [Group G] [Finite G]
    (hns : ¬ Group.IsSolvable G) (hmin : ∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H) :
    IsSimpleGroup (G ⧸ frattini G) ∧ ¬ Group.IsSolvable (G ⧸ frattini G) ∧
        ∀ H : Subgroup (G ⧸ frattini G), H ≠ ⊤ → Group.IsSolvable H := by
  have : Group.IsNilpotent (frattini G) := frattini_nilpotent
  have hΦ : Group.IsSolvable (frattini G) := inferInstance
  have hQns : ¬ Group.IsSolvable (G ⧸ frattini G) := fun h =>
    hns ((Group.isSolvable_iff_subgroup_quotient (frattini G)).mpr ⟨hΦ, h⟩)
  refine ⟨?_, hQns, ?_⟩
  · rw [isSimpleGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [← not_subsingleton_iff_nontrivial]
      intro hsub
      exact hQns inferInstance
    · intro N hN
      by_cases hc : N.comap (QuotientGroup.mk' (frattini G)) = ⊤
      · exact Or.inr (oma_comap_ne_top _ N hc)
      · left
        have : (N.comap (QuotientGroup.mk' (frattini G))).Normal := hN.comap _
        have hle := oma_le_frattini hns hmin _ hc
        rw [eq_bot_iff]
        intro q hq
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) q
        have hg : g ∈ frattini G := hle hq
        simpa using (QuotientGroup.eq_one_iff g).mpr hg
  · intro H hH
    have hc : H.comap (QuotientGroup.mk' (frattini G)) ≠ ⊤ := fun h => hH (oma_comap_ne_top _ H h)
    have := hmin _ hc
    refine oma_solvable_of_range (H.comap (QuotientGroup.mk' (frattini G)))
      ((QuotientGroup.mk' (frattini G)).comp (H.comap (QuotientGroup.mk' (frattini G))).subtype) H ?_
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact x.2
    · intro hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) q
      exact ⟨⟨g, hq⟩, rfl⟩

theorem oma_backward {G : Type} [Group G] [Finite G]
    (hQns : ¬ Group.IsSolvable (G ⧸ frattini G))
    (hQmin : ∀ H : Subgroup (G ⧸ frattini G), H ≠ ⊤ → Group.IsSolvable H) :
    ¬ Group.IsSolvable G ∧ ∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H := by
  have : Group.IsNilpotent (frattini G) := frattini_nilpotent
  refine ⟨fun hG => hQns inferInstance, ?_⟩
  intro H hH
  let φ : H →* G ⧸ frattini G := (QuotientGroup.mk' (frattini G)).comp H.subtype
  have hr : φ.range ≠ ⊤ := by
    intro hrt
    apply hH
    apply frattini_nongenerating
    rw [eq_top_iff]
    intro g _
    have : QuotientGroup.mk' (frattini G) g ∈ φ.range := by rw [hrt]; trivial
    obtain ⟨h, hh⟩ := this
    have hmem : (h : G)⁻¹ * g ∈ frattini G := by
      have : (QuotientGroup.mk' (frattini G)) (h : G) = QuotientGroup.mk' (frattini G) g := hh
      exact QuotientGroup.eq.mp this
    have := Subgroup.mul_mem_sup h.2 hmem
    simpa using this
  have : Group.IsSolvable φ.range := hQmin _ hr
  let ψ : (frattini G).subgroupOf H →* frattini G :=
    ((H.subtype).comp ((frattini G).subgroupOf H).subtype).codRestrict (frattini G) (fun x => x.2)
  have hψ : Function.Injective ψ := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    have h2 : ((ψ x : frattini G) : G) = ((ψ y : frattini G) : G) := by rw [hxy]
    exact h2
  have : Group.IsSolvable ((frattini G).subgroupOf H) :=
    Group.isSolvable_of_isSolvable_injective hψ
  refine Group.isSolvable_of_ker_le_range ((frattini G).subgroupOf H).subtype φ.rangeRestrict ?_
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  have hx1 : φ x = 1 := congrArg Subtype.val hx
  have : (x : G) ∈ frattini G := (QuotientGroup.eq_one_iff (x : G)).mp hx1
  exact ⟨⟨x, this⟩, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_420992.main := by
  intro G _ _
  constructor
  · rintro ⟨hns, hmin⟩
    exact oma_forward hns hmin
  · rintro ⟨_, hQns, hQmin⟩
    exact oma_backward hQns hQmin
