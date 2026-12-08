import OMAStatements.S_mo_471912

open OMA.S_mo_471912

universe u

open scoped commutatorElement

lemma R471912_normal_of_le_center {G : Type*} [Group G] (K : Subgroup G) (h : K ≤ Subgroup.center G) :
    K.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have := Subgroup.mem_center_iff.mp (h hn) g
  rw [this, mul_assoc, mul_inv_cancel, mul_one]
  exact hn

lemma R471912_comm_normalClosure {G : Type*} [Group G] (S : Set G) (hS : Subgroup.closure S = ⊤)
    (X : Set G) :
    ⁅Subgroup.normalClosure X, (⊤ : Subgroup G)⁆ =
      Subgroup.normalClosure {c | ∃ x ∈ X, ∃ s ∈ S, c = ⁅x, s⁆} := by
  apply le_antisymm
  · set M := Subgroup.normalClosure {c | ∃ x ∈ X, ∃ s ∈ S, c = ⁅x, s⁆} with hM
    rw [Subgroup.commutator_le]
    intro a ha g _
    have hX : ∀ x ∈ X, QuotientGroup.mk' M x ∈ Subgroup.center (G ⧸ M) := by
      intro x hx
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M q
      have hsub : Subgroup.closure S ≤
          (Subgroup.centralizer ({QuotientGroup.mk' M x} : Set (G ⧸ M))).comap
            (QuotientGroup.mk' M) := by
        rw [Subgroup.closure_le]
        intro s hs
        rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff] at hh
        subst hh
        have h1 : ⁅x, s⁆ ∈ M := Subgroup.subset_normalClosure ⟨x, hx, s, hs, rfl⟩
        have h2 : QuotientGroup.mk' M ⁅x, s⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h2
        exact h2
      have hy : y ∈ (Subgroup.centralizer ({QuotientGroup.mk' M x} : Set (G ⧸ M))).comap
            (QuotientGroup.mk' M) := hsub (by rw [hS]; trivial)
      rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff] at hy
      exact (hy _ rfl).symm
    have hc : Subgroup.map (QuotientGroup.mk' M) (Subgroup.normalClosure X) ≤
        Subgroup.center (G ⧸ M) := by
      rw [Subgroup.map_normalClosure _ _ (QuotientGroup.mk'_surjective M)]
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨x, hx, rfl⟩
      exact hX x hx
    have := hc ⟨a, ha, rfl⟩
    rw [Subgroup.mem_center_iff] at this
    have h3 : QuotientGroup.mk' M ⁅a, g⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact (this _).symm
    exact (QuotientGroup.eq_one_iff _).mp h3
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, hx, s, hs, rfl⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.subset_normalClosure hx) (Subgroup.mem_top _)

lemma R471912_lcs_fin {G : Type*} [Group G] [Group.FG G] (k : ℕ) :
    ∃ X : Set G, X.Finite ∧
      (⊤ : Subgroup G).lowerCentralSeries k = Subgroup.normalClosure X := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.mp ‹Group.FG G›
  induction k with
  | zero =>
    refine ⟨S, hSf, ?_⟩
    rw [Subgroup.lowerCentralSeries_zero]
    refine (eq_top_iff.mpr ?_).symm
    rw [← hS]
    exact Subgroup.closure_le_normalClosure
  | succ k ih =>
    obtain ⟨X, hX, hXe⟩ := ih
    refine ⟨Set.image2 (fun x s => ⁅x, s⁆) X S, hX.image2 _ hSf, ?_⟩
    rw [Subgroup.lowerCentralSeries_succ, hXe, R471912_comm_normalClosure S hS X]
    congr 1
    ext c
    simp [Set.mem_image2, eq_comm]


lemma R471912_fg_of_map_of_inf {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (H : Subgroup G)
    (h1 : (H.map f).FG) (h2 : (H ⊓ f.ker).FG) : H.FG := by
  classical
  obtain ⟨T, hT, hTf⟩ := (Subgroup.fg_iff _).mp h1
  obtain ⟨S2, hS2, hS2f⟩ := (Subgroup.fg_iff _).mp h2
  have hTH : ∀ t ∈ T, ∃ y ∈ H, f y = t := by
    intro t ht
    have : t ∈ H.map f := by rw [← hT]; exact Subgroup.subset_closure ht
    obtain ⟨y, hy, rfl⟩ := this
    exact ⟨y, hy, rfl⟩
  choose! g hgH hgf using hTH
  refine (Subgroup.fg_iff _).mpr ⟨g '' T ∪ S2, ?_, (hTf.image g).union hS2f⟩
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro x (⟨t, ht, rfl⟩ | hx)
    · exact hgH t ht
    · have : x ∈ H ⊓ f.ker := by rw [← hS2]; exact Subgroup.subset_closure hx
      exact this.1
  · intro x hx
    have hfx : f x ∈ Subgroup.closure T := by rw [hT]; exact ⟨x, hx, rfl⟩
    have hfx' : f x ∈ (Subgroup.closure (g '' T ∪ S2)).map f := by
      rw [MonoidHom.map_closure]
      have : f '' (g '' T ∪ S2) ⊇ T := by
        intro t ht
        exact ⟨g t, Or.inl ⟨t, ht, rfl⟩, hgf t ht⟩
      exact Subgroup.closure_mono this hfx
    obtain ⟨y, hy, hyx⟩ := hfx'
    have hxy : y⁻¹ * x ∈ H ⊓ f.ker := by
      refine ⟨?_, ?_⟩
      · have hyH : y ∈ H := by
          have : Subgroup.closure (g '' T ∪ S2) ≤ H := by
            rw [Subgroup.closure_le]
            rintro z (⟨t, ht, rfl⟩ | hz)
            · exact hgH t ht
            · have : z ∈ H ⊓ f.ker := by rw [← hS2]; exact Subgroup.subset_closure hz
              exact this.1
          exact this hy
        exact H.mul_mem (H.inv_mem hyH) hx
      · exact (MonoidHom.mem_ker).mpr (by rw [map_mul, map_inv, hyx, inv_mul_cancel])
    have hxy' : y⁻¹ * x ∈ Subgroup.closure (g '' T ∪ S2) := by
      have : y⁻¹ * x ∈ Subgroup.closure S2 := by rw [hS2]; exact hxy
      exact Subgroup.closure_mono Set.subset_union_right this
    have := (Subgroup.closure (g '' T ∪ S2)).mul_mem hy hxy'
    simpa using this

lemma R471912_comm_sub_fg {L : Type*} [CommGroup L] [Group.FG L] (K : Subgroup L) : K.FG := by
  have h1 : AddGroup.FG (Additive L) := GroupFG.iff_add_fg.mp ‹Group.FG L›
  have : Module.Finite ℤ (Additive L) := Module.Finite.iff_addGroup_fg.mpr h1
  have : IsNoetherian ℤ (Additive L) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
  rw [Subgroup.fg_iff_add_fg]
  have hN := IsNoetherian.noetherian (R := ℤ) (M := Additive L)
    (AddSubgroup.toIntSubmodule K.toAddSubgroup)
  have := (Submodule.fg_iff_addSubgroup_fg (AddSubgroup.toIntSubmodule K.toAddSubgroup)).mp hN
  rwa [AddSubgroup.toIntSubmodule_toAddSubgroup] at this
lemma R471912_central_fg_sub {G : Type*} [Group G] (A : Subgroup G) (hA : A ≤ Subgroup.center G)
    (hfg : A.FG) (K : Subgroup G) (hK : K ≤ A) : K.FG := by
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp (hA b.2) a) }
  have : Group.FG A := (Group.fg_iff_subgroup_fg A).mpr hfg
  have h1 := R471912_comm_sub_fg (K.subgroupOf A)
  obtain ⟨S, hS, hSf⟩ := (Subgroup.fg_iff _).mp h1
  refine (Subgroup.fg_iff _).mpr ⟨A.subtype '' S, ?_, hSf.image _⟩
  rw [← MonoidHom.map_closure, hS, Subgroup.map_subgroupOf_eq_of_le hK]

lemma R471912_max : ∀ (n : ℕ) (G : Type u) [Group G] [Group.FG G],
    (⊤ : Subgroup G).lowerCentralSeries n = ⊥ → ∀ H : Subgroup G, H.FG := by
  intro n
  induction n with
  | zero =>
    intro G _ _ h H
    have hH : H = ⊥ := by
      rw [Subgroup.lowerCentralSeries_zero] at h
      rw [eq_bot_iff]
      intro x _
      have hx : x ∈ (⊤ : Subgroup G) := Subgroup.mem_top _
      rw [h] at hx
      exact hx
    rw [hH]
    exact Subgroup.FG.bot
  | succ n ih =>
    intro G _ _ h H
    obtain ⟨A, hA⟩ : ∃ A : Subgroup G, A = (⊤ : Subgroup G).lowerCentralSeries n := ⟨_, rfl⟩
    have hAcent : A ≤ Subgroup.center G := by
      rw [Subgroup.lowerCentralSeries_succ, ← hA] at h
      intro a ha
      rw [Subgroup.mem_center_iff]
      intro g
      have h1 : ⁅a, g⁆ ∈ (⁅A, (⊤ : Subgroup G)⁆ : Subgroup G) :=
        Subgroup.commutator_mem_commutator ha (Subgroup.mem_top _)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
      exact h1.symm
    have hAn : A.Normal := R471912_normal_of_le_center A hAcent
    obtain ⟨X, hXf, hXe⟩ := R471912_lcs_fin (G := G) n
    rw [← hA] at hXe
    have hXA : Subgroup.closure X = A := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro x hx
        rw [hXe]
        exact Subgroup.subset_normalClosure hx
      · rw [hXe]
        have : (Subgroup.closure X).Normal := by
          apply R471912_normal_of_le_center
          rw [Subgroup.closure_le]
          intro x hx
          apply hAcent
          rw [hXe]
          exact Subgroup.subset_normalClosure hx
        exact Subgroup.normalClosure_le_normal Subgroup.subset_closure
    have hAfg : A.FG := (Subgroup.fg_iff _).mpr ⟨X, hXA, hXf⟩
    have hInf : (H ⊓ A).FG := R471912_central_fg_sub A hAcent hAfg _ inf_le_right
    have hQ : (⊤ : Subgroup (G ⧸ A)).lowerCentralSeries n = ⊥ := by
      have := Subgroup.map_lowerCentralSeries (⊤ : Subgroup G) (QuotientGroup.mk' A) n
      rw [← hA, QuotientGroup.map_mk'_self, ← MonoidHom.range_eq_map,
        MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective A)] at this
      exact this.symm
    have h1 := ih (G ⧸ A) hQ (H.map (QuotientGroup.mk' A))
    refine R471912_fg_of_map_of_inf (QuotientGroup.mk' A) H h1 ?_
    rw [QuotientGroup.ker_mk']
    exact hInf
lemma R471912_center_quot_finite {G : Type*} [Group G] (hfg : Group.FG G)
    (hZ : Finite (Subgroup.center G)) : Finite (Subgroup.center (G ⧸ Subgroup.center G)) := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.mp hfg
  have hSfin : Finite S := hSf.to_subtype
  choose lift hlift using fun t : Subgroup.center (G ⧸ Subgroup.center G) =>
    QuotientGroup.mk_surjective t.1
  have hmem : ∀ (t : Subgroup.center (G ⧸ Subgroup.center G)) (s : G),
      ⁅lift t, s⁆ ∈ Subgroup.center G := by
    intro t s
    have h1 : QuotientGroup.mk' (Subgroup.center G) ⁅lift t, s⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      have := Subgroup.mem_center_iff.mp t.2 (QuotientGroup.mk s)
      have h2 : (QuotientGroup.mk' (Subgroup.center G)) (lift t) = t.1 := hlift t
      rw [h2]
      exact this.symm
    exact (QuotientGroup.eq_one_iff _).mp h1
  let Φ : Subgroup.center (G ⧸ Subgroup.center G) → (S → Subgroup.center G) :=
    fun t s => ⟨⁅lift t, (s : G)⁆, hmem t s⟩
  have hinj : Function.Injective Φ := by
    intro t t' htt
    have hcomm : ∀ s ∈ S, (lift t')⁻¹ * lift t * s = s * ((lift t')⁻¹ * lift t) := by
      intro s hs
      have h1 := congrArg Subtype.val (congrFun htt ⟨s, hs⟩)
      simp only [Φ] at h1
      have h2 : lift t * s * (lift t)⁻¹ = lift t' * s * (lift t')⁻¹ := by
        have := h1
        simp only [commutatorElement_def] at this
        exact mul_right_cancel this
      calc (lift t')⁻¹ * lift t * s
          = (lift t')⁻¹ * (lift t * s * (lift t)⁻¹) * lift t := by group
        _ = (lift t')⁻¹ * (lift t' * s * (lift t')⁻¹) * lift t := by rw [h2]
        _ = s * ((lift t')⁻¹ * lift t) := by group
    have hw : (lift t')⁻¹ * lift t ∈ Subgroup.center G := by
      have hle : Subgroup.closure S ≤ Subgroup.centralizer ({(lift t')⁻¹ * lift t} : Set G) := by
        rw [Subgroup.closure_le]
        intro s hs
        rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro h hh
        rw [Set.mem_singleton_iff] at hh
        subst hh
        exact hcomm s hs
      rw [Subgroup.mem_center_iff]
      intro g
      have hg : g ∈ Subgroup.centralizer ({(lift t')⁻¹ * lift t} : Set G) :=
        hle (by rw [hS]; exact Subgroup.mem_top _)
      rw [Subgroup.mem_centralizer_iff] at hg
      exact (hg _ rfl).symm
    have h3 : QuotientGroup.mk' (Subgroup.center G) ((lift t')⁻¹ * lift t) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hw
    have e1 : QuotientGroup.mk' (Subgroup.center G) (lift t') = t'.1 := hlift t'
    have e2 : QuotientGroup.mk' (Subgroup.center G) (lift t) = t.1 := hlift t
    rw [map_mul, map_inv, e1, e2] at h3
    apply Subtype.ext
    have := inv_mul_eq_one.mp h3
    exact this.symm
  exact Finite.of_injective Φ hinj

lemma R471912_finite_of_center_finite (G : Type u) [Group G] [Group.IsNilpotent G]
    (hfg : Group.FG G) (hZ : Finite (Subgroup.center G)) : Finite G := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun G _ _ => Group.FG G → Finite (Subgroup.center G) → Finite G) G ?_ ?_ hfg hZ
  · intro G _ _ _ _
    exact Finite.of_subsingleton
  · intro G _ _ ih hfg hZ
    have h1 := R471912_center_quot_finite hfg hZ
    have h2 : Finite (G ⧸ Subgroup.center G) := ih inferInstance h1
    have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
    have h4 : Nat.card G ≠ 0 := by
      rw [h3]
      exact Nat.mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
    exact Nat.finite_of_card_ne_zero h4
lemma R471912_central_finite {G : Type*} [Group G] (A : Subgroup G) (hA : A ≤ Subgroup.center G)
    (hfg : A.FG) (htors : ∀ a ∈ A, IsOfFinOrder a) : Finite A := by
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp (hA b.2) a) }
  have : Group.FG A := (Group.fg_iff_subgroup_fg A).mpr hfg
  refine CommGroup.finite_of_fg_isMulTorsion (G := A) ?_
  intro a
  obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.mp (htors a a.2)
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext (by simpa using hn1)⟩

lemma R471912_resfin (G : Type u) [Group G] [Group.IsNilpotent G] (hfg : Group.FG G) (g : G)
    (hg : g ≠ 1) : ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N := by
  obtain ⟨N, hN⟩ := zorn_le₀ {N : Subgroup G | N.Normal ∧ g ∉ N} (by
    intro c hcs hc
    by_cases hne : c.Nonempty
    · refine ⟨sSup c, ⟨⟨fun n hn h => ?_⟩, ?_⟩, fun z hz => le_sSup hz⟩
      · rw [Subgroup.mem_sSup_of_directedOn hne hc.directedOn] at hn ⊢
        obtain ⟨K, hK, hnK⟩ := hn
        have := (hcs hK).1
        exact ⟨K, hK, (hcs hK).1.conj_mem n hnK h⟩
      · rw [Subgroup.mem_sSup_of_directedOn hne hc.directedOn]
        rintro ⟨K, hK, hgK⟩
        exact (hcs hK).2 hgK
    · refine ⟨⊥, ⟨inferInstance, ?_⟩, fun z hz => absurd ⟨z, hz⟩ hne⟩
      rw [Subgroup.mem_bot]
      exact hg)
  have hNn : N.Normal := hN.1.1
  have hgN : g ∉ N := hN.1.2
  have hmax : ∀ M : Subgroup G, M.Normal → N < M → g ∈ M := by
    intro M hM hNM
    by_contra hgM
    exact absurd (hN.2 ⟨hM, hgM⟩ hNM.le) (not_le_of_gt hNM)
  -- the quotient
  have hnil : Group.IsNilpotent (G ⧸ N) := inferInstance
  have hfgS : Group.FG (G ⧸ N) := inferInstance
  have hg1 : (QuotientGroup.mk g : G ⧸ N) ≠ 1 := by
    intro h
    exact hgN ((QuotientGroup.eq_one_iff _).mp h)
  have hS : ∀ K : Subgroup (G ⧸ N), K.Normal → K ≠ ⊥ → (QuotientGroup.mk g : G ⧸ N) ∈ K := by
    intro K hK hKne
    have hM : (K.comap (QuotientGroup.mk' N)).Normal := Subgroup.normal_comap _
    have hlt : N < K.comap (QuotientGroup.mk' N) := by
      refine lt_of_le_of_ne ?_ ?_
      · intro n hn
        rw [Subgroup.mem_comap]
        have : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
        rw [this]
        exact K.one_mem
      · intro heq
        apply hKne
        rw [eq_bot_iff]
        intro k hk
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N k
        have : y ∈ K.comap (QuotientGroup.mk' N) := hk
        rw [← heq] at this
        rw [Subgroup.mem_bot]
        exact (QuotientGroup.eq_one_iff _).mpr this
    exact hmax _ hM hlt
  have : Nontrivial (G ⧸ N) := ⟨⟨QuotientGroup.mk g, 1, hg1⟩⟩
  have hcenter_ne : Subgroup.center (G ⧸ N) ≠ ⊥ := Group.IsNilpotent.center_ne_bot (G := G ⧸ N)
  obtain ⟨z, hz, hz1⟩ : ∃ z ∈ Subgroup.center (G ⧸ N), z ≠ 1 := by
    by_contra hcon
    push Not at hcon
    apply hcenter_ne
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    exact hcon x hx
  -- any nontrivial central element has g in its powers
  have hpow : ∀ w ∈ Subgroup.center (G ⧸ N), w ≠ 1 →
      (QuotientGroup.mk g : G ⧸ N) ∈ Subgroup.zpowers w := by
    intro w hw hw1
    have hle : Subgroup.zpowers w ≤ Subgroup.center (G ⧸ N) := Subgroup.zpowers_le.mpr hw
    have := R471912_normal_of_le_center _ hle
    apply hS
    · exact this
    · intro h
      apply hw1
      have : w ∈ Subgroup.zpowers w := Subgroup.mem_zpowers w
      rw [h, Subgroup.mem_bot] at this
      exact this
  have hgc : (QuotientGroup.mk g : G ⧸ N) ∈ Subgroup.center (G ⧸ N) := by
    have hle : Subgroup.zpowers z ≤ Subgroup.center (G ⧸ N) := Subgroup.zpowers_le.mpr hz
    exact hle (hpow z hz hz1)
  have hgfin : IsOfFinOrder (QuotientGroup.mk g : G ⧸ N) := by
    by_contra hinf
    have hord : orderOf (QuotientGroup.mk g : G ⧸ N) = 0 := by
      rw [orderOf_eq_zero_iff]
      exact hinf
    have hsq : (QuotientGroup.mk g : G ⧸ N) ^ 2 ≠ 1 := by
      intro h
      exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, h⟩)
    have hsqc : (QuotientGroup.mk g : G ⧸ N) ^ 2 ∈ Subgroup.center (G ⧸ N) :=
      Subgroup.pow_mem _ hgc 2
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hpow _ hsqc hsq)
    have h1 : (QuotientGroup.mk g : G ⧸ N) ^ (2 * k - 1) = 1 := by
      have h2 : (QuotientGroup.mk g : G ⧸ N) ^ (2 : ℤ) = (QuotientGroup.mk g : G ⧸ N) ^ (2 : ℕ) :=
        zpow_ofNat _ 2
      rw [zpow_sub_one, zpow_mul, h2, hk, mul_inv_cancel]
    rw [zpow_eq_one_iff_modEq, hord] at h1
    have := Int.modEq_zero_iff.mp h1
    omega
  have hcenter_tors : ∀ w ∈ Subgroup.center (G ⧸ N), IsOfFinOrder w := by
    intro w hwmem
    by_contra hwinf
    have hw1 : w ≠ 1 := by
      intro h
      apply hwinf
      rw [h]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by norm_num, by simp⟩
    have hord : orderOf w = 0 := by
      rw [orderOf_eq_zero_iff]
      exact hwinf
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hpow _ hwmem hw1)
    obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.mp hgfin
    have h1 : w ^ (m * n) = 1 := by
      rw [zpow_mul, hm]
      exact_mod_cast hn1
    rw [zpow_eq_one_iff_modEq, hord] at h1
    have := Int.modEq_zero_iff.mp h1
    have hm0 : m = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · omega
    rw [hm0, zpow_zero] at hm
    exact hg1 hm.symm
  have hfgc : (Subgroup.center (G ⧸ N)).FG := by
    obtain ⟨n, hn⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := G ⧸ N)).mp hnil
    exact R471912_max n (G ⧸ N) hn _
  have hcfin : Finite (Subgroup.center (G ⧸ N)) :=
    R471912_central_finite _ le_rfl hfgc hcenter_tors
  have hfin : Finite (G ⧸ N) := R471912_finite_of_center_finite _ hfgS hcfin
  exact ⟨N, hNn, Subgroup.finiteIndex_of_finite_quotient, hgN⟩
lemma R471912_avoid (G : Type u) [Group G] [Group.IsNilpotent G] (hfg : Group.FG G)
    (F : Set G) (hF : F.Finite) (hF1 : (1 : G) ∉ F) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ x ∈ F, x ∉ N := by
  have hex : ∀ x : F, ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ (x : G) ∉ N :=
    fun x => R471912_resfin G hfg x (fun h => hF1 (h ▸ x.2))
  choose N hNn hNf hNx using hex
  have hFfin : Finite F := hF.to_subtype
  refine ⟨⨅ x, N x, Subgroup.normal_iInf_normal hNn, Subgroup.finiteIndex_iInf hNf, ?_⟩
  intro x hx hxN
  exact hNx ⟨x, hx⟩ ((Subgroup.mem_iInf.mp hxN) ⟨x, hx⟩)

lemma R471912_sep_finite {X : Type*} [MetricSpace X] [ProperSpace X] (A : Set X) (c : X) (R r : ℝ)
    (hr : 0 < r) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ dist a b)
    (hA : A ⊆ Metric.closedBall c R) : A.Finite := by
  obtain ⟨t, hts, htf, hcov⟩ := (isCompact_closedBall c R).finite_cover_balls (half_pos hr)
  have hex : ∀ a ∈ A, ∃ y ∈ t, a ∈ Metric.ball y (r / 2) := by
    intro a ha
    have := hcov (hA ha)
    simpa using this
  choose! f hft hfa using hex
  refine Set.Finite.of_finite_image (f := f) (htf.subset ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact hft a ha
  · intro a ha b hb hab
    by_contra hne
    have h1 := hsep a ha b hb hne
    have h2 := hfa a ha
    have h3 := hfa b hb
    rw [Metric.mem_ball] at h2 h3
    rw [hab] at h2
    have h4 := dist_triangle a (f b) b
    rw [dist_comm (f b) b] at h4
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_471912.main := by
  intro G _ _ _ _ hinv Γ _ hfgΓ
  have hfgG : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr hfgΓ
  -- uniform discreteness of Γ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({1} : Set Γ)) 1 rfl
  have hsepΓ : ∀ a b : Γ, a ≠ b → ε ≤ dist (a : G) (b : G) := by
    intro a b hab
    by_contra hlt
    push Not at hlt
    have h1 : dist (((a⁻¹ * b : Γ)) : G) 1 = dist (a : G) (b : G) := by
      have := hinv (a : G)⁻¹ a b
      rw [inv_mul_cancel] at this
      rw [dist_comm, Subgroup.coe_mul, Subgroup.coe_inv, this]
    have h2 : a⁻¹ * b ∈ Metric.ball (1 : Γ) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      show dist (((a⁻¹ * b : Γ)) : G) 1 < ε
      rw [h1]
      exact hlt
    have h3 := hball h2
    rw [Set.mem_singleton_iff] at h3
    exact hab (inv_mul_eq_one.mp h3)
  set F : Set Γ := {γ | γ ≠ 1 ∧ dist (γ : G) 1 < 1} with hFdef
  have hFfin : F.Finite := by
    have hA : (Subtype.val '' F).Finite := by
      refine R471912_sep_finite _ (1 : G) 1 ε hε ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact hsepΓ a b (fun h => hab (by rw [h]))
      · rintro _ ⟨a, ha, rfl⟩
        rw [Metric.mem_closedBall]
        exact ha.2.le
    exact hA.of_finite_image Subtype.val_injective.injOn
  obtain ⟨N, hNn, hNf, hNx⟩ := R471912_avoid Γ hfgG F hFfin (by simp [hFdef])
  refine ⟨N, hNn, hNf, ?_⟩
  intro γ hγ hd
  by_contra hne
  exact hNx γ ⟨hne, hd⟩ hγ
