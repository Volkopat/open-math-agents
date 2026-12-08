import OMAStatements.S_mo_378950

open OMA.S_mo_378950

namespace MO378950

lemma count_hit {T ι : Type*} [DecidableEq T] [DecidableEq ι] (I : Finset ι) (E : ι → Finset T) :
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)) →
    ∀ P : Finset T, (∀ i ∈ I, E i ⊆ P) →
    ((P.powerset.filter (fun S => ∀ i ∈ I, (S ∩ E i).Nonempty)).card : ℝ)
      = 2 ^ P.card * ∏ i ∈ I, (1 - (1 / 2 : ℝ) ^ (E i).card) := by
  induction I using Finset.induction_on with
  | empty => intro _ P _; simp
  | insert a I ha ih =>
    intro hd P hP
    have hdI : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j) :=
      fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hda : ∀ i ∈ I, Disjoint (E a) (E i) := fun i hi =>
      hd a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
        (fun h => ha (h ▸ hi))
    have hEa : E a ⊆ P := hP a (Finset.mem_insert_self _ _)
    have hP' : ∀ i ∈ I, E i ⊆ P \ E a := by
      intro i hi x hx
      rw [Finset.mem_sdiff]
      exact ⟨hP i (Finset.mem_insert_of_mem hi) hx, fun h => Finset.disjoint_left.mp (hda i hi) h hx⟩
    have ih' := ih hdI (P \ E a) hP'
    have key : (P.powerset.filter (fun S => ∀ i ∈ insert a I, (S ∩ E i).Nonempty)).card =
        ((E a).powerset.erase ∅).card *
          ((P \ E a).powerset.filter (fun S => ∀ i ∈ I, (S ∩ E i).Nonempty)).card := by
      rw [← Finset.card_product]
      symm
      apply Finset.card_bij (fun p _ => p.1 ∪ p.2)
      · rintro ⟨A, B⟩ hAB
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset,
          Finset.mem_filter] at hAB ⊢
        obtain ⟨⟨hA0, hAs⟩, hBs, hB⟩ := hAB
        refine ⟨Finset.union_subset (hAs.trans hEa) (hBs.trans Finset.sdiff_subset), ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, hAs hx⟩⟩
        · obtain ⟨x, hx⟩ := hB i hi
          exact ⟨x, Finset.mem_inter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
      · rintro ⟨A, B⟩ hAB ⟨A', B'⟩ hAB' h
        simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset,
          Finset.mem_filter] at hAB hAB'
        simp only at h
        have h1 : A = A' := by
          have := congrArg (fun S => S ∩ E a) h
          rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right] at this
          have e1 : B ∩ E a = ∅ := by
            rw [Finset.inter_comm]
            exact Finset.disjoint_iff_inter_eq_empty.mp
              (Finset.disjoint_of_subset_right hAB.2.1 Finset.disjoint_sdiff)
          have e2 : B' ∩ E a = ∅ := by
            rw [Finset.inter_comm]
            exact Finset.disjoint_iff_inter_eq_empty.mp
              (Finset.disjoint_of_subset_right hAB'.2.1 Finset.disjoint_sdiff)
          rw [e1, e2, Finset.inter_eq_left.mpr hAB.1.2, Finset.inter_eq_left.mpr hAB'.1.2] at this
          simpa using this
        have h2 : B = B' := by
          have := congrArg (fun S => S \ E a) h
          rw [Finset.union_sdiff_distrib, Finset.union_sdiff_distrib] at this
          have e1 : A \ E a = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hAB.1.2
          have e2 : A' \ E a = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hAB'.1.2
          rw [e1, e2, Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_left hAB.2.1 Finset.sdiff_disjoint),
            Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_left hAB'.2.1 Finset.sdiff_disjoint)] at this
          simpa using this
        rw [h1, h2]
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        obtain ⟨hSP, hS⟩ := hS
        refine ⟨(S ∩ E a, S \ E a), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter]
          refine ⟨⟨?_, Finset.inter_subset_right⟩, Finset.sdiff_subset_sdiff hSP (le_refl _), ?_⟩
          · exact (Finset.nonempty_iff_ne_empty.mp (hS a (Finset.mem_insert_self _ _)))
          · intro i hi
            obtain ⟨x, hx⟩ := hS i (Finset.mem_insert_of_mem hi)
            rw [Finset.mem_inter] at hx
            refine ⟨x, Finset.mem_inter.mpr ⟨?_, hx.2⟩⟩
            rw [Finset.mem_sdiff]
            exact ⟨hx.1, fun h => Finset.disjoint_left.mp (hda i hi) h hx.2⟩
        · simp only
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          tauto
    have hne : (((E a).powerset.erase ∅).card : ℝ) = 2 ^ (E a).card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
      have : 1 ≤ 2 ^ (E a).card := Nat.one_le_two_pow
      push_cast [Nat.cast_sub this]
      ring
    have hcard : (P \ E a).card + (E a).card = P.card := Finset.card_sdiff_add_card_eq_card hEa
    rw [key, Finset.prod_insert ha]
    push_cast
    rw [hne, ih', ← hcard]
    have h2 : (2 : ℝ) ^ (E a).card ≠ 0 := by positivity
    rw [pow_add, one_div, inv_pow]
    field_simp

end MO378950

namespace MO378950

/-- Pairs `(a, b)` of vertices with `a < b`. -/
abbrev T (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Graphs on `Fin n` correspond to subsets of `T n`. -/
noncomputable def graphEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ Finset (T n) where
  toFun G := by
    classical exact Finset.univ.filter (fun p : T n => G.Adj p.1.1 p.1.2)
  invFun S := SimpleGraph.fromRel (fun a b => ∃ h : a < b, (⟨(a, b), h⟩ : T n) ∈ S)
  left_inv G := by
    classical
    ext a b
    simp only [SimpleGraph.fromRel_adj, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, h | h⟩
      · obtain ⟨h1, h2⟩ := h
        exact h2
      · obtain ⟨h1, h2⟩ := h
        exact h2.symm
    · intro h
      refine ⟨G.ne_of_adj h, ?_⟩
      rcases lt_or_gt_of_ne (G.ne_of_adj h) with hlt | hlt
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨hlt, h.symm⟩
  right_inv S := by
    classical
    ext ⟨⟨a, b⟩, hab⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, ⟨h, hm⟩ | ⟨h, _⟩⟩
      · exact hm
      · exact absurd h (not_lt.mpr hab.le)
    · intro hm
      exact ⟨hab.ne, Or.inl ⟨hab, hm⟩⟩

lemma card_graphs (n : ℕ) : Nat.card (SimpleGraph (Fin n)) = 2 ^ Fintype.card (T n) := by
  rw [Nat.card_congr (graphEquiv n), Nat.card_eq_fintype_card, Fintype.card_finset]

/-- Edges (as elements of `T n`) between the vertex sets `C q.1` and `C q.2`. -/
noncomputable def Ed {n k : ℕ} (C : Fin k → Finset (Fin n)) (q : Fin k × Fin k) : Finset (T n) := by
  classical exact Finset.univ.filter (fun p : T n =>
    (p.1.1 ∈ C q.1 ∧ p.1.2 ∈ C q.2) ∨ (p.1.1 ∈ C q.2 ∧ p.1.2 ∈ C q.1))

lemma mem_Ed {n k : ℕ} (C : Fin k → Finset (Fin n)) (q : Fin k × Fin k) (p : T n) :
    p ∈ Ed C q ↔ (p.1.1 ∈ C q.1 ∧ p.1.2 ∈ C q.2) ∨ (p.1.1 ∈ C q.2 ∧ p.1.2 ∈ C q.1) := by
  classical
  simp [Ed]

lemma card_Ed_le {n k s : ℕ} (C : Fin k → Finset (Fin n)) (hs : ∀ i, (C i).card ≤ s)
    (q : Fin k × Fin k) : (Ed C q).card ≤ 2 * s * s := by
  classical
  have h1 : (Finset.univ.filter (fun p : T n => p.1.1 ∈ C q.1 ∧ p.1.2 ∈ C q.2)).card ≤ s * s := by
    calc _ ≤ (C q.1 ×ˢ C q.2).card := by
          apply Finset.card_le_card_of_injOn (fun p => (p.1.1, p.1.2))
          · intro p hp
            simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp
            simp [hp.1, hp.2]
          · intro p _ p' _ h
            apply Subtype.ext
            exact h
      _ ≤ s * s := by
          rw [Finset.card_product]
          exact Nat.mul_le_mul (hs _) (hs _)
  have h2 : (Finset.univ.filter (fun p : T n => p.1.1 ∈ C q.2 ∧ p.1.2 ∈ C q.1)).card ≤ s * s := by
    calc _ ≤ (C q.2 ×ˢ C q.1).card := by
          apply Finset.card_le_card_of_injOn (fun p => (p.1.1, p.1.2))
          · intro p hp
            simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp
            simp [hp.1, hp.2]
          · intro p _ p' _ h
            apply Subtype.ext
            exact h
      _ ≤ s * s := by
          rw [Finset.card_product]
          exact Nat.mul_le_mul (hs _) (hs _)
  have : Ed C q ⊆ Finset.univ.filter (fun p : T n => p.1.1 ∈ C q.1 ∧ p.1.2 ∈ C q.2) ∪
      Finset.univ.filter (fun p : T n => p.1.1 ∈ C q.2 ∧ p.1.2 ∈ C q.1) := by
    intro p hp
    rw [mem_Ed] at hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hp
  calc (Ed C q).card ≤ _ := Finset.card_le_card this
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ s * s + s * s := Nat.add_le_add h1 h2
    _ = 2 * s * s := by ring

lemma Ed_disjoint {n k : ℕ} (C : Fin k → Finset (Fin n))
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (q q' : Fin k × Fin k)
    (hq : q.1 < q.2) (hq' : q'.1 < q'.2) (hne : q ≠ q') : Disjoint (Ed C q) (Ed C q') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  rw [mem_Ed] at hp hp'
  have key : ∀ a b : Fin k, ∀ x : Fin n, x ∈ C a → x ∈ C b → a = b := by
    intro a b x ha hb
    by_contra h
    exact Finset.disjoint_left.mp (hdis a b h) ha hb
  apply hne
  rcases q with ⟨a, b⟩
  rcases q' with ⟨a', b'⟩
  simp only at hq hq' hp hp' ⊢
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp' with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [key _ _ _ h1 h3, key _ _ _ h2 h4]
  · have e1 := key _ _ _ h1 h3
    have e2 := key _ _ _ h2 h4
    subst e1; subst e2
    exact absurd hq' (not_lt.mpr hq.le)
  · have e1 := key _ _ _ h1 h3
    have e2 := key _ _ _ h2 h4
    subst e1; subst e2
    exact absurd hq' (not_lt.mpr hq.le)
  · rw [key _ _ _ h1 h3, key _ _ _ h2 h4]

end MO378950

namespace MO378950

lemma mem_graphEquiv {n : ℕ} (G : SimpleGraph (Fin n)) (p : T n) :
    p ∈ graphEquiv n G ↔ G.Adj p.1.1 p.1.2 := by
  classical
  simp [graphEquiv]

lemma card_pairs (k : ℕ) :
    (Finset.univ.filter (fun q : Fin k × Fin k => q.1 < q.2)).card = k * (k - 1) / 2 := by
  classical
  set I := Finset.univ.filter (fun q : Fin k × Fin k => q.1 < q.2) with hI
  have h1 : (Finset.univ : Finset (Fin k)).offDiag = I ∪ I.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union, hI,
      Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨b, a, h', rfl, rfl⟩
    · rintro (h | ⟨c, d, h, rfl, rfl⟩)
      · exact h.ne
      · exact h.ne'
  have h2 : Disjoint I (I.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq] at ha hb
    obtain ⟨c, d, hcd, rfl, rfl⟩ := hb
    exact absurd ha (not_lt.mpr hcd.le)
  have h3 : 2 * I.card = k * k - k := by
    have := Finset.offDiag_card (Finset.univ : Finset (Fin k))
    rw [h1, Finset.card_union_of_disjoint h2,
      Finset.card_image_of_injective _ Prod.swap_injective] at this
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [Nat.mul_sub_one]
  omega

lemma good_count {n k s : ℕ} (C : Fin k → Finset (Fin n))
    (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (hs : ∀ i, (C i).card ≤ s) :
    (Nat.card {G : SimpleGraph (Fin n) //
        ∀ i j : Fin k, i < j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v} : ℝ) ≤
      (Nat.card (SimpleGraph (Fin n)) : ℝ) * (1 - (1 / 2 : ℝ) ^ (2 * s * s)) ^ (k * (k - 1) / 2) := by
  classical
  set I := Finset.univ.filter (fun q : Fin k × Fin k => q.1 < q.2) with hI
  have hiff : ∀ G : SimpleGraph (Fin n), (∀ i j : Fin k, i < j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v) ↔
      (∀ q ∈ I, (graphEquiv n G ∩ Ed C q).Nonempty) := by
    intro G
    constructor
    · intro h ⟨i, j⟩ hq
      simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨u, hu, v, hv, huv⟩ := h i j hq
      rcases lt_or_gt_of_ne huv.ne with hlt | hlt
      · refine ⟨⟨(u, v), hlt⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · rw [mem_graphEquiv]; exact huv
        · rw [mem_Ed]; exact Or.inl ⟨hu, hv⟩
      · refine ⟨⟨(v, u), hlt⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · rw [mem_graphEquiv]; exact huv.symm
        · rw [mem_Ed]; exact Or.inr ⟨hv, hu⟩
    · intro h i j hij
      obtain ⟨p, hp⟩ := h (i, j) (by simp [hI, hij])
      rw [Finset.mem_inter, mem_graphEquiv, mem_Ed] at hp
      rcases hp with ⟨hadj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨_, h1, _, h2, hadj⟩
      · exact ⟨_, h2, _, h1, hadj.symm⟩
  have e1 : Nat.card {G : SimpleGraph (Fin n) //
        ∀ i j : Fin k, i < j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v} =
      Nat.card {S : Finset (T n) // ∀ q ∈ I, (S ∩ Ed C q).Nonempty} :=
    Nat.card_congr (Equiv.subtypeEquiv (graphEquiv n) (fun G => hiff G))
  have e2 : Nat.card {S : Finset (T n) // ∀ q ∈ I, (S ∩ Ed C q).Nonempty} =
      ((Finset.univ : Finset (T n)).powerset.filter
        (fun S => ∀ q ∈ I, (S ∩ Ed C q).Nonempty)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.powerset_univ]
  have hd : ∀ q ∈ I, ∀ q' ∈ I, q ≠ q' → Disjoint (Ed C q) (Ed C q') := by
    intro q hq q' hq' hne
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hq hq'
    exact Ed_disjoint C hdis q q' hq hq' hne
  have e3 := count_hit I (Ed C) hd Finset.univ (fun _ _ => Finset.subset_univ _)
  have e4 : (Nat.card {G : SimpleGraph (Fin n) //
        ∀ i j : Fin k, i < j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v} : ℝ) =
      2 ^ (Finset.univ : Finset (T n)).card * ∏ i ∈ I, (1 - (1 / 2 : ℝ) ^ (Ed C i).card) := by
    rw [e1, e2]
    convert e3 using 2
    congr 1
    ext S
    simp only [Finset.mem_filter]
  rw [e4, card_graphs]
  push_cast
  rw [Finset.card_univ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hcI := card_pairs k
  rw [← hI] at hcI
  rw [← hcI, ← Finset.prod_const]
  apply Finset.prod_le_prod
  · intro q _
    have : (1 / 2 : ℝ) ^ (Ed C q).card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · intro q _
    have h2 : (1 / 2 : ℝ) ^ (2 * s * s) ≤ (1 / 2 : ℝ) ^ (Ed C q).card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_Ed_le C hs q)
    linarith

end MO378950

namespace MO378950

lemma hasKMinor_le {n m : ℕ} {G : SimpleGraph (Fin n)} (h : HasKMinor G m) : m ≤ n := by
  obtain ⟨B, hne, -, hdis, -⟩ := h
  choose f hf using hne
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne'
    exact Finset.disjoint_left.mp (hdis i j hne') (hf i) (hij ▸ hf j)
  simpa using Fintype.card_le_of_injective f hinj

lemma hasKMinor_zero {n : ℕ} (G : SimpleGraph (Fin n)) : HasKMinor G 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma hasKMinor_mono {n m m' : ℕ} {G : SimpleGraph (Fin n)} (h : HasKMinor G m') (hm : m ≤ m') :
    HasKMinor G m := by
  obtain ⟨B, h1, h2, h3, h4⟩ := h
  refine ⟨fun i => B (Fin.castLE hm i), fun i => h1 _, fun i => h2 _, ?_, ?_⟩
  · intro i j hij
    exact h3 _ _ (fun h => hij (Fin.castLE_injective hm h))
  · intro i j hij
    exact h4 _ _ (fun h => hij (Fin.castLE_injective hm h))

lemma hadwiger_spec {n : ℕ} (G : SimpleGraph (Fin n)) :
    HasKMinor G (hadwiger G) ∧ hadwiger G ≤ n := by
  have hne : {m : ℕ | HasKMinor G m}.Nonempty := ⟨0, hasKMinor_zero G⟩
  have hbdd : BddAbove {m : ℕ | HasKMinor G m} := ⟨n, fun m hm => hasKMinor_le hm⟩
  have hmem : hadwiger G ∈ {m : ℕ | HasKMinor G m} := Nat.sSup_mem hne hbdd
  exact ⟨hmem, hasKMinor_le hmem⟩

lemma hasKMinor_of_le_hadwiger {n m : ℕ} {G : SimpleGraph (Fin n)} (h : m ≤ hadwiger G) :
    HasKMinor G m :=
  hasKMinor_mono (hadwiger_spec G).1 h

/-- Extraction of `k` small pairwise disjoint pairwise adjacent sets from a `K_m` minor. -/
lemma extract_small {n m s k b : ℕ} {G : SimpleGraph (Fin n)} (h : HasKMinor G m)
    (hn : n ≤ b * (s + 1)) (hk : k + b ≤ m) :
    ∃ C : Fin k → Finset (Fin n), (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ i, (C i).card ≤ s) ∧ (∀ i j, i < j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v) := by
  classical
  obtain ⟨B, -, -, hdis, hadj⟩ := h
  set big := Finset.univ.filter (fun i : Fin m => s < (B i).card) with hbig
  set small := Finset.univ.filter (fun i : Fin m => ¬ s < (B i).card) with hsmall
  have hsum : ∑ i : Fin m, (B i).card ≤ n := by
    rw [← Finset.card_biUnion]
    · calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    · intro i _ j _ hij
      exact hdis i j hij
  have hbigcard : big.card ≤ b := by
    have h1 : big.card * (s + 1) ≤ ∑ i ∈ big, (B i).card := by
      calc big.card * (s + 1) = ∑ _i ∈ big, (s + 1) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i hi => by
            simp only [hbig, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            omega)
    have h2 : ∑ i ∈ big, (B i).card ≤ ∑ i : Fin m, (B i).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have h3 : big.card * (s + 1) ≤ b * (s + 1) := by omega
    exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos _)
  have hsplit : small.card + big.card = m := by
    rw [hsmall, hbig, add_comm, Finset.card_filter_add_card_filter_not]
    simp
  have hsmallk : k ≤ small.card := by omega
  have hemb : Nonempty (Fin k ↪ small) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hsmallk
  obtain ⟨f⟩ := hemb
  refine ⟨fun i => B (f i).1, ?_, ?_, ?_⟩
  · intro i j hij
    apply hdis
    intro h
    exact hij (f.injective (Subtype.ext h))
  · intro i
    have := (f i).2
    simp only [hsmall, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
    exact this
  · intro i j hij
    apply hadj
    intro h
    exact hij.ne (f.injective (Subtype.ext h))

lemma card_small_sets (n s : ℕ) :
    ((Finset.univ : Finset (Fin n)).powerset.filter (fun A => A.card ≤ s)).card ≤ (n + 1) ^ s := by
  classical
  induction s with
  | zero =>
    have : (Finset.univ : Finset (Fin n)).powerset.filter (fun A => A.card ≤ 0) ⊆ {∅} := by
      intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset, nonpos_iff_eq_zero,
        Finset.card_eq_zero] at hA
      simp [hA.2]
    simpa using Finset.card_le_card this
  | succ s ih =>
    have hsub : (Finset.univ : Finset (Fin n)).powerset.filter (fun A => A.card ≤ s + 1) ⊆
        ((Finset.univ : Finset (Fin n)).powerset.filter (fun A => A.card ≤ s) ×ˢ
          (Finset.univ : Finset (Option (Fin n)))).image
          (fun p => match p.2 with | none => p.1 | some x => insert x p.1) := by
      intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hA
      rw [Finset.mem_image]
      by_cases hle : A.card ≤ s
      · refine ⟨(A, none), ?_, rfl⟩
        simp [hle]
      · have hne : A.Nonempty := by
          rw [← Finset.card_pos]; omega
        obtain ⟨x, hx⟩ := hne
        refine ⟨(A.erase x, some x), ?_, ?_⟩
        · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
            Finset.subset_univ, true_and, Finset.mem_univ, and_true]
          rw [Finset.card_erase_of_mem hx]
          omega
        · simp [Finset.insert_erase hx]
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
      _ = ((Finset.univ : Finset (Fin n)).powerset.filter (fun A => A.card ≤ s)).card * (n + 1) := by
          simp
      _ ≤ (n + 1) ^ s * (n + 1) := Nat.mul_le_mul_right _ ih
      _ = (n + 1) ^ (s + 1) := by ring

end MO378950

namespace MO378950

lemma bad_count {n m s k b : ℕ} (hn : n ≤ b * (s + 1)) (hk : k + b ≤ m) :
    (Nat.card {G : SimpleGraph (Fin n) // HasKMinor G m} : ℝ) ≤
      (Nat.card (SimpleGraph (Fin n)) : ℝ) * (((n : ℝ) + 1) ^ s) ^ k *
        (1 - (1 / 2 : ℝ) ^ (2 * s * s)) ^ (k * (k - 1) / 2) := by
  classical
  set Fs : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powerset.filter (fun A => A.card ≤ s) with hFs
  set Fam : Finset (Fin k → Finset (Fin n)) :=
    (Fintype.piFinset (fun _ : Fin k => Fs)).filter
      (fun C => ∀ i j, i ≠ j → Disjoint (C i) (C j)) with hFam
  set GoodF : (Fin k → Finset (Fin n)) → Finset (SimpleGraph (Fin n)) := fun C =>
    Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
      ∀ i j : Fin k, i < j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v) with hGoodF
  have hsub : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => HasKMinor G m)) ⊆
      Fam.biUnion GoodF := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    obtain ⟨C, hdis, hs, hadj⟩ := extract_small hG hn hk
    rw [Finset.mem_biUnion]
    refine ⟨C, ?_, ?_⟩
    · simp only [hFam, Finset.mem_filter, Fintype.mem_piFinset, hFs, Finset.mem_powerset,
        Finset.subset_univ, true_and]
      exact ⟨hs, hdis⟩
    · simp only [hGoodF, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hadj
  have h1 : Nat.card {G : SimpleGraph (Fin n) // HasKMinor G m} ≤ ∑ C ∈ Fam, (GoodF C).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∀ C ∈ Fam, ((GoodF C).card : ℝ) ≤ (Nat.card (SimpleGraph (Fin n)) : ℝ) *
      (1 - (1 / 2 : ℝ) ^ (2 * s * s)) ^ (k * (k - 1) / 2) := by
    intro C hC
    simp only [hFam, Finset.mem_filter, Fintype.mem_piFinset, hFs, Finset.mem_powerset,
      Finset.subset_univ, true_and] at hC
    have := good_count C hC.2 hC.1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact this
  have h3 : Fam.card ≤ ((n + 1) ^ s) ^ k := by
    calc Fam.card ≤ (Fintype.piFinset (fun _ : Fin k => Fs)).card := Finset.card_filter_le _ _
      _ = Fs.card ^ k := by simp [Fintype.card_piFinset]
      _ ≤ ((n + 1) ^ s) ^ k := Nat.pow_le_pow_left (card_small_sets n s) k
  have hnn : (0 : ℝ) ≤ (Nat.card (SimpleGraph (Fin n)) : ℝ) *
      (1 - (1 / 2 : ℝ) ^ (2 * s * s)) ^ (k * (k - 1) / 2) := by
    have : (1 / 2 : ℝ) ^ (2 * s * s) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (2 * s * s) := by linarith
    positivity
  calc (Nat.card {G : SimpleGraph (Fin n) // HasKMinor G m} : ℝ)
      ≤ ((∑ C ∈ Fam, (GoodF C).card : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∑ C ∈ Fam, ((GoodF C).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _C ∈ Fam, ((Nat.card (SimpleGraph (Fin n)) : ℝ) *
        (1 - (1 / 2 : ℝ) ^ (2 * s * s)) ^ (k * (k - 1) / 2)) := Finset.sum_le_sum h2
    _ = (Fam.card : ℝ) * ((Nat.card (SimpleGraph (Fin n)) : ℝ) *
        (1 - (1 / 2 : ℝ) ^ (2 * s * s)) ^ (k * (k - 1) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((n : ℝ) + 1) ^ s) ^ k * ((Nat.card (SimpleGraph (Fin n)) : ℝ) *
        (1 - (1 / 2 : ℝ) ^ (2 * s * s)) ^ (k * (k - 1) / 2)) := by
        apply mul_le_mul_of_nonneg_right _ hnn
        have : ((Fam.card : ℕ) : ℝ) ≤ ((((n + 1) ^ s) ^ k : ℕ) : ℝ) := by exact_mod_cast h3
        simpa using this
    _ = _ := by ring

end MO378950

namespace MO378950

lemma asymp (s : ℕ) (c q : ℝ) (hc : 0 < c) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : ℕ, c * n ≤ t →
      ((n : ℝ) + 1) ^ s * (1 - q) ^ t ≤ 1 / 2 := by
  set A : ℝ := 2 ^ (s + 1) * ((s + 1).factorial : ℝ) / (q * c) ^ (s + 1) with hA
  refine ⟨⌈A⌉₊ + 1, fun n hn t ht => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hAn : A ≤ n := (Nat.le_ceil A).trans (by exact_mod_cast (by omega : ⌈A⌉₊ ≤ n))
  have hqt : 0 ≤ q * t := by positivity
  have hq2 : (1 - q) ^ t ≤ Real.exp (-(q * t)) := by
    calc (1 - q) ^ t ≤ (Real.exp (-q)) ^ t :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg q) t
      _ = Real.exp (-(q * t)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp : (q * t) ^ (s + 1) / ((s + 1).factorial : ℝ) ≤ Real.exp (q * t) :=
    Real.pow_div_factorial_le_exp _ hqt _
  have hlow : (q * c * n) ^ (s + 1) ≤ (q * t) ^ (s + 1) :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hfac : (0 : ℝ) < ((s + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hqc : (0 : ℝ) < (q * c) ^ (s + 1) := by positivity
  have hnA : 2 ^ (s + 1) * ((s + 1).factorial : ℝ) ≤ (q * c) ^ (s + 1) * n := by
    have := (div_le_iff₀ hqc).mp hAn
    linarith
  have hn2 : ((n : ℝ) + 1) ^ s ≤ 2 ^ s * (n : ℝ) ^ s := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hmain : 2 * ((n : ℝ) + 1) ^ s ≤ Real.exp (q * t) := by
    refine le_trans ?_ hexp
    rw [le_div_iff₀ hfac]
    have h1 : 2 * ((n : ℝ) + 1) ^ s * ((s + 1).factorial : ℝ) ≤
        2 * (2 ^ s * (n : ℝ) ^ s) * ((s + 1).factorial : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hfac.le
      linarith
    have h2 : 2 * (2 ^ s * (n : ℝ) ^ s) * ((s + 1).factorial : ℝ) =
        (2 ^ (s + 1) * ((s + 1).factorial : ℝ)) * (n : ℝ) ^ s := by ring
    have h3 : (2 ^ (s + 1) * ((s + 1).factorial : ℝ)) * (n : ℝ) ^ s ≤
        ((q * c) ^ (s + 1) * n) * (n : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right hnA (by positivity)
    have h4 : ((q * c) ^ (s + 1) * n) * (n : ℝ) ^ s = (q * c * n) ^ (s + 1) := by ring
    linarith
  calc ((n : ℝ) + 1) ^ s * (1 - q) ^ t ≤ ((n : ℝ) + 1) ^ s * Real.exp (-(q * t)) :=
        mul_le_mul_of_nonneg_left hq2 (by positivity)
    _ = ((n : ℝ) + 1) ^ s / Real.exp (q * t) := by rw [Real.exp_neg]; ring
    _ ≤ 1 / 2 := by
        rw [div_le_iff₀ (Real.exp_pos _)]
        linarith

end MO378950

namespace MO378950

lemma frac_bad (δ : ℝ) (hδ : 0 < δ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (Nat.card {G : SimpleGraph (Fin n) // HasKMinor G (⌊δ * n⌋₊ + 1)} : ℝ) ≤
      δ * (Nat.card (SimpleGraph (Fin n)) : ℝ) := by
  set s : ℕ := ⌈2 / δ⌉₊ with hs
  set q : ℝ := (1 / 2 : ℝ) ^ (2 * s * s) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨N1, hN1⟩ := asymp s (δ / 8) q (by positivity) hq0 hq1
  refine ⟨max N1 (max ⌈12 / δ⌉₊ ⌈2 / δ ^ 2⌉₊) + 1, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := by omega
  have hn2 : 12 / δ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈12 / δ⌉₊ ≤ n))
  have hn3 : 2 / δ ^ 2 ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 / δ ^ 2⌉₊ ≤ n))
  have hnδ : 12 ≤ δ * n := by
    have := (div_le_iff₀ hδ).mp hn2
    linarith
  have hnδ2 : 2 ≤ δ ^ 2 * n := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)).mp hn3
    linarith
  have hnpos : (0 : ℝ) < n := by
    by_contra h
    push Not at h
    nlinarith
  have hsδ : 2 ≤ δ * (s + 1) := by
    have h1 : 2 / δ ≤ s := Nat.le_ceil _
    have := (div_le_iff₀ hδ).mp h1
    nlinarith
  set b : ℕ := ⌈(n : ℝ) / (s + 1)⌉₊ with hb
  set m : ℕ := ⌊δ * n⌋₊ + 1 with hm
  have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  have hb1 : (n : ℝ) / (s + 1) ≤ b := Nat.le_ceil _
  have hb2 : (b : ℝ) < (n : ℝ) / (s + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb3 : (n : ℝ) / (s + 1) ≤ δ * n / 2 := by
    rw [div_le_iff₀ hs1]
    nlinarith
  have hm1 : δ * n < m := by
    have := Nat.lt_floor_add_one (δ * n)
    rw [hm]; push_cast; exact this
  have hm2 : (m : ℝ) ≤ δ * n + 1 := by
    have : (⌊δ * n⌋₊ : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
    rw [hm]; push_cast; linarith
  have hbm : b ≤ m := by
    have : (b : ℝ) < m := by linarith
    exact_mod_cast this.le
  set k : ℕ := m - b with hk
  have hkr : (k : ℝ) = m - b := by rw [hk, Nat.cast_sub hbm]
  have hkb : k + b ≤ m := by omega
  have hnb : n ≤ b * (s + 1) := by
    have : (n : ℝ) ≤ b * (s + 1) := by
      have := (div_le_iff₀ hs1).mp hb1
      linarith
    exact_mod_cast this
  set t : ℕ := (k - 1) / 2 with ht
  have htk : k ≤ 2 * t + 2 := by omega
  have htr : (k : ℝ) ≤ 2 * t + 2 := by exact_mod_cast htk
  have hklow : δ * n / 2 - 1 ≤ k := by linarith
  have htn : δ / 8 * n ≤ t := by nlinarith
  have hbad := bad_count (n := n) (m := m) (s := s) (k := k) (b := b) hnb hkb
  have hA := hN1 n hn1 t htn
  have h1q0 : 0 ≤ 1 - q := by linarith
  have h1q1 : 1 - q ≤ 1 := by linarith
  have hexp : (1 - q) ^ (k * (k - 1) / 2) ≤ ((1 - q) ^ t) ^ k := by
    rw [← pow_mul]
    apply pow_le_pow_of_le_one h1q0 h1q1
    have := Nat.mul_div_le_mul_div_assoc k (k - 1) 2
    rw [mul_comm]
    exact this
  have hprod : (((n : ℝ) + 1) ^ s) ^ k * (1 - q) ^ (k * (k - 1) / 2) ≤ (1 / 2 : ℝ) ^ k := by
    calc (((n : ℝ) + 1) ^ s) ^ k * (1 - q) ^ (k * (k - 1) / 2)
        ≤ (((n : ℝ) + 1) ^ s) ^ k * ((1 - q) ^ t) ^ k :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (((n : ℝ) + 1) ^ s * (1 - q) ^ t) ^ k := by rw [mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hA k
  have hhalf : (1 / 2 : ℝ) ^ k ≤ δ := by
    have h2 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : 1 / δ ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ hδ]
      nlinarith
    have h4 : 1 / δ ≤ 2 ^ k := h3.trans h2
    rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hδ]
    simpa [one_div] using h4
  have htot : (0 : ℝ) ≤ (Nat.card (SimpleGraph (Fin n)) : ℝ) := by positivity
  calc (Nat.card {G : SimpleGraph (Fin n) // HasKMinor G (⌊δ * n⌋₊ + 1)} : ℝ)
      ≤ (Nat.card (SimpleGraph (Fin n)) : ℝ) * (((n : ℝ) + 1) ^ s) ^ k *
        (1 - q) ^ (k * (k - 1) / 2) := hbad
    _ = (Nat.card (SimpleGraph (Fin n)) : ℝ) *
        ((((n : ℝ) + 1) ^ s) ^ k * (1 - q) ^ (k * (k - 1) / 2)) := by ring
    _ ≤ (Nat.card (SimpleGraph (Fin n)) : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (hprod.trans hhalf) htot
    _ = δ * (Nat.card (SimpleGraph (Fin n)) : ℝ) := by ring

end MO378950

theorem OMA.solution : type_of% @OMA.S_mo_378950.main := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := MO378950.frac_bad δ hδ0
  refine ⟨N + 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have htot : (0 : ℝ) < (Fintype.card (SimpleGraph (Fin n)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hbad := hN n (by omega)
  rw [Nat.card_eq_fintype_card] at hbad
  set m : ℕ := ⌊δ * n⌋₊ + 1 with hm
  have hpt : ∀ G : SimpleGraph (Fin n), (hadwiger G : ℝ) ≤
      δ * n + n * (if m ≤ hadwiger G then 1 else 0) := by
    intro G
    have hle : (hadwiger G : ℝ) ≤ n := by exact_mod_cast (MO378950.hadwiger_spec G).2
    by_cases h : m ≤ hadwiger G
    · rw [if_pos h]
      have : (0 : ℝ) ≤ δ * n := by positivity
      linarith
    · rw [if_neg h]
      have h1 : hadwiger G ≤ ⌊δ * n⌋₊ := by omega
      have h2 : ((⌊δ * n⌋₊ : ℕ) : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
      have h3 : (hadwiger G : ℝ) ≤ ((⌊δ * n⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
  have hsum : ∑ G : SimpleGraph (Fin n), (hadwiger G : ℝ) ≤
      (Fintype.card (SimpleGraph (Fin n)) : ℝ) * (δ * n) +
        n * ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => m ≤ hadwiger G)).card : ℝ) := by
    calc ∑ G : SimpleGraph (Fin n), (hadwiger G : ℝ)
        ≤ ∑ G : SimpleGraph (Fin n), (δ * n + n * (if m ≤ hadwiger G then 1 else 0)) :=
          Finset.sum_le_sum (fun G _ => hpt G)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole]
  have hfil : ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => m ≤ hadwiger G)).card : ℝ) ≤
      (Fintype.card {G : SimpleGraph (Fin n) // HasKMinor G m} : ℝ) := by
    rw [Fintype.card_subtype]
    have : (Finset.univ.filter (fun G : SimpleGraph (Fin n) => m ≤ hadwiger G)) ⊆
        Finset.univ.filter (fun G : SimpleGraph (Fin n) => HasKMinor G m) := by
      intro G hG
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG ⊢
      exact MO378950.hasKMinor_of_le_hadwiger hG
    exact_mod_cast Finset.card_le_card this
  have hbad' : ((Fintype.card {G : SimpleGraph (Fin n) // HasKMinor G m} : ℕ) : ℝ) ≤
      δ * (Fintype.card (SimpleGraph (Fin n)) : ℝ) := by
    have := hbad
    rw [Nat.card_eq_fintype_card] at this
    exact this
  have hE0 : 0 ≤ E n := by
    unfold E
    exact div_nonneg (Finset.sum_nonneg (fun G _ => by positivity)) htot.le
  have hE1 : E n ≤ 2 * δ * n := by
    unfold E
    rw [div_le_iff₀ htot]
    have h1 : (n : ℝ) * ((Finset.univ.filter (fun G : SimpleGraph (Fin n) => m ≤ hadwiger G)).card : ℝ)
        ≤ n * (δ * (Fintype.card (SimpleGraph (Fin n)) : ℝ)) :=
      mul_le_mul_of_nonneg_left (hfil.trans hbad') hnpos.le
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hE0 hnpos.le), div_lt_iff₀ hnpos]
  nlinarith
