import OMAStatements.S_mo_143710

open OMA.S_mo_143710

open scoped Classical

namespace OMA143710

lemma rtg_symm {V : Type} {R : V → V → Prop} (hs : ∀ a b, R a b → R b a) {u w : V}
    (h : Relation.ReflTransGen R u w) : Relation.ReflTransGen R w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hs _ _ hbc) ih

lemma fib_iff {V : Type} (S T : Finset V) (v : V) (E : Finset (Sym2 V))
    (hfib : S.filter (fun w => Relation.ReflTransGen (fun a b => s(a, b) ∈ E) v w) = T) :
    ∀ w, w ∈ T ↔ (w ∈ S ∧ Relation.ReflTransGen (fun a b => s(a, b) ∈ E) v w) := by
  intro w
  rw [← hfib, Finset.mem_filter]

variable {V : Type} [DecidableEq V]

def edg (S : Finset V) : Finset (Sym2 V) := S.sym2.filter (fun e => ¬ e.IsDiag)

lemma mem_edg {S : Finset V} {a b : V} : s(a, b) ∈ edg S ↔ a ≠ b ∧ a ∈ S ∧ b ∈ S := by
  unfold edg
  rw [Finset.mem_filter, Finset.mk_mem_sym2_iff, Sym2.mk_isDiag_iff]
  tauto

lemma edg_mono {S T : Finset V} (h : T ⊆ S) : edg T ⊆ edg S := by
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edg] at he ⊢
    exact ⟨he.1, h he.2.1, h he.2.2⟩

lemma disjoint_edg (S T : Finset V) : Disjoint (edg T) (edg (S \ T)) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edg] at he1 he2
    exact (Finset.mem_sdiff.1 he2.2.1).2 he1.2.1

def Conn (S : Finset V) (E : Finset (Sym2 V)) : Prop :=
  ∀ u ∈ S, ∀ w ∈ S, Relation.ReflTransGen (fun a b => s(a, b) ∈ E) u w

noncomputable def cc (S : Finset V) : ℤ :=
  ∑ E ∈ (edg S).powerset.filter (Conn S), (-1 : ℤ) ^ E.card

noncomputable def aa (S : Finset V) : ℤ := ∑ E ∈ (edg S).powerset, (-1 : ℤ) ^ E.card

lemma aa_eq (S : Finset V) : aa S = if S.card ≤ 1 then 1 else 0 := by
  unfold aa
  rw [Finset.sum_powerset_neg_one_pow_card]
  by_cases h : S.card ≤ 1
  · have : edg S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | h a b =>
        rw [mem_edg] at he
        exact he.1 (Finset.card_le_one.1 h a he.2.1 b he.2.2)
    simp [this, h]
  · have : edg S ≠ ∅ := by
      push Not at h
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
      intro hE
      have : s(a, b) ∈ edg S := mem_edg.2 ⟨hab, ha, hb⟩
      rw [hE] at this
      simp at this
    simp [this, h]

lemma split_of_comp (S T : Finset V) (v : V) (hvT : v ∈ T) (E : Finset (Sym2 V))
    (hE : E ⊆ edg S)
    (hc : ∀ w, w ∈ T ↔ (w ∈ S ∧ Relation.ReflTransGen (fun a b => s(a, b) ∈ E) v w)) :
    (∀ a b, s(a, b) ∈ E → a ∈ T → b ∈ T) ∧
    (E ⊆ edg T ∪ edg (S \ T)) ∧ Conn T (E.filter (fun e => e ∈ edg T)) := by
  have ha : ∀ a b, s(a, b) ∈ E → a ∈ T → b ∈ T := by
    intro a b hab haT
    have hb := (mem_edg.1 (hE hab)).2.2
    exact (hc b).2 ⟨hb, ((hc a).1 haT).2.tail hab⟩
  refine ⟨ha, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h a b =>
      have h1 := mem_edg.1 (hE he)
      by_cases haT : a ∈ T
      · exact Finset.mem_union_left _ (mem_edg.2 ⟨h1.1, haT, ha a b he haT⟩)
      · have hbT : b ∉ T := fun hbT => haT (ha b a (by rwa [Sym2.eq_swap]) hbT)
        exact Finset.mem_union_right _
          (mem_edg.2 ⟨h1.1, Finset.mem_sdiff.2 ⟨h1.2.1, haT⟩, Finset.mem_sdiff.2 ⟨h1.2.2, hbT⟩⟩)
  · have key : ∀ u, Relation.ReflTransGen (fun a b => s(a, b) ∈ E) v u →
        u ∈ T ∧ Relation.ReflTransGen (fun a b => s(a, b) ∈ E.filter (fun e => e ∈ edg T)) v u := by
      intro u hu
      induction hu with
      | refl => exact ⟨hvT, Relation.ReflTransGen.refl⟩
      | @tail b c _ hbc ih =>
        have hcT := ha b c hbc ih.1
        refine ⟨hcT, ih.2.tail ?_⟩
        rw [Finset.mem_filter]
        exact ⟨hbc, mem_edg.2 ⟨(mem_edg.1 (hE hbc)).1, ih.1, hcT⟩⟩
    intro u hu w hw
    have h1 := (key u ((hc u).1 hu).2).2
    have h2 := (key w ((hc w).1 hw).2).2
    exact (rtg_symm (fun a b h => by rwa [Sym2.eq_swap]) h1).trans h2

lemma comp_of_union (S T : Finset V) (v : V) (hvT : v ∈ T) (hTS : T ⊆ S) (E1 E2 : Finset (Sym2 V))
    (h1 : E1 ⊆ edg T) (hc : Conn T E1) (h2 : E2 ⊆ edg (S \ T)) :
    ∀ w, w ∈ T ↔ (w ∈ S ∧ Relation.ReflTransGen (fun a b => s(a, b) ∈ E1 ∪ E2) v w) := by
  intro w
  constructor
  · intro hw
    refine ⟨hTS hw, ?_⟩
    have := hc v hvT w hw
    exact Relation.ReflTransGen.mono (fun a b h => Finset.mem_union_left _ h) v w this
  · rintro ⟨-, hw⟩
    induction hw with
    | refl => exact hvT
    | @tail b c _ hbc ih =>
      rcases Finset.mem_union.1 hbc with h | h
      · exact (mem_edg.1 (h1 h)).2.2
      · exact absurd ih (Finset.mem_sdiff.1 (mem_edg.1 (h2 h)).2.1).2

lemma fiber_union (S T : Finset V) (v : V) (hvT : v ∈ T) (E : Finset (Sym2 V)) (hE : E ⊆ edg S)
    (hfib : S.filter (fun w => Relation.ReflTransGen (fun a b => s(a, b) ∈ E) v w) = T) :
    E.filter (fun e => e ∈ edg T) ∪ E.filter (fun e => e ∈ edg (S \ T)) = E := by
  obtain ⟨_, hsub, _⟩ := split_of_comp S T v hvT E hE (fib_iff S T v E hfib)
  ext e
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro he
    rcases Finset.mem_union.1 (hsub he) with h | h
    · exact Or.inl ⟨he, h⟩
    · exact Or.inr ⟨he, h⟩

lemma fiber_sum (S T : Finset V) (v : V) (hvT : v ∈ T) (hTS : T ⊆ S) :
    ∑ E ∈ (edg S).powerset.filter (fun E => S.filter
        (fun w => Relation.ReflTransGen (fun a b => s(a, b) ∈ E) v w) = T),
      (-1 : ℤ) ^ E.card = cc T * aa (S \ T) := by
  unfold cc aa
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun E => (E.filter (fun e => e ∈ edg T), E.filter (fun e => e ∈ edg (S \ T))))
    (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE
    obtain ⟨hES, hfib⟩ := hE
    obtain ⟨_, _, hconn⟩ := split_of_comp S T v hvT E hES (fib_iff S T v E hfib)
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨⟨?_, hconn⟩, ?_⟩
    · intro e he
      exact (Finset.mem_filter.1 he).2
    · intro e he
      exact (Finset.mem_filter.1 he).2
  · rintro ⟨E1, E2⟩ hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hp
    obtain ⟨⟨h1, hc⟩, h2⟩ := hp
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset (h1.trans (edg_mono hTS)) (h2.trans (edg_mono Finset.sdiff_subset)),
      ?_⟩
    ext w
    rw [Finset.mem_filter]
    exact (comp_of_union S T v hvT hTS E1 E2 h1 hc h2 w).symm
  · intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE
    exact fiber_union S T v hvT E hE.1 hE.2
  · rintro ⟨E1, E2⟩ hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hp
    obtain ⟨⟨h1, _⟩, h2⟩ := hp
    refine Prod.ext ?_ ?_
    · ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu | hu, he⟩
        · exact hu
        · exact absurd (h2 hu) (Finset.disjoint_left.1 (disjoint_edg S T) he)
      · intro he
        exact ⟨Or.inl he, h1 he⟩
    · ext e
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu | hu, he⟩
        · exact absurd he (Finset.disjoint_left.1 (disjoint_edg S T) (h1 hu))
        · exact hu
      · intro he
        exact ⟨Or.inr he, h2 he⟩
  · intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE
    have hu := fiber_union S T v hvT E hE.1 hE.2
    have hd : Disjoint (E.filter (fun e => e ∈ edg T)) (E.filter (fun e => e ∈ edg (S \ T))) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact Finset.disjoint_left.1 (disjoint_edg S T) (Finset.mem_filter.1 h1).2
        (Finset.mem_filter.1 h2).2
    show (-1 : ℤ) ^ E.card = (-1) ^ _ * (-1) ^ _
    rw [← pow_add, ← Finset.card_union_of_disjoint hd, hu]

lemma aa_decomp (S : Finset V) (v : V) (hv : v ∈ S) :
    aa S = ∑ T ∈ S.powerset.filter (fun T => v ∈ T), cc T * aa (S \ T) := by
  have h1 : aa S = ∑ E ∈ (edg S).powerset, (-1 : ℤ) ^ E.card := rfl
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun E => S.filter
    (fun w => Relation.ReflTransGen (fun a b => s(a, b) ∈ E) v w))
    (t := S.powerset.filter (fun T => v ∈ T)) ?_]
  · refine Finset.sum_congr rfl ?_
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    exact fiber_sum S T v hT.2 hT.1
  · intro E _
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.filter_subset _ _, Finset.mem_filter.2 ⟨hv, Relation.ReflTransGen.refl⟩⟩

lemma cc_step (S : Finset V) (v : V) (hv : v ∈ S) :
    cc S = aa S - ∑ u ∈ S.erase v, cc (S.erase u) := by
  have h := aa_decomp S v hv
  have hS : ∀ u ∈ S, aa (S \ S.erase u) = 1 := by
    intro u hu
    rw [aa_eq, Finset.sdiff_erase_self hu]
    simp
  have e1 : aa (∅ : Finset V) = 1 := by
    rw [aa_eq]
    simp
  have hsum : ∑ T ∈ S.powerset.filter (fun T => v ∈ T), cc T * aa (S \ T)
      = cc S + ∑ u ∈ S.erase v, cc (S.erase u) := by
    set U : Finset (Finset V) := insert S ((S.erase v).image (fun u => S.erase u)) with hU
    have hUF : U ⊆ S.powerset.filter (fun T => v ∈ T) := by
      intro T hT
      rw [hU, Finset.mem_insert, Finset.mem_image] at hT
      rw [Finset.mem_filter, Finset.mem_powerset]
      rcases hT with rfl | ⟨u, hu, rfl⟩
      · exact ⟨Finset.Subset.refl _, hv⟩
      · rw [Finset.mem_erase] at hu
        exact ⟨Finset.erase_subset _ _, Finset.mem_erase.2 ⟨fun h => hu.1 h.symm, hv⟩⟩
    have hzero : ∀ T ∈ S.powerset.filter (fun T => v ∈ T), T ∉ U →
        cc T * aa (S \ T) = 0 := by
      intro T hT hTU
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      obtain ⟨hTS, hvT⟩ := hT
      suffices aa (S \ T) = 0 by rw [this, mul_zero]
      rw [aa_eq]
      by_contra hne
      have hle : (S \ T).card ≤ 1 := by
        by_contra hgt
        exact hne (by rw [if_neg hgt])
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle with h0 | h1
      · rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
        exact hTU (by rw [hU, Finset.mem_insert]; exact Or.inl (Finset.Subset.antisymm hTS h0))
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 h1
        have huS : u ∈ S := (Finset.mem_sdiff.1 (by rw [hu]; exact Finset.mem_singleton_self u)).1
        have huT : u ∉ T := (Finset.mem_sdiff.1 (by rw [hu]; exact Finset.mem_singleton_self u)).2
        have hTe : T = S.erase u := by
          ext x
          rw [Finset.mem_erase]
          constructor
          · intro hx
            refine ⟨fun h => huT (h ▸ hx), hTS hx⟩
          · rintro ⟨hxu, hxS⟩
            by_contra hxT
            have : x ∈ S \ T := Finset.mem_sdiff.2 ⟨hxS, hxT⟩
            rw [hu, Finset.mem_singleton] at this
            exact hxu this
        apply hTU
        rw [hU, Finset.mem_insert, Finset.mem_image]
        refine Or.inr ⟨u, ?_, hTe.symm⟩
        rw [Finset.mem_erase]
        exact ⟨fun h => huT (h ▸ hvT), huS⟩
    rw [← Finset.sum_subset hUF hzero, hU, Finset.sum_insert, Finset.sum_image]
    · rw [Finset.sdiff_self, e1]
      simp only [mul_one]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro u hu
      rw [hS u (Finset.mem_of_mem_erase hu), mul_one]
    · intro a ha b hb hab
      by_contra hne
      have ha' := Finset.mem_of_mem_erase ha
      have : a ∈ S.erase b := by rw [Finset.mem_erase]; exact ⟨hne, ha'⟩
      have hab' : S.erase a = S.erase b := hab
      rw [← hab'] at this
      exact (Finset.notMem_erase a S) this
    · rw [Finset.mem_image]
      rintro ⟨u, hu, hue⟩
      have huS := Finset.mem_of_mem_erase hu
      have : u ∈ S.erase u := by rw [hue]; exact huS
      exact (Finset.notMem_erase u S) this
  rw [hsum] at h
  linarith

lemma cc_val : ∀ m : ℕ, ∀ S : Finset V, S.card = m + 1 →
    cc S = (-1 : ℤ) ^ m * (m.factorial : ℤ) := by
  intro m
  induction m with
  | zero =>
    intro S hS
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    rw [cc_step S v hv, aa_eq]
    have : (S.erase v).card = 0 := by rw [Finset.card_erase_of_mem hv]; omega
    rw [Finset.card_eq_zero] at this
    rw [this]
    simp [hS]
  | succ m ih =>
    intro S hS
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    rw [cc_step S v hv, aa_eq, if_neg (by omega)]
    have : ∀ u ∈ S.erase v, cc (S.erase u) = (-1 : ℤ) ^ m * (m.factorial : ℤ) := by
      intro u hu
      apply ih
      rw [Finset.card_erase_of_mem (Finset.mem_of_mem_erase hu)]
      omega
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem hv, hS]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.factorial_succ]
    push_cast
    ring

section bridge

variable [Fintype V]

noncomputable def vs (H : (⊤ : SimpleGraph V).Subgraph) : Finset V :=
  Finset.univ.filter (fun x => x ∈ H.verts)

noncomputable def es (H : (⊤ : SimpleGraph V).Subgraph) : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => e ∈ H.edgeSet)

omit [DecidableEq V] in
lemma mem_vs {H : (⊤ : SimpleGraph V).Subgraph} {x : V} : x ∈ vs H ↔ x ∈ H.verts := by
  simp [vs]

omit [DecidableEq V] in
lemma mem_es {H : (⊤ : SimpleGraph V).Subgraph} {e : Sym2 V} : e ∈ es H ↔ e ∈ H.edgeSet := by
  simp [es]

omit [DecidableEq V] in
lemma mem_es_mk {H : (⊤ : SimpleGraph V).Subgraph} {a b : V} : s(a, b) ∈ es H ↔ H.Adj a b := by
  rw [mem_es]
  exact SimpleGraph.Subgraph.mem_edgeSet

def Hsub (S : Finset V) (E : Finset (Sym2 V)) (hE : E ⊆ edg S) : (⊤ : SimpleGraph V).Subgraph where
  verts := ↑S
  Adj a b := s(a, b) ∈ E
  adj_sub := by
    intro a b h
    rw [SimpleGraph.top_adj]
    exact (mem_edg.1 (hE h)).1
  edge_vert := by
    intro a b h
    exact Finset.mem_coe.2 (mem_edg.1 (hE h)).2.1
  symm := ⟨fun a b h => by rwa [Sym2.eq_swap]⟩

lemma es_sub (H : (⊤ : SimpleGraph V).Subgraph) : es H ⊆ edg (vs H) := by
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_es_mk] at he
    have hne : a ≠ b := (SimpleGraph.top_adj a b).1 (H.adj_sub he)
    exact mem_edg.2 ⟨hne, mem_vs.2 (H.edge_vert he), mem_vs.2 (H.edge_vert he.symm)⟩

omit [DecidableEq V] in
lemma conn_of_connected (H : (⊤ : SimpleGraph V).Subgraph) (hH : H.Connected) :
    Conn (vs H) (es H) := by
  intro u hu w hw
  have hr := hH.preconnected.coe ⟨u, mem_vs.1 hu⟩ ⟨w, mem_vs.1 hw⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have key : ∀ (a b : H.verts), Relation.ReflTransGen H.coe.Adj a b →
      Relation.ReflTransGen (fun x y => s(x, y) ∈ es H) a.1 b.1 := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      refine ih.tail ?_
      rw [mem_es_mk]
      exact hbc
  exact key _ _ hr

omit [Fintype V] in
lemma connected_of_conn (S : Finset V) (E : Finset (Sym2 V)) (hE : E ⊆ edg S) (hne : S.Nonempty)
    (hc : Conn S E) : (Hsub S E hE).Connected := by
  rw [SimpleGraph.Subgraph.connected_iff, SimpleGraph.Subgraph.preconnected_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩ ⟨w, hw⟩
    have key : ∀ x, Relation.ReflTransGen (fun a b => s(a, b) ∈ E) u x →
        ∃ hx : x ∈ (Hsub S E hE).verts, (Hsub S E hE).coe.Reachable ⟨u, hu⟩ ⟨x, hx⟩ := by
      intro x hx
      induction hx with
      | refl => exact ⟨hu, SimpleGraph.Reachable.refl _⟩
      | @tail b c _ hbc ih =>
        obtain ⟨hb, hr⟩ := ih
        have hc' : c ∈ (Hsub S E hE).verts := Finset.mem_coe.2 (mem_edg.1 (hE hbc)).2.2
        refine ⟨hc', hr.trans (SimpleGraph.Adj.reachable ?_)⟩
        exact hbc
    obtain ⟨hx, hr⟩ := key w (hc u (Finset.mem_coe.1 hu) w (Finset.mem_coe.1 hw))
    exact hr
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, Finset.mem_coe.2 hx⟩

lemma fiber_core (S : Finset V) (hne : S.Nonempty) (hcov : ∀ a b : V, a ≠ b → a ∈ S ∨ b ∈ S)
    (k' : ℕ) {inst : Fintype (⊤ : SimpleGraph V).Subgraph}
    {pd : DecidablePred (fun C : (⊤ : SimpleGraph V).Subgraph =>
      C.Connected ∧ ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ v ∈ e, v ∈ C.verts)} :
    ∑ H ∈ ((@Finset.filter _ _ pd (@Finset.univ _ inst))).filter
        (fun H => vs H = S),
      ((H.verts.ncard : ℤ) ^ k' * (-1) ^ H.edgeSet.ncard) = (S.card : ℤ) ^ k' * cc S := by
  have hterm : ∀ H ∈ ((@Finset.filter _ _ pd (@Finset.univ _ inst))).filter
        (fun H => vs H = S),
      ((H.verts.ncard : ℤ) ^ k' * (-1) ^ H.edgeSet.ncard)
        = (S.card : ℤ) ^ k' * (-1) ^ (es H).card := by
    intro H hH
    have hS : vs H = S := (Finset.mem_filter.1 hH).2
    have hv : H.verts = ↑S := by
      ext x
      rw [Finset.mem_coe, ← hS, mem_vs]
    have he : H.edgeSet = ↑(es H) := by
      ext e
      rw [Finset.mem_coe, mem_es]
    rw [hv, he, Set.ncard_coe_finset, Set.ncard_coe_finset]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  unfold cc
  refine Finset.sum_bij (fun H _ => es H) ?_ ?_ ?_ ?_
  · intro H hH
    have hS : vs H = S := (Finset.mem_filter.1 hH).2
    have hcore := (Finset.mem_filter.1 (Finset.mem_filter.1 hH).1).2
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · have := es_sub H
      rwa [hS] at this
    · have := conn_of_connected H hcore.1
      rwa [hS] at this
  · intro H1 h1 H2 h2 heq
    have hS1 : vs H1 = S := (Finset.mem_filter.1 h1).2
    have hS2 : vs H2 = S := (Finset.mem_filter.1 h2).2
    refine SimpleGraph.Subgraph.ext ?_ ?_
    · ext x
      rw [← mem_vs, ← mem_vs, hS1, hS2]
    · funext a b
      apply propext
      rw [← mem_es_mk, ← mem_es_mk, heq]
  · intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE
    obtain ⟨hES, hconn⟩ := hE
    refine ⟨Hsub S E hES, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, connected_of_conn S E hES hne hconn, ?_⟩, ?_⟩
      · intro e he
        induction e using Sym2.ind with
        | h a b =>
          have hab : a ≠ b := (SimpleGraph.top_adj a b).1 he
          rcases hcov a b hab with h | h
          · exact ⟨a, Sym2.mem_mk_left a b, Finset.mem_coe.2 h⟩
          · exact ⟨b, Sym2.mem_mk_right a b, Finset.mem_coe.2 h⟩
      · ext x
        rw [mem_vs]
        exact Finset.mem_coe
    · ext e
      induction e using Sym2.ind with
      | h a b =>
        rw [mem_es_mk]
        exact Iff.rfl
  · intro H hH
    rfl

lemma core_sum (k' : ℕ) {inst : Fintype (⊤ : SimpleGraph V).Subgraph}
    {pd : DecidablePred (fun C : (⊤ : SimpleGraph V).Subgraph =>
      C.Connected ∧ ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ v ∈ e, v ∈ C.verts)} :
    ∑ C ∈ (@Finset.filter _ _ pd (@Finset.univ _ inst)),
      ((C.verts.ncard : ℤ) ^ k' * (-1) ^ C.edgeSet.ncard)
    = ∑ S ∈ (Finset.univ : Finset (Finset V)).filter
        (fun S => S.Nonempty ∧ ∀ a b : V, a ≠ b → a ∈ S ∨ b ∈ S),
      (S.card : ℤ) ^ k' * cc S := by
  rw [← Finset.sum_fiberwise (s := (@Finset.filter _ _ pd (@Finset.univ _ inst)))
    (g := vs)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro S _
  by_cases hS : S.Nonempty ∧ ∀ a b : V, a ≠ b → a ∈ S ∨ b ∈ S
  · rw [if_pos hS]
    exact fiber_core S hS.1 hS.2 k'
  · rw [if_neg hS]
    apply Finset.sum_eq_zero
    intro H hH
    exfalso
    rw [Finset.mem_filter] at hH
    obtain ⟨hcore, hvS⟩ := hH
    obtain ⟨hconn, hcov⟩ := (Finset.mem_filter.1 hcore).2
    apply hS
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hconn.nonempty
      exact ⟨x, by rw [← hvS, mem_vs]; exact hx⟩
    · intro a b hab
      obtain ⟨v, hv, hvH⟩ := hcov s(a, b) (by rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]; exact hab)
      rw [← hvS, mem_vs, mem_vs]
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Or.inl hvH
      · exact Or.inr hvH

lemma fam_eq (h2 : 2 ≤ Fintype.card V) :
    (Finset.univ : Finset (Finset V)).filter
        (fun S => S.Nonempty ∧ ∀ a b : V, a ≠ b → a ∈ S ∨ b ∈ S)
      = insert Finset.univ ((Finset.univ : Finset V).image (fun u => Finset.univ.erase u)) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨_, hcov⟩
    by_cases hS : S = Finset.univ
    · exact Or.inl hS
    · right
      have : ∃ x, x ∉ S := by
        by_contra hall
        push Not at hall
        exact hS (Finset.eq_univ_of_forall hall)
      obtain ⟨x, hx⟩ := this
      refine ⟨x, ?_⟩
      ext y
      rw [Finset.mem_erase]
      constructor
      · rintro ⟨hyx, -⟩
        rcases hcov y x hyx with h | h
        · exact h
        · exact absurd h hx
      · intro hy
        exact ⟨fun h => hx (h ▸ hy), Finset.mem_univ _⟩
  · rintro (rfl | ⟨u, -, rfl⟩)
    · refine ⟨?_, fun a _ _ => Or.inl (Finset.mem_univ a)⟩
      exact Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (by omega))
    · refine ⟨?_, ?_⟩
      · apply Finset.card_pos.1
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        omega
      · intro a b hab
        by_cases ha : a = u
        · right
          rw [Finset.mem_erase]
          exact ⟨fun h => hab (ha.trans h.symm), Finset.mem_univ _⟩
        · left
          rw [Finset.mem_erase]
          exact ⟨ha, Finset.mem_univ _⟩

lemma sum_eval (m k' : ℕ) (hc : Fintype.card V = m + 2) :
    ∑ S ∈ (Finset.univ : Finset (Finset V)).filter
        (fun S => S.Nonempty ∧ ∀ a b : V, a ≠ b → a ∈ S ∨ b ∈ S),
      (S.card : ℤ) ^ k' * cc S
    = ((m : ℤ) + 2) ^ k' * ((-1) ^ (m + 1) * ((m + 1).factorial : ℤ))
      + ((m : ℤ) + 2) * (((m : ℤ) + 1) ^ k' * ((-1) ^ m * (m.factorial : ℤ))) := by
  rw [fam_eq (by omega), Finset.sum_insert, Finset.sum_image]
  · have h1 : (Finset.univ : Finset V).card = m + 2 := by rw [Finset.card_univ, hc]
    rw [cc_val (m + 1) Finset.univ (by omega)]
    have h2 : ∀ u ∈ (Finset.univ : Finset V),
        ((Finset.univ.erase u : Finset V).card : ℤ) ^ k' * cc (Finset.univ.erase u)
        = ((m : ℤ) + 1) ^ k' * ((-1) ^ m * (m.factorial : ℤ)) := by
      intro u hu
      have hcard : (Finset.univ.erase u : Finset V).card = m + 1 := by
        rw [Finset.card_erase_of_mem hu, h1]
        omega
      rw [cc_val m _ hcard, hcard]
      push_cast
      ring
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, hc]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  · intro a _ b _ hab
    by_contra hne
    have : a ∈ Finset.univ.erase b := by
      rw [Finset.mem_erase]
      exact ⟨hne, Finset.mem_univ _⟩
    have hab' : (Finset.univ.erase a : Finset V) = Finset.univ.erase b := hab
    rw [← hab'] at this
    exact (Finset.notMem_erase a _) this
  · rw [Finset.mem_image]
    rintro ⟨u, -, hu⟩
    have : u ∈ (Finset.univ : Finset V).erase u := by
      rw [hu]
      exact Finset.mem_univ u
    exact (Finset.notMem_erase u _) this

lemma f_eq (k' : ℕ) :
    f (⊤ : SimpleGraph V) k' = (-1 : ℤ) ^ (Fintype.card V + 1) *
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter
        (fun S => S.Nonempty ∧ ∀ a b : V, a ≠ b → a ∈ S ∨ b ∈ S),
      (S.card : ℤ) ^ k' * cc S := by
  unfold f
  congr 1
  exact core_sum k'

end bridge

end OMA143710

theorem OMA.solution : type_of% @OMA.S_mo_143710.main := by
  intro n k hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [OMA143710.f_eq, OMA143710.sum_eval m (k + 1) (Fintype.card_fin _)]
  rw [Fintype.card_fin]
  have hs : ((-1 : ℤ) ^ m) * ((-1) ^ m) = 1 := by
    rw [← mul_pow]
    simp
  simp only [Nat.factorial_succ]
  push_cast
  linear_combination (((m : ℤ) + 2) ^ (k + 1) * ((m + 1) * (m.factorial : ℤ))
    - ((m : ℤ) + 2) * (((m : ℤ) + 1) ^ (k + 1) * (m.factorial : ℤ))) * hs
