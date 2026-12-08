import OMAStatements.S_mo_234343

open OMA.S_mo_234343

lemma p234_chain_trans {V : Type} (E : V → V → Prop) :
    ∀ (l : List V) (a : V), List.IsChain E (a :: l) → ∀ b ∈ l, Relation.TransGen E a b := by
  intro l
  induction l with
  | nil => intro a _ b hb; simp at hb
  | cons c l ih =>
    intro a h b hb
    have h1 := List.isChain_cons.mp h
    have hac : E a c := h1.1 c (by simp)
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact Relation.TransGen.single hac
    · exact Relation.TransGen.head hac (ih c h1.2 b hb')

lemma p234_nodup {V : Type} (E : V → V → Prop) (hE : ∀ v, ¬ Relation.TransGen E v v) :
    ∀ l : List V, List.IsChain E l → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a l ih =>
    intro h
    refine List.nodup_cons.mpr ⟨?_, ih (List.isChain_cons.mp h).2⟩
    intro ha
    exact hE a (p234_chain_trans E l a h a ha)

lemma p234_dot {V : Type} [Fintype V] (x : V → ℝ) (l : List V) (hl : l.Nodup) :
    ∑ v, x v * pathVec l v = (l.map x).sum := by
  classical
  have h1 : ∀ v, x v * pathVec l v = if v ∈ l.toFinset then x v else 0 := by
    intro v
    by_cases hv : v ∈ l <;> simp [pathVec, Set.indicator, hv]
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_ite_mem, Finset.univ_inter]
  exact List.sum_toFinset x hl

lemma p234_orth {V : Type} [Fintype V] (E : V → V → Prop) (S T : Set V) :
    (Submodule.span ℝ {w : V → ℝ | ∃ l, IsPath E S T l ∧ w = pathVec l} = ⊤) ↔
    ∀ x : V → ℝ, (∀ l, IsPath E S T l → (l.map x).sum = 0) → x = 0 := by
  classical
  constructor
  · intro hspan x hx
    let φ : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v, x v • (LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ)
    have hφ : ∀ w, φ w = ∑ v, x v * w v := by
      intro w; simp [φ]
    have hker : Submodule.span ℝ {w : V → ℝ | ∃ l, IsPath E S T l ∧ w = pathVec l}
        ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro w ⟨l, hl, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, p234_dot x l hl.2.1]
      exact hx l hl
    rw [hspan] at hker
    funext v
    have h0 : φ (fun j => if j = v then 1 else 0) = 0 :=
      LinearMap.mem_ker.mp (hker Submodule.mem_top)
    rw [hφ] at h0
    simpa using h0
  · intro H
    by_contra hne
    obtain ⟨φ, hφ0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let x : V → ℝ := fun i => φ (fun j => if i = j then 1 else 0)
    have hφ : ∀ w, φ w = ∑ v, x v * w v := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ φ w]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [x, smul_eq_mul]; ring
    have hx : x = 0 := by
      apply H x
      intro l hl
      have h1 : φ (pathVec l) = 0 := LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨l, hl, rfl⟩))
      rw [hφ, p234_dot x l hl.2.1] at h1
      exact h1
    apply hφ0
    refine LinearMap.ext (fun w => ?_)
    rw [hφ]; simp [hx]

def P234Pre {V : Type} (E : V → V → Prop) (S : Set V) (v : V) (s : List V) : Prop :=
  List.IsChain E (s ++ [v]) ∧ ∃ a ∈ (s ++ [v]).head?, a ∈ S

def P234Suf {V : Type} (E : V → V → Prop) (T : Set V) (v : V) (t : List V) : Prop :=
  List.IsChain E (v :: t) ∧ ∃ b ∈ (v :: t).getLast?, b ∈ T

lemma p234_split {V : Type} {E : V → V → Prop} {S T : Set V} {s t : List V} {v : V}
    (h : IsPath E S T (s ++ v :: t)) : P234Pre E S v s ∧ P234Suf E T v t := by
  obtain ⟨hc, _, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have he : s ++ v :: t = (s ++ [v]) ++ t := by simp
    rw [he] at hc
    exact hc.left_of_append
  · refine ⟨a, ?_, haS⟩
    cases s with
    | nil => simpa using ha
    | cons c s' => simpa using ha
  · exact hc.right_of_append
  · refine ⟨b, ?_, hbT⟩
    cases t with
    | nil => simpa using hb
    | cons d t' => simpa [List.getLast?_append] using hb

lemma p234_glue {V : Type} {E : V → V → Prop} (hE : ∀ v, ¬ Relation.TransGen E v v)
    {S T : Set V} {s t : List V} {v : V}
    (hp : P234Pre E S v s) (hs : P234Suf E T v t) : IsPath E S T (s ++ v :: t) := by
  have hc : List.IsChain E (s ++ v :: t) := by
    rw [List.isChain_append]
    have h1 := List.isChain_append.mp hp.1
    refine ⟨h1.1, hs.1, ?_⟩
    intro x hx y hy
    have hyv : y = v := by simpa using hy.symm
    subst hyv
    exact h1.2.2 x hx y (by simp)
  refine ⟨hc, p234_nodup E hE _ hc, ?_, ?_⟩
  · obtain ⟨a, ha, haS⟩ := hp.2
    refine ⟨a, ?_, haS⟩
    cases s with
    | nil => simpa using ha
    | cons c s' => simpa using ha
  · obtain ⟨b, hb, hbT⟩ := hs.2
    refine ⟨b, ?_, hbT⟩
    cases t with
    | nil => simpa using hb
    | cons d t' => simpa [List.getLast?_append] using hb

lemma p234_fwd {V : Type} [Fintype V] (E : V → V → Prop) (S T : Set V)
    (H : ∀ x : V → ℝ, (∀ l, IsPath E S T l → (l.map x).sum = 0) → x = 0) :
    (∀ v, ∃ l, IsPath E S T l ∧ v ∈ l) ∧
     ∀ u, ∃ w, Relation.EqvGen (fun a b => ∃ c, c ∉ S ∧ E a c ∧ E b c) u w ∧
       (w ∈ T ∨ ∃ s ∈ S, E w s) := by
  classical
  have c1 : ∀ v, ∃ l, IsPath E S T l ∧ v ∈ l := by
    intro v
    by_contra hv
    have hv' : ∀ l, IsPath E S T l → v ∉ l := fun l hl hvl => hv ⟨l, hl, hvl⟩
    have h := H (fun j => if j = v then 1 else 0) (by
      intro l hl
      apply List.sum_eq_zero
      intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      have hav : a ≠ v := fun hav => hv' l hl (by rw [← hav]; exact ha)
      simp [hav])
    have := congrFun h v
    simp at this
  refine ⟨c1, ?_⟩
  by_contra h2
  obtain ⟨u, hu⟩ : ∃ u, ∀ w, Relation.EqvGen (fun a b => ∃ c, c ∉ S ∧ E a c ∧ E b c) u w →
      ¬ (w ∈ T ∨ ∃ s ∈ S, E w s) := by
    by_contra h
    apply h2
    intro u
    by_contra hu'
    apply h
    exact ⟨u, fun w hw hor => hu' ⟨w, hw, hor⟩⟩
  let R : V → V → Prop := Relation.EqvGen (fun a b => ∃ c, c ∉ S ∧ E a c ∧ E b c)
  let α : V → ℝ := fun a => if R u a then 1 else 0
  let β : V → ℝ := fun v => if v ∈ S then 0 else if ∃ p, E p v ∧ R u p then 1 else 0
  have K : ∀ p v, E p v → α p = β v := by
    intro p v hpv
    by_cases hv : v ∈ S
    · have hp : ¬ R u p := fun hup => (hu p hup) (Or.inr ⟨v, hv, hpv⟩)
      simp [α, β, hv, hp]
    · by_cases hup : R u p
      · have hex : ∃ p', E p' v ∧ R u p' := ⟨p, hpv, hup⟩
        simp [α, β, hv, hup, hex]
      · have hex : ¬ ∃ p', E p' v ∧ R u p' := by
          rintro ⟨p', hp'v, hup'⟩
          exact hup (Relation.EqvGen.trans _ _ _ hup'
            (Relation.EqvGen.rel _ _ ⟨v, hv, hp'v, hpv⟩))
        simp [α, β, hv, hup, hex]
  have hsum : ∀ (l : List V) (a : V), List.IsChain E (a :: l) →
      ∀ z ∈ (a :: l).getLast?, ((a :: l).map (fun v => α v - β v)).sum = α z - β a := by
    intro l
    induction l with
    | nil =>
      intro a _ z hz
      have hz' : a = z := by simpa using hz
      subst hz'
      simp
    | cons b l ih =>
      intro a h z hz
      have h1 := List.isChain_cons.mp h
      have hab : E a b := h1.1 b (by simp)
      have hz' : z ∈ (b :: l).getLast? := by simpa [List.getLast?_cons_cons] using hz
      rw [List.map_cons, List.sum_cons, ih b h1.2 z hz', K a b hab]
      ring
  have hx0 : ∀ v, α v = β v := by
    have h := H (fun v => α v - β v) (by
      intro l hl
      obtain ⟨hc, _, ⟨a, ha, haS⟩, ⟨z, hz, hzT⟩⟩ := hl
      cases l with
      | nil => simp at ha
      | cons a' l' =>
        have haa : a = a' := by simpa using ha.symm
        subst haa
        rw [hsum l' a hc z hz]
        have hz0 : α z = 0 := by
          have : ¬ R u z := fun hh => (hu z hh) (Or.inl hzT)
          simp [α, this]
        have ha0 : β a = 0 := by simp [β, haS]
        rw [hz0, ha0]; ring)
    intro v
    have := congrFun h v
    simpa [sub_eq_zero] using this
  have hconst : ∀ (l : List V) (a : V), List.IsChain E (a :: l) → ∀ v ∈ a :: l, α v = α a := by
    intro l
    induction l with
    | nil => intro a _ v hv; simp at hv; rw [hv]
    | cons b l ih =>
      intro a h v hv
      have h1 := List.isChain_cons.mp h
      have hab : E a b := h1.1 b (by simp)
      rcases List.mem_cons.mp hv with rfl | hv'
      · rfl
      · exact (ih b h1.2 v hv').trans ((hx0 b).trans (K a b hab).symm)
  obtain ⟨l, hl, hul⟩ := c1 u
  obtain ⟨hc, _, ⟨a, ha, haS⟩, _⟩ := hl
  cases l with
  | nil => simp at ha
  | cons a' l' =>
    have haa : a = a' := by simpa using ha.symm
    subst haa
    have h1 := hconst l' a hc u hul
    have h2 : α u = 1 := by simp [α, R, Relation.EqvGen.refl]
    have h3 : α a = 0 := by rw [hx0 a]; simp [β, haS]
    rw [h3] at h1
    rw [h2] at h1
    exact one_ne_zero h1

lemma p234_bwd {V : Type} [Fintype V] (E : V → V → Prop)
    (hE : ∀ v, ¬ Relation.TransGen E v v) (S T : Set V)
    (c1 : ∀ v, ∃ l, IsPath E S T l ∧ v ∈ l)
    (c2 : ∀ u, ∃ w, Relation.EqvGen (fun a b => ∃ c, c ∉ S ∧ E a c ∧ E b c) u w ∧
       (w ∈ T ∨ ∃ s ∈ S, E w s)) :
    ∀ x : V → ℝ, (∀ l, IsPath E S T l → (l.map x).sum = 0) → x = 0 := by
  intro x hx
  have key : ∀ v, ∃ a : ℝ, (∃ s, P234Pre E S v s) ∧
      ∀ s, P234Pre E S v s → (s.map x).sum + x v = a := by
    intro v
    obtain ⟨l, hl, hvl⟩ := c1 v
    obtain ⟨s0, t0, rfl⟩ := List.append_of_mem hvl
    obtain ⟨hp0, hs0⟩ := p234_split hl
    refine ⟨(s0.map x).sum + x v, ⟨s0, hp0⟩, ?_⟩
    intro s hs
    have h1 := hx _ hl
    have h2 := hx _ (p234_glue hE hs hs0)
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h1 h2
    linarith
  choose α hpre hα using key
  have hext : ∀ u v s, P234Pre E S u s → E u v → P234Pre E S v (s ++ [u]) := by
    intro u v s hp huv
    refine ⟨?_, ?_⟩
    · rw [List.isChain_append]
      have h1 := List.isChain_append.mp hp.1
      refine ⟨hp.1, by simp, ?_⟩
      intro a ha b hb
      have hau : a = u := by simpa using ha.symm
      have hbv : b = v := by simpa using hb.symm
      rw [hau, hbv]; exact huv
    · obtain ⟨a, ha, haS⟩ := hp.2
      refine ⟨a, ?_, haS⟩
      simpa [List.head?_append] using ha
  have hedge : ∀ u v, E u v → α v = α u + x v := by
    intro u v huv
    obtain ⟨s, hs⟩ := hpre u
    have h1 := hα u s hs
    have h2 := hα v (s ++ [u]) (hext u v s hs huv)
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil] at h2
    linarith
  have hsrc : ∀ v ∈ S, α v = x v := by
    intro v hv
    have h := hα v [] ⟨by simp, ⟨v, by simp, hv⟩⟩
    simpa using h.symm
  have hu0 : ∀ u v, E u v → v ∈ S → α u = 0 := by
    intro u v huv hv
    have h1 := hedge u v huv
    have h2 := hsrc v hv
    linarith
  have hT0 : ∀ t ∈ T, α t = 0 := by
    intro t ht
    obtain ⟨s, hs⟩ := hpre t
    have hsuf : P234Suf E T t [] := ⟨by simp, ⟨t, by simp, ht⟩⟩
    have h1 := hx _ (p234_glue hE hs hsuf)
    have h2 := hα t s hs
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
      List.sum_nil] at h1
    linarith
  have hR : ∀ a b, Relation.EqvGen (fun a b => ∃ c, c ∉ S ∧ E a c ∧ E b c) a b → α a = α b := by
    intro a b h
    induction h with
    | rel a b hab =>
      obtain ⟨c, _, hac, hbc⟩ := hab
      have := hedge a c hac
      have := hedge b c hbc
      linarith
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hzero : ∀ u, α u = 0 := by
    intro u
    obtain ⟨w, hw, hT | ⟨s, hs, hws⟩⟩ := c2 u
    · rw [hR u w hw]; exact hT0 w hT
    · rw [hR u w hw]; exact hu0 w s hws hs
  funext v
  by_cases hv : v ∈ S
  · have := hsrc v hv
    rw [hzero v] at this
    simpa using this.symm
  · obtain ⟨s, hs⟩ := hpre v
    have hne : s ≠ [] := by
      rintro rfl
      obtain ⟨a, ha, haS⟩ := hs.2
      have : a = v := by simpa using ha.symm
      exact hv (this ▸ haS)
    obtain ⟨u, hu⟩ : ∃ u, s.getLast? = some u := by
      cases h : s.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
      | some u => exact ⟨u, rfl⟩
    have huv : E u v := by
      have h1 := (List.isChain_append.mp hs.1).2.2
      exact h1 u hu v (by simp)
    have := hedge u v huv
    rw [hzero u, hzero v] at this
    simpa using this.symm

theorem OMA.solution : type_of% @OMA.S_mo_234343.main := by
  intro V _ E hE S T
  rw [p234_orth]
  constructor
  · intro H; exact p234_fwd E S T H
  · rintro ⟨c1, c2⟩; exact p234_bwd E hE S T c1 c2
