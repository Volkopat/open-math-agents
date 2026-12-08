import OMAStatements.S_mo_509602

open OMA.S_mo_509602

section aux

variable {L R : MapClass}

lemma ofs_E (h : IsOFS L R) {A X Y : Type} {l : A → X} {r : X → Y} (hl : L l) (hr : R r)
    {d : X → X} (h1 : d ∘ l = l) (h2 : r ∘ d = r) : d = id := by
  obtain ⟨-, -, -, -, ho⟩ := h
  obtain ⟨d0, -, hu⟩ := ho l r hl hr l r rfl
  exact (hu d ⟨h1, h2⟩).trans (hu id ⟨rfl, rfl⟩).symm

lemma ofs_R_of_orth (h : IsOFS L R) {X Y : Type} (r : X → Y)
    (hr : ∀ {A B : Type} (l : A → B), L l → Lifts l r) : R r := by
  obtain ⟨hiso, hcL, hcR, hfac, ho⟩ := h
  obtain ⟨Z, l, r2, hl, hr2, hf⟩ := hfac r
  obtain ⟨d, ⟨hd1, hd2⟩, -⟩ := hr l hl id r2 (by rw [← hf]; rfl)
  have h1 : (l ∘ d) ∘ l = l := by
    funext x
    have := congrFun hd1 x
    simp only [Function.comp_apply, id_eq] at this ⊢
    rw [this]
  have h2 : r2 ∘ (l ∘ d) = r2 := by
    funext z
    have := congrFun hd2 z
    simp only [Function.comp_apply] at this ⊢
    rw [← hf] at this
    exact this
  have h3 := ofs_E ⟨hiso, hcL, hcR, hfac, ho⟩ hl hr2 h1 h2
  have hb : Function.Bijective l := by
    constructor
    · intro x y hxy
      have a := congrFun hd1 x
      have b := congrFun hd1 y
      simp only [Function.comp_apply, id_eq] at a b
      rw [← a, ← b, hxy]
    · intro z
      refine ⟨d z, ?_⟩
      exact congrFun h3 z
  rw [← hf]
  exact hcR l r2 (hiso l hb).2 hr2

lemma ofs_t (h : IsOFS L R) : L (fun _ : Bool => ()) ∨ R (fun _ : Bool => ()) := by
  classical
  obtain ⟨hiso, hcL, hcR, hfac, ho⟩ := h
  obtain ⟨X, l, r, hl, hr, hf⟩ := hfac (fun _ : Bool => ())
  have hE := ofs_E (L := L) (R := R) ⟨hiso, hcL, hcR, hfac, ho⟩ hl hr
    (d := fun x => if x ∈ Set.range l then x else l true)
    (by funext a; exact if_pos ⟨a, rfl⟩) (by funext x; exact Subsingleton.elim _ _)
  have hs : Function.Surjective l := by
    intro x
    have := congrFun hE x
    by_cases hx : x ∈ Set.range l
    · exact hx
    · simp only [hx, if_false, id_eq] at this
      exact ⟨true, this⟩
  by_cases hinj : Function.Injective l
  · right
    rw [← hf]
    exact hcR l r (hiso l ⟨hinj, hs⟩).2 hr
  · left
    have h2 : l true = l false := by
      by_contra hne
      apply hinj
      intro a b hab
      cases a <;> cases b <;>
        first | rfl | exact (hne hab).elim | exact (hne hab.symm).elim
    have hr' : Function.Bijective r := by
      constructor
      · intro x y _
        obtain ⟨a, rfl⟩ := hs x
        obtain ⟨b, rfl⟩ := hs y
        cases a <;> cases b <;> first | rfl | exact h2 | exact h2.symm
      · intro _
        exact ⟨l true, rfl⟩
    rw [← hf]
    exact hcL l r hl (hiso r hr').1

lemma ofs_i (h : IsOFS L R) : L (fun _ : Empty => ()) ∨ R (fun _ : Empty => ()) := by
  classical
  obtain ⟨hiso, hcL, hcR, hfac, ho⟩ := h
  obtain ⟨X, l, r, hl, hr, hf⟩ := hfac (fun _ : Empty => ())
  have hE : ∀ d : X → X, d = id := fun d =>
    ofs_E (L := L) (R := R) ⟨hiso, hcL, hcR, hfac, ho⟩ hl hr
      (by funext e; exact e.elim) (by funext x; exact Subsingleton.elim _ _)
  have hsub : ∀ x y : X, x = y := by
    intro x y
    have := congrFun (hE (fun _ => y)) x
    exact (by simpa using this : y = x).symm
  by_cases hne : Nonempty X
  · left
    obtain ⟨x0⟩ := hne
    have hr' : Function.Bijective r := by
      constructor
      · intro x y _
        exact hsub x y
      · intro _
        exact ⟨x0, rfl⟩
    rw [← hf]
    exact hcL l r hl (hiso r hr').1
  · right
    have hl' : Function.Bijective l := by
      constructor
      · intro a; exact a.elim
      · intro x; exact (hne ⟨x⟩).elim
    rw [← hf]
    exact hcR l r (hiso l hl').2 hr

lemma ofs_caseI (h : IsOFS L R) (ht : R (fun _ : Bool => ())) :
    ∀ (A B : Type) (f : A → B), (L f ↔ Function.Bijective f) ∧ R f := by
  classical
  have hL : ∀ {A X : Type} (l : A → X), L l → Function.Bijective l := by
    intro A X l hl
    obtain ⟨-, -, -, -, ho⟩ := h
    constructor
    · intro a a' haa
      by_contra hne
      obtain ⟨d, ⟨hd1, -⟩, -⟩ := ho l (fun _ : Bool => ()) hl ht
        (fun x => decide (x = a)) (fun _ => ()) (by funext x; exact Subsingleton.elim _ _)
      have e1 := congrFun hd1 a
      have e2 := congrFun hd1 a'
      simp only [Function.comp_apply] at e1 e2
      rw [haa] at e1
      rw [e1] at e2
      simp [Ne.symm hne] at e2
    · intro x
      by_contra hx
      push Not at hx
      obtain ⟨d, ⟨hd1, -⟩, hu⟩ := ho l (fun _ : Bool => ()) hl ht
        (fun _ => true) (fun _ => ()) (by funext x; exact Subsingleton.elim _ _)
      have e1 := hu (fun _ => true) ⟨rfl, by funext y; exact Subsingleton.elim _ _⟩
      have e2 := hu (fun y => decide (y ∈ Set.range l))
        ⟨by funext a; simp, by funext y; exact Subsingleton.elim _ _⟩
      have e3 := congrFun (e2.trans e1.symm) x
      have : x ∈ Set.range l := by
        by_contra hc
        simp [hc] at e3
      obtain ⟨a, ha⟩ := this
      exact hx a ha
  intro A B f
  obtain ⟨hiso, hcL, hcR, hfac, ho⟩ := h
  refine ⟨⟨hL f, fun hb => (hiso f hb).1⟩, ?_⟩
  obtain ⟨X, l, r, hl, hr, hf⟩ := hfac f
  rw [← hf]
  exact hcR l r (hiso l (hL l hl)).2 hr

lemma ofs_lifts_si {A B X Y : Type} (l : A → B) (r : X → Y) (hl : Function.Surjective l)
    (hr : Function.Injective r) : Lifts l r := by
  intro u v hsq
  choose g hg using hl
  have key : ∀ a, u (g (l a)) = u a := by
    intro a
    apply hr
    have h1 := congrFun hsq (g (l a))
    have h2 := congrFun hsq a
    simp only [Function.comp_apply] at h1 h2
    rw [hg] at h1
    exact h1.trans h2.symm
  refine ⟨u ∘ g, ⟨?_, ?_⟩, ?_⟩
  · funext a
    exact key a
  · funext b
    have := congrFun hsq (g b)
    simp only [Function.comp_apply] at this ⊢
    rw [this, hg]
  · rintro d ⟨hd1, hd2⟩
    funext b
    have := congrFun hd1 (g b)
    simp only [Function.comp_apply] at this ⊢
    rw [← this, hg]

lemma ofs_Rinj (h : IsOFS L R) (ht : L (fun _ : Bool => ())) {X Y : Type} {r : X → Y}
    (hr : R r) : Function.Injective r := by
  obtain ⟨-, -, -, -, ho⟩ := h
  intro x y hxy
  obtain ⟨d, ⟨hd1, -⟩, -⟩ := ho (fun _ : Bool => ()) r ht hr (fun b => cond b x y)
    (fun _ => r x) (by funext b; cases b <;> simp [hxy])
  have e1 := congrFun hd1 true
  have e2 := congrFun hd1 false
  simp only [Function.comp_apply, cond_true, cond_false] at e1 e2
  exact e1.symm.trans e2

lemma ofs_s (h : IsOFS L R) (ht : L (fun _ : Bool => ())) :
    L (fun _ : Unit => true) ∨ R (fun _ : Unit => true) := by
  obtain ⟨hiso, hcL, hcR, hfac, ho⟩ := h
  obtain ⟨X, l, r, hl, hr, hf⟩ := hfac (fun _ : Unit => true)
  have hri := ofs_Rinj (L := L) (R := R) ⟨hiso, hcL, hcR, hfac, ho⟩ ht hr
  by_cases hs : Function.Surjective r
  · left
    rw [← hf]
    exact hcL l r hl (hiso r ⟨hri, hs⟩).1
  · right
    simp only [Function.Surjective, not_forall, not_exists] at hs
    obtain ⟨b, hb⟩ := hs
    have e : ∀ b c d : Bool, c ≠ b → d ≠ b → c = d := by decide
    have hsub : ∀ x y : X, x = y := fun x y => hri (e b _ _ (hb x) (hb y))
    have hl' : Function.Bijective l := by
      constructor
      · intro a a' _
        rfl
      · intro x
        exact ⟨(), hsub _ _⟩
    rw [← hf]
    exact hcR l r (hiso l hl').2 hr

lemma ofs_caseIII (h : IsOFS L R) (ht : L (fun _ : Bool => ()))
    (hs : R (fun _ : Unit => true)) :
    ∀ (A B : Type) (f : A → B), (L f ↔ Function.Surjective f) ∧ (R f ↔ Function.Injective f) := by
  classical
  have hLs : ∀ {A B : Type} (l : A → B), L l → Function.Surjective l := by
    intro A B l hl
    obtain ⟨-, -, -, -, ho⟩ := h
    obtain ⟨d, ⟨-, hd2⟩, -⟩ := ho l (fun _ : Unit => true) hl hs (fun _ => ())
      (fun b => decide (b ∈ Set.range l)) (by funext a; simp)
    intro b
    have := congrFun hd2 b
    simp only [Function.comp_apply] at this
    by_contra hc
    simp [hc] at this
  have hRi : ∀ {X Y : Type} (r : X → Y), Function.Injective r → R r := by
    intro X Y r hr
    apply ofs_R_of_orth h
    intro A B l hl
    exact ofs_lifts_si l r (hLs l hl) hr
  intro A B f
  obtain ⟨hiso, hcL, hcR, hfac, ho⟩ := h
  refine ⟨⟨hLs f, ?_⟩, ⟨ofs_Rinj ⟨hiso, hcL, hcR, hfac, ho⟩ ht, hRi f⟩⟩
  intro hf
  obtain ⟨X, l, r, hl, hr, hfe⟩ := hfac f
  have hri := ofs_Rinj (L := L) (R := R) ⟨hiso, hcL, hcR, hfac, ho⟩ ht hr
  have hrs : Function.Surjective r := by
    rw [← hfe] at hf
    exact Function.Surjective.of_comp hf
  rw [← hfe]
  exact hcL l r hl (hiso r ⟨hri, hrs⟩).1

lemma ofs_caseII (h : IsOFS L R) (ht : L (fun _ : Bool => ()))
    (hs : L (fun _ : Unit => true)) {X Y : Type} {r : X → Y} (hr : R r) (hx : Nonempty X) :
    Function.Bijective r := by
  obtain ⟨-, -, -, -, ho⟩ := id h
  refine ⟨ofs_Rinj h ht hr, ?_⟩
  obtain ⟨x0⟩ := hx
  intro y
  obtain ⟨d, ⟨-, hd2⟩, -⟩ := ho (fun _ : Unit => true) r hs hr (fun _ => x0)
    (fun b => cond b (r x0) y) (by funext a; rfl)
  have := congrFun hd2 false
  simp only [Function.comp_apply, cond_false] at this
  exact ⟨d false, this⟩

lemma ofs_caseIIa (h : IsOFS L R) (ht : L (fun _ : Bool => ()))
    (hs : L (fun _ : Unit => true)) (hi : L (fun _ : Empty => ())) :
    ∀ (A B : Type) (f : A → B), L f ∧ (R f ↔ Function.Bijective f) := by
  have hRb : ∀ {X Y : Type} (r : X → Y), R r → Function.Bijective r := by
    intro X Y r hr
    by_cases hx : Nonempty X
    · exact ofs_caseII h ht hs hr hx
    · refine ⟨fun a => (hx ⟨a⟩).elim, ?_⟩
      intro y
      obtain ⟨-, -, -, -, ho⟩ := h
      obtain ⟨d, -, -⟩ := ho (fun _ : Empty => ()) r hi hr (fun e => e.elim)
        (fun _ => y) (by funext e; exact e.elim)
      exact (hx ⟨d ()⟩).elim
  intro A B f
  obtain ⟨hiso, hcL, hcR, hfac, ho⟩ := h
  refine ⟨?_, ⟨hRb f, fun hb => (hiso f hb).2⟩⟩
  obtain ⟨X, l, r, hl, hr, hfe⟩ := hfac f
  rw [← hfe]
  exact hcL l r hl (hiso r (hRb r hr)).1

lemma ofs_caseIIb (h : IsOFS L R) (ht : L (fun _ : Bool => ()))
    (hs : L (fun _ : Unit => true)) (hi : R (fun _ : Empty => ())) :
    ∀ (A B : Type) (f : A → B),
      (L f ↔ (Nonempty B → Nonempty A)) ∧ (R f ↔ (Function.Bijective f ∨ IsEmpty A)) := by
  classical
  have hLn : ∀ {A B : Type} (l : A → B), L l → (Nonempty B → Nonempty A) := by
    intro A B l hl hB
    by_contra hA
    have hA' : IsEmpty A := not_nonempty_iff.mp hA
    obtain ⟨-, -, -, -, ho⟩ := h
    obtain ⟨d, -, -⟩ := ho l (fun _ : Empty => ()) hl hi (fun a => (hA'.false a).elim)
      (fun _ => ()) (by funext a; exact (hA'.false a).elim)
    obtain ⟨b⟩ := hB
    exact (d b).elim
  have hRe : ∀ {X Y : Type} (r : X → Y), R r → (Function.Bijective r ∨ IsEmpty X) := by
    intro X Y r hr
    by_cases hx : Nonempty X
    · exact Or.inl (ofs_caseII h ht hs hr hx)
    · exact Or.inr (not_nonempty_iff.mp hx)
  intro A B f
  obtain ⟨hiso, hcL, hcR, hfac, ho⟩ := h
  refine ⟨⟨hLn f, ?_⟩, ⟨hRe f, ?_⟩⟩
  · intro hf
    obtain ⟨X, l, r, hl, hr, hfe⟩ := hfac f
    rw [← hfe]
    by_cases hx : Nonempty X
    · exact hcL l r hl (hiso r (ofs_caseII ⟨hiso, hcL, hcR, hfac, ho⟩ ht hs hr hx)).1
    · have hA : IsEmpty A := ⟨fun a => hx ⟨l a⟩⟩
      have hB : IsEmpty B := not_nonempty_iff.mp (fun hb => (not_nonempty_iff.mpr hA) (hf hb))
      have hb : Function.Bijective (r ∘ l) := by
        constructor
        · intro a; exact (hA.false a).elim
        · intro b; exact (hB.false b).elim
      exact (hiso _ hb).1
  · rintro (hb | hA)
    · exact (hiso f hb).2
    · apply ofs_R_of_orth ⟨hiso, hcL, hcR, hfac, ho⟩
      intro A' B' l hl u v hsq
      have hA' : IsEmpty A' := ⟨fun a => hA.false (u a)⟩
      have hB' : IsEmpty B' := not_nonempty_iff.mp (fun hb => (not_nonempty_iff.mpr hA') (hLn l hl hb))
      refine ⟨fun b => (hB'.false b).elim, ⟨?_, ?_⟩, ?_⟩
      · funext a; exact (hA'.false a).elim
      · funext b; exact (hB'.false b).elim
      · intro d _
        funext b; exact (hB'.false b).elim

end aux

theorem OMA.solution : type_of% @OMA.S_mo_509602.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R h
    rcases ofs_t h with htL | htR
    · rcases ofs_s h htL with hsL | hsR
      · rcases ofs_i h with hiL | hiR
        · exact Or.inl (ofs_caseIIa h htL hsL hiL)
        · exact Or.inr (Or.inr (Or.inr (ofs_caseIIb h htL hsL hiR)))
      · exact Or.inr (Or.inr (Or.inl (ofs_caseIII h htL hsR)))
    · exact Or.inr (Or.inl (ofs_caseI h htR))
  · refine ⟨fun f hf => ⟨trivial, hf⟩, fun _ _ _ _ => trivial, fun f g hf hg => hg.comp hf,
      fun f => ⟨_, f, id, trivial, Function.bijective_id, rfl⟩, ?_⟩
    intro A B X Y l r _ hr u v hsq
    refine ⟨Function.surjInv hr.2 ∘ v, ⟨?_, ?_⟩, ?_⟩
    · funext a
      have := congrFun hsq a
      simp only [Function.comp_apply] at this ⊢
      rw [← this]
      exact Function.leftInverse_surjInv hr (u a)
    · funext b
      exact Function.rightInverse_surjInv hr.2 (v b)
    · rintro d ⟨-, hd2⟩
      funext b
      have := congrFun hd2 b
      simp only [Function.comp_apply] at this ⊢
      rw [← this]
      exact (Function.leftInverse_surjInv hr (d b)).symm
  · refine ⟨fun f hf => ⟨hf, trivial⟩, fun f g hf hg => hg.comp hf, fun _ _ _ _ => trivial,
      fun f => ⟨_, id, f, Function.bijective_id, trivial, rfl⟩, ?_⟩
    intro A B X Y l r hl _ u v hsq
    refine ⟨u ∘ Function.surjInv hl.2, ⟨?_, ?_⟩, ?_⟩
    · funext a
      simp only [Function.comp_apply]
      rw [Function.leftInverse_surjInv hl a]
    · funext b
      have := congrFun hsq (Function.surjInv hl.2 b)
      simp only [Function.comp_apply] at this ⊢
      rw [this, Function.rightInverse_surjInv hl.2 b]
    · rintro d ⟨hd1, -⟩
      funext b
      have := congrFun hd1 (Function.surjInv hl.2 b)
      simp only [Function.comp_apply] at this ⊢
      rw [← this, Function.rightInverse_surjInv hl.2 b]
  · refine ⟨fun f hf => ⟨hf.2, hf.1⟩, fun f g hf hg => hg.comp hf,
      fun f g hf hg => hg.comp hf,
      fun f => ⟨Set.range f, Set.rangeFactorization f, Subtype.val,
        Set.rangeFactorization_surjective, Subtype.val_injective, rfl⟩, ?_⟩
    intro A B X Y l r hl hr
    exact ofs_lifts_si l r hl hr
  · refine ⟨fun f hf => ⟨fun hb => ⟨(hf.2 hb.some).choose⟩, Or.inl hf⟩,
      fun f g hf hg hc => hf (hg hc), ?_, ?_, ?_⟩
    · rintro A B C f g (hf | hf) (hg | hg)
      · exact Or.inl (hg.comp hf)
      · exact Or.inr ⟨fun a => hg.false (f a)⟩
      · exact Or.inr hf
      · exact Or.inr hf
    · intro A B f
      by_cases hA : Nonempty A
      · exact ⟨B, f, id, fun _ => hA, Or.inl Function.bijective_id, rfl⟩
      · exact ⟨A, id, f, fun h => h, Or.inr (not_nonempty_iff.mp hA), rfl⟩
    · intro A B X Y l r hl hr u v hsq
      rcases hr with hr | hX
      · refine ⟨Function.surjInv hr.2 ∘ v, ⟨?_, ?_⟩, ?_⟩
        · funext a
          have := congrFun hsq a
          simp only [Function.comp_apply] at this ⊢
          rw [← this]
          exact Function.leftInverse_surjInv hr (u a)
        · funext b
          exact Function.rightInverse_surjInv hr.2 (v b)
        · rintro d ⟨-, hd2⟩
          funext b
          have := congrFun hd2 b
          simp only [Function.comp_apply] at this ⊢
          rw [← this]
          exact (Function.leftInverse_surjInv hr (d b)).symm
      · have hA : IsEmpty A := ⟨fun a => hX.false (u a)⟩
        have hB : IsEmpty B := not_nonempty_iff.mp (fun hb => (not_nonempty_iff.mpr hA) (hl hb))
        refine ⟨fun b => (hB.false b).elim, ⟨?_, ?_⟩, ?_⟩
        · funext a; exact (hA.false a).elim
        · funext b; exact (hB.false b).elim
        · intro d _
          funext b; exact (hB.false b).elim
