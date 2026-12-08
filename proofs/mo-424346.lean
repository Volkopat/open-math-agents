import OMAStatements.S_mo_424346

open OMA.S_mo_424346

universe u

lemma s_mo_424346_hom_ext {X Y : Obj.{u}} {f g : Hom X Y}
    (ha : f.a = g.a) (hb : f.b = g.b) : f = g := by
  cases f with
  | mk fa fb fc =>
    cases g with
    | mk ga gb gc =>
      dsimp at ha hb
      cases ha
      cases hb
      rfl

lemma s_mo_424346_pred_ext {C : Obj.{u}} {P Q : Pred C}
    (ha : P.a = Q.a) (hb : P.b = Q.b) : P = Q := by
  cases P with
  | mk pa pb pc =>
    cases Q with
    | mk qa qb qc =>
      dsimp at ha hb
      cases ha
      cases hb
      rfl

theorem OMA.solution : type_of% @OMA.S_mo_424346.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C P Q R
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
    · exact ⟨fun _ _ => True.intro, fun _ _ => True.intro⟩
    · constructor
      · intro h
        exact ⟨⟨fun c hc => (h.1 c hc).1, fun c hc => (h.2 c hc).1⟩,
          ⟨fun c hc => (h.1 c hc).2, fun c hc => (h.2 c hc).2⟩⟩
      · rintro ⟨hP, hQ⟩
        exact ⟨fun c hc => ⟨hP.1 c hc, hQ.1 c hc⟩,
          fun c hc => ⟨hP.2 c hc, hQ.2 c hc⟩⟩
    · constructor
      · intro h
        exact ⟨⟨fun c hc => h.1 c (Or.inl hc),
            fun c hc => h.2 c (Or.inl hc)⟩,
          ⟨fun c hc => h.1 c (Or.inr hc),
            fun c hc => h.2 c (Or.inr hc)⟩⟩
      · rintro ⟨hP, hQ⟩
        constructor
        · intro c hc
          exact hc.elim (fun hp => hP.1 c hp) (fun hq => hQ.1 c hq)
        · intro c hc
          exact hc.elim (fun hp => hP.2 c hp) (fun hq => hQ.2 c hq)
    · constructor
      · intro h
        constructor
        · intro c hc
          constructor
          · intro hp
            exact h.1 c ⟨hc, hp⟩
          · intro hp
            exact h.2 (C.r c) ⟨R.closed c hc, hp⟩
        · intro c hc hp
          exact h.2 c ⟨hc, hp⟩
      · intro h
        constructor
        · intro c hc
          exact (h.1 c hc.1).1 hc.2
        · intro c hc
          exact h.2 c hc.1 hc.2
  · intro C X P Q
    constructor
    · constructor
      · intro h
        exact ⟨fun z hz => h.1 z.1 ⟨z.2, hz⟩,
          fun z hz => h.2 z.1 ⟨z.2, hz⟩⟩
      · intro h
        constructor
        · intro c hc
          obtain ⟨x, hx⟩ := hc
          exact h.1 (c, x) hx
        · intro c hc
          obtain ⟨x, hx⟩ := hc
          exact h.2 (c, x) hx
    · constructor
      · intro h
        constructor
        · intro c hc
          constructor
          · intro x
            exact h.1 (c, x) hc
          · intro y
            exact h.2 (C.r c, y) (Q.closed c hc)
        · intro c hc y
          exact h.2 (c, y) hc
      · intro h
        constructor
        · intro z hz
          exact (h.1 z.1 hz).1 z.2
        · intro z hz
          exact h.2 z.1 hz z.2
  · intro C D X g P
    constructor
    · apply s_mo_424346_pred_ext <;> rfl
    · apply s_mo_424346_pred_ext
      · funext c
        apply propext
        change ((∀ x : X.A, P.a ((g.a c, x) : (prod D X).A)) ∧
                (∀ y : X.B, P.b ((D.r (g.a c), y) : (prod D X).B))) ↔
               ((∀ x : X.A, P.a ((g.a c, x) : (prod D X).A)) ∧
                (∀ y : X.B, P.b ((g.b (C.r c), y) : (prod D X).B)))
        constructor
        · rintro ⟨hx, hy⟩
          refine ⟨hx, ?_⟩
          intro y
          exact Eq.mp
            (congrArg (fun b => P.b ((b, y) : (prod D X).B)) (g.comm c))
            (hy y)
        · rintro ⟨hx, hy⟩
          refine ⟨hx, ?_⟩
          intro y
          exact Eq.mpr
            (congrArg (fun b => P.b ((b, y) : (prod D X).B)) (g.comm c))
            (hy y)
      · funext c
        apply propext
        change (∀ y : X.B, P.b ((g.b c, y) : (prod D X).B)) ↔
               (∀ y : X.B, P.b ((g.b c, y) : (prod D X).B))
        constructor <;> intro h <;> exact h
  · intro X P
    constructor
    · intro h
      exact ⟨fun x => h.1 ((x, x) : (prod X X).A) rfl,
        fun x => h.2 ((x, x) : (prod X X).B) rfl⟩
    · rintro ⟨ha, hb⟩
      constructor
      · intro z hz
        rcases z with ⟨x, y⟩
        change x = y at hz
        cases hz
        exact ha x
      · intro z hz
        rcases z with ⟨x, y⟩
        change x = y at hz
        cases hz
        exact hb x
  · intro C X P
    let lift : Hom C (power X) :=
      { a := fun c =>
          { a := fun x => P.a (c, x)
            b := fun y => P.b (C.r c, y)
            closed := fun x h => P.closed (c, x) h }
        b := fun c y => P.b (c, y)
        comm := fun _ => rfl }
    have hlift : pull (times lift X) (mem X) = P := by
      apply s_mo_424346_pred_ext <;> rfl
    refine ⟨lift, hlift, ?_⟩
    intro g hg
    apply s_mo_424346_hom_ext
    · funext c
      apply s_mo_424346_pred_ext
      · funext x
        exact congrFun (congrArg Pred.a hg) (c, x)
      · funext y
        calc
          (g.a c).b y = g.b (C.r c) y := congrFun (g.comm c) y
          _ = P.b (C.r c, y) := congrFun (congrArg Pred.b hg) (C.r c, y)
    · funext c
      funext y
      exact congrFun (congrArg Pred.b hg) (c, y)
  · intro X T
    constructor
    · let e : Hom X (const T) ≃ (X.B → T) :=
        { toFun := fun g => g.b
          invFun := fun f =>
            { a := fun x => f (X.r x)
              b := f
              comm := fun _ => rfl }
          left_inv := by
            intro g
            apply s_mo_424346_hom_ext
            · funext x
              exact (g.comm x).symm
            · rfl
          right_inv := by
            intro f
            rfl }
      exact ⟨e, fun _ => rfl⟩
    · let e : Hom (const T) X ≃ (T → X.A) :=
        { toFun := fun g => g.a
          invFun := fun f =>
            { a := f
              b := fun t => X.r (f t)
              comm := fun _ => rfl }
          left_inv := by
            intro g
            apply s_mo_424346_hom_ext
            · rfl
            · funext t
              exact g.comm t
          right_inv := by
            intro f
            rfl }
      exact ⟨e, fun _ => rfl⟩
