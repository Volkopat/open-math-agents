import OMAStatements.S_mo_157728

/-!
The join `Type ⋆ Type` (collage of two copies of the topos of sets along the terminal
profunctor) has no subobject classifier.

Proof idea: a terminal object must lie in the lower layer (no arrow goes from the lower
layer up), hence so does the codomain `Ω` of the truth arrow.  For the one-point set `1` in
the upper layer, the empty subobject `0 ⟶ 1` would be the pullback of `truth` along some
`χ : 1 ⟶ Ω`; but there is exactly one arrow from an upper object to a lower object, so the
identity square on `1` also commutes, and the pullback property would produce an arrow
`1 ⟶ 0` in the upper layer, i.e. a function from a point to the empty set.
-/

open CategoryTheory Limits

namespace OMA.P_mo_157728

/-- The empty subobject of the one-point set in the upper layer. -/
def m0 : (Join.left Empty : Join Type Type) ⟶ Join.left Unit :=
  ULift.up (TypeCat.ofHom (fun e => Empty.elim e))

lemma mono_m0 : Mono m0 := by
  constructor
  intro Z g h _
  cases Z with
  | left z =>
    apply ULift.ext
    ext x
    exact Empty.elim (g.down x)
  | right z => exact (Join.false_of_right_to_left g).elim

lemma key {Ω₀ Ω : Join Type Type} (truth : Ω₀ ⟶ Ω) (t0 : Join.right Unit ⟶ Ω₀)
    (χ₀ : Join.left Empty ⟶ Ω₀) (χ : Join.left Unit ⟶ Ω)
    (h : IsPullback m0 χ₀ χ truth) : False := by
  cases Ω₀ with
  | left a => exact Join.false_of_right_to_left t0
  | right b =>
    cases Ω with
    | left o => exact Join.false_of_right_to_left truth
    | right o =>
      have l : Join.left Unit ⟶ Join.left Empty :=
        h.lift (𝟙 _) (Join.edge Unit b) (Subsingleton.elim _ _)
      exact Empty.elim ((l : ULift (Unit ⟶ Empty)).down ())

end OMA.P_mo_157728

theorem OMA.solution : type_of% @OMA.S_mo_157728.main := by
  rintro ⟨⟨c⟩⟩
  have := OMA.P_mo_157728.mono_m0
  exact OMA.P_mo_157728.key c.truth (c.χ₀ _) (c.χ₀ _) (c.χ OMA.P_mo_157728.m0)
    (c.isPullback OMA.P_mo_157728.m0)
