import OMAStatements.S_mo_182674

open OMA.S_mo_182674

theorem OMA.solution : type_of% @OMA.S_mo_182674.main := by
  intro ζ hζ
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    by
      change IsCyclotomicExtension {257} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (hζ.isIntegral (by norm_num)).tower_top.isAlgebraic]
      exact hζ.adjoin_isCyclotomicExtension ℚ
  let e : ((IntermediateField.adjoin ℚ {ζ}) ≃ₐ[ℚ] (IntermediateField.adjoin ℚ {ζ})) ≃*
      (ZMod 257)ˣ :=
    IsCyclotomicExtension.autEquivPow (n := 257) (K := ℚ) (IntermediateField.adjoin ℚ {ζ})
      (Polynomial.cyclotomic.irreducible_rat (by norm_num))
  constructor
  · exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  · rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units]
