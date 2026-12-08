import OMAStatements.S_mo_373181

open OMA.S_mo_373181 NumberField

lemma natCard_quot_int (p : ℕ) (I : Ideal ℤ) (h : I = Ideal.span {(p : ℤ)}) :
    Nat.card (ℤ ⧸ I) = p := by
  subst h
  rw [Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

lemma frob_zeta (m : ℕ) (p : ℕ) (hpm : ¬ p ∣ m)
    (Q : Ideal (𝓞 (CyclotomicField m ℚ))) [Q.IsPrime]
    (hQ : Q.under ℤ = Ideal.span {(p : ℤ)})
    (σ : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ) (hσ : IsArithFrobAt ℤ σ Q)
    (ζ : 𝓞 (CyclotomicField m ℚ)) (hζ : ζ ^ m = 1) :
    σ • ζ = ζ ^ p := by
  have h1 := hσ.apply_of_pow_eq_one hζ (by
    intro h
    have : (m : ℤ) ∈ Q.under ℤ := by
      simpa [Ideal.under, Ideal.mem_comap] using h
    rw [hQ, Ideal.mem_span_singleton] at this
    exact hpm (by exact_mod_cast this))
  rw [natCard_quot_int p _ hQ] at h1
  exact h1

theorem OMA.solution : type_of% @OMA.S_mo_373181.main := by
  intro m hm p q hp hq hpm hqm Q Q' hQ hQ' hQp hQq σ τ hσ hτ
  have : NeZero m := ⟨hm.ne'⟩
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  have hz := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  set z := IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ) with hzdef
  let ζ : 𝓞 (CyclotomicField m ℚ) := ⟨z, hz.isIntegral hm⟩
  have hζm : ζ ^ m = 1 := Subtype.ext (by show z ^ m = 1; exact hz.pow_eq_one)
  have h1 := frob_zeta m p hpm Q hQp σ hσ ζ hζm
  have h2 := frob_zeta m q hqm Q' hQq τ hτ ζ hζm
  have e1 : σ z = z ^ p := congrArg Subtype.val h1
  have e2 : τ z = z ^ q := congrArg Subtype.val h2
  have hpow : z ^ p = z ^ q ↔ p ≡ q [MOD m] := by
    rw [(hz.isOfFinOrder hm.ne').pow_eq_pow_iff_modEq, ← hz.eq_orderOf]
  constructor
  · intro h
    subst h
    rw [e1] at e2
    exact hpow.1 e2
  · intro h
    have e3 : z ^ p = z ^ q := hpow.2 h
    have : σ.toAlgHom = τ.toAlgHom := by
      apply (hz.powerBasis ℚ).algHom_ext
      simp only [IsPrimitiveRoot.powerBasis_gen, AlgEquiv.coe_toAlgHom]
      rw [e1, e2, e3]
    exact AlgEquiv.coe_toAlgHom_injective this
