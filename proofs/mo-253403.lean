import OMAStatements.S_mo_253403

open OMA.S_mo_253403
open Polynomial IntermediateField Module

lemma galois_of_algclosed (K U : Type) [Field K] [Field U] [Algebra K U] [IsAlgClosed U]
    [CharZero U] [FiniteDimensional K U] : IsGalois K U := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K U).injective).mpr inferInstance
  have : IsAlgClosure K U := ⟨inferInstance, inferInstance⟩
  exact { to_isSeparable := inferInstance, to_normal := inferInstance }

lemma exists_cyclic_sub (p : ℕ) (hp : p.Prime) (e : ℕ) (he : 1 ≤ e) (K U : Type) [Field K]
    [Field U] [Algebra K U] [IsAlgClosed U] [CharZero U] [FiniteDimensional K U]
    (hdim : finrank K U = p ^ e) :
    ∃ L : IntermediateField K U, finrank K L = p ∧ IsGalois K L := by
  have := galois_of_algclosed K U
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (U ≃ₐ[K] U) = p ^ e := by
    rw [IsGalois.card_aut_eq_finrank, hdim]
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := U ≃ₐ[K] U) p
    (n := e - 1) (by rw [hcard]; exact pow_dvd_pow p (Nat.sub_le e 1))
  have hidx : H.index = p := by
    have h1 := H.card_mul_index
    rw [hH, hcard] at h1
    have : p ^ (e - 1) * p = p ^ e := by
      rw [← pow_succ]; congr 1; omega
    have hpos : 0 < p ^ (e - 1) := pow_pos hp.pos _
    nlinarith [this, h1]
  have hnorm : H.Normal := by
    apply Subgroup.normal_of_index_eq_minFac_card
    rw [hidx, hcard, Nat.Prime.pow_minFac hp (by omega)]
  refine ⟨IntermediateField.fixedField H, ?_, inferInstance⟩
  have h1 := Module.finrank_mul_finrank K (IntermediateField.fixedField H) U
  rw [IntermediateField.finrank_fixedField_eq_card, hH, hdim] at h1
  have hpos : 0 < p ^ (e - 1) := pow_pos hp.pos _
  have : p ^ e = p ^ (e - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  rw [this] at h1
  nlinarith [h1]

lemma core (p : ℕ) (hp : p.Prime) (e : ℕ) (he : 1 ≤ e) (K U : Type) [Field K]
    [Field U] [Algebra K U] [IsAlgClosed U] [CharZero U] [FiniteDimensional K U]
    (hdim : finrank K U = p ^ e) (hζ : (primitiveRoots p K).Nonempty)
    (hirr : ∀ c : K, (∀ b : K, b ^ p ≠ c) → ∀ m : ℕ, Irreducible (X ^ (p ^ m) - C c)) :
    False := by
  obtain ⟨L, hL, hgal⟩ := exists_cyclic_sub p hp e he K U hdim
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic (L ≃ₐ[K] L) := by
    apply isCyclic_of_prime_card (p := p)
    rw [IsGalois.card_aut_eq_finrank, hL]
  have hK : (primitiveRoots (finrank K L) K).Nonempty := by rw [hL]; exact hζ
  obtain ⟨α, ⟨c, hc⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic K L hK
  have hirr1 := irreducible_X_pow_sub_C_of_root_adjoin_eq_top hc.symm hα
  rw [hL] at hirr1
  have hnp : ∀ b : K, b ^ p ≠ c := fun b =>
    pow_ne_of_irreducible_X_pow_sub_C hirr1 (dvd_refl p) hp.ne_one b
  have hm := hirr c hnp (e + 1)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K U c) (pow_pos hp.pos (e + 1))
  have hroot : aeval β (X ^ (p ^ (e + 1)) - C c : K[X]) = 0 := by
    simp [hβ]
  have hmin : minpoly K β = X ^ (p ^ (e + 1)) - C c :=
    (minpoly.eq_of_irreducible_of_monic hm hroot (monic_X_pow_sub_C _ (pow_pos hp.pos _).ne')).symm
  have hint : IsIntegral K β := IsIntegral.of_finite K β
  have h1 := Module.finrank_mul_finrank K K⟮β⟯ U
  rw [IntermediateField.adjoin.finrank hint, hmin, natDegree_X_pow_sub_C, hdim] at h1
  have hd : p ^ (e + 1) ∣ p ^ e := ⟨_, h1.symm⟩
  have := Nat.le_of_dvd (pow_pos hp.pos e) hd
  have h2 : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
  omega

lemma irr_two {K : Type} [Field K] (hi : ∃ i : K, i ^ 2 = -1) {a : K}
    (ha : ∀ b : K, b ^ 2 ≠ a) : ∀ n : ℕ, Irreducible (X ^ (2 ^ n) - C a) := by
  intro n
  induction n with
  | zero => simpa using irreducible_X_sub_C a
  | succ n ih =>
    have h : X ^ (2 ^ (n + 1)) - C a = X ^ (2 * 2 ^ n) - C a := by rw [pow_succ']
    rw [h]
    apply X_pow_mul_sub_C_irreducible ih
    intro E _ _ x hx
    have hint : IsIntegral K x := not_not.mp fun h ↦ by
      simpa only [degree_zero, degree_X_pow_sub_C (pow_pos two_pos n), WithBot.natCast_ne_bot] using
        congr_arg degree (hx.symm.trans (dif_neg h))
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro b hb
    have hN : (Algebra.norm K b) ^ 2 = Algebra.norm K (AdjoinSimple.gen K x) := by
      rw [← map_pow, hb]
    rw [← adjoin.powerBasis_gen hint, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly] at hN
    rw [adjoin.powerBasis_gen, minpoly_gen, hx, adjoin.powerBasis_dim, hx, natDegree_X_pow_sub_C] at hN
    obtain ⟨i, hi⟩ := hi
    cases n with
    | zero =>
      simp at hN
      exact ha _ hN
    | succ n =>
      simp [coeff_X_pow, coeff_C] at hN
      have hev : Even (2 ^ (n + 1)) := Nat.even_pow.mpr ⟨even_two, by omega⟩
      have hne : (0 : ℕ) ≠ 2 ^ (n + 1) := (pow_pos two_pos _).ne
      rw [hev.neg_one_pow, if_neg hne] at hN
      apply ha (i * Algebra.norm K b)
      rw [mul_pow, hi, hN]
      ring


lemma zeta_mem (p : ℕ) (hp : p.Prime) (e : ℕ) (K U : Type) [Field K]
    [Field U] [Algebra K U] [IsAlgClosed U] [CharZero U] [FiniteDimensional K U]
    (hdim : finrank K U = p ^ e) : (primitiveRoots p K).Nonempty := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K U).injective).mpr inferInstance
  have : NeZero (p : U) := ⟨by exact_mod_cast hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot U p
  have hint : IsIntegral K ζ := IsIntegral.of_finite K ζ
  have hroot : aeval ζ (cyclotomic p K) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hζ.isRoot_cyclotomic hp.pos
  have hdvd := minpoly.dvd K ζ hroot
  have hle : (minpoly K ζ).natDegree ≤ p - 1 := by
    have := natDegree_le_of_dvd hdvd (cyclotomic_ne_zero p K)
    rwa [natDegree_cyclotomic, Nat.totient_prime hp] at this
  have h1 := Module.finrank_mul_finrank K K⟮ζ⟯ U
  rw [IntermediateField.adjoin.finrank hint, hdim] at h1
  have hd : (minpoly K ζ).natDegree ∣ p ^ e := ⟨_, h1.symm⟩
  obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hj0 : j = 0 := by
    by_contra hne
    have : p ≤ p ^ j := Nat.le_self_pow hne p
    have := hp.two_le
    omega
  have h1' : (minpoly K ζ).natDegree = 1 := by rw [hjeq, hj0]; simp
  rw [minpoly.natDegree_eq_one_iff] at h1'
  obtain ⟨k, hk⟩ := h1'
  refine ⟨k, ?_⟩
  rw [mem_primitiveRoots hp.pos]
  exact IsPrimitiveRoot.of_map_of_injective (f := algebraMap K U) (by rw [hk]; exact hζ)
    (algebraMap K U).injective

lemma field_version (K U : Type) [Field K]
    [Field U] [Algebra K U] [IsAlgClosed U] [CharZero U] [FiniteDimensional K U] :
    finrank K U ≤ 2 := by
  by_contra hcon
  push Not at hcon
  have hgal := galois_of_algclosed K U
  set n := finrank K U with hn
  by_cases hodd : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2
  · obtain ⟨p, hp, hpn, hp2⟩ := hodd
    have : Fact p.Prime := ⟨hp⟩
    have hcard : Nat.card (U ≃ₐ[K] U) = n := IsGalois.card_aut_eq_finrank K U
    obtain ⟨P⟩ : Nonempty (Sylow p (U ≃ₐ[K] U)) := inferInstance
    have hP := Sylow.card_eq_multiplicity P
    rw [hcard] at hP
    have hpos : 1 ≤ n.factorization p :=
      hp.factorization_pos_of_dvd (by omega) hpn
    have hdim : finrank (IntermediateField.fixedField (P : Subgroup (U ≃ₐ[K] U))) U
        = p ^ n.factorization p := by
      rw [IntermediateField.finrank_fixedField_eq_card, hP]
    exact core p hp (n.factorization p) hpos
      (IntermediateField.fixedField (P : Subgroup (U ≃ₐ[K] U))) U hdim
      (zeta_mem p hp _ _ U hdim)
      (fun c hc m => X_pow_sub_C_irreducible_of_prime_pow hp hp2 m hc)
  · push Not at hodd
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : U) (n := 2) two_pos
    have hint : IsIntegral K i := IsIntegral.of_finite K i
    have hroot : aeval i (X ^ 2 - C (-1) : K[X]) = 0 := by simp [hi]
    have hdeg : (minpoly K i).natDegree ≤ 2 := by
      have := natDegree_le_of_dvd (minpoly.dvd K i hroot) (X_pow_sub_C_ne_zero two_pos _)
      rwa [natDegree_X_pow_sub_C] at this
    have hn0 : n ≠ 0 := by omega
    have h1 := Module.finrank_mul_finrank K K⟮i⟯ U
    rw [IntermediateField.adjoin.finrank hint, ← hn] at h1
    have hm : finrank K⟮i⟯ U ∣ 2 ^ n.primeFactorsList.length := by
      have hn2 : n = 2 ^ n.primeFactorsList.length :=
        Nat.eq_prime_pow_of_unique_prime_dvd hn0 (fun {d} hd hdn => hodd d hd hdn)
      rw [← hn2]
      exact ⟨_, by rw [mul_comm]; exact h1.symm⟩
    obtain ⟨e', -, he'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
    have he1 : 1 ≤ e' := by
      by_contra hlt
      have he0 : e' = 0 := by omega
      rw [he0] at he'
      simp only [pow_zero] at he'
      rw [he', mul_one] at h1
      omega
    have hi' : ∃ j : K⟮i⟯, j ^ 2 = -1 :=
      ⟨⟨i, IntermediateField.mem_adjoin_simple_self K i⟩, Subtype.ext (by simpa using hi)⟩
    exact core 2 Nat.prime_two e' he1 K⟮i⟯ U he' (zeta_mem 2 Nat.prime_two e' K⟮i⟯ U he')
      (fun c hc m => irr_two hi' hc m)

theorem main_aux (U : Type) [Field U] [IsAlgClosed U] [CharZero U]
    (G : Type) [Group G] [Finite G] [MulSemiringAction G U] [FaithfulSMul G U] :
    Nat.card G ≤ 2 := by
  have := Fintype.ofFinite G
  have h := FixedPoints.finrank_eq_card G U
  rw [Nat.card_eq_fintype_card, ← h]
  exact field_version (FixedPoints.subfield G U) U

theorem OMA.solution : type_of% @OMA.S_mo_253403.main := by
  intro U _ _ _ G _ _ _ _
  exact main_aux U G
