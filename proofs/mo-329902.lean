import OMAStatements.S_mo_329902

open OMA.S_mo_329902
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace OMAHelp

variable {R : Type} [CommRing R] [IsDomain R]

noncomputable def Phi (x : PrimeSpectrum R) :
    (Spec.structureSheaf R).presheaf.stalk x →+* FractionRing R :=
  IsLocalization.lift (M := x.asIdeal.primeCompl) (g := algebraMap R (FractionRing R))
    (fun y => by
      have h0 : (y : R) ≠ 0 := fun h => y.2 (h ▸ x.asIdeal.zero_mem)
      exact isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).mpr h0))

lemma Phi_algebraMap (x : PrimeSpectrum R) (r : R) :
    Phi x (algebraMap R ((Spec.structureSheaf R).presheaf.stalk x) r) =
      algebraMap R (FractionRing R) r :=
  IsLocalization.lift_eq _ _

lemma Phi_injective (x : PrimeSpectrum R) : Function.Injective (Phi x) := by
  rw [Phi, IsLocalization.lift_injective_iff]
  intro a b
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists x.asIdeal.primeCompl _).mp h
    have hc0 : (c : R) ≠ 0 := fun h => c.2 (h ▸ x.asIdeal.zero_mem)
    have : a = b := mul_left_cancel₀ hc0 hc
    rw [this]
  · intro h
    rw [IsFractionRing.injective R (FractionRing R) h]

noncomputable instance openAlg (U : Opens (PrimeSpectrum R)) :
    Algebra R ((Spec.structureSheaf R).obj.obj (op U)) := StructureSheaf.openAlgebra R (op U)

noncomputable def Psi (U : Opens (PrimeSpectrum R)) (x : PrimeSpectrum R) (hx : x ∈ U) :
    (Spec.structureSheaf R).presheaf.obj (op U) →+* FractionRing R :=
  (Phi x).comp ((Spec.structureSheaf R).presheaf.germ U x hx).hom

lemma Psi_algebraMap (U : Opens (PrimeSpectrum R)) (x : PrimeSpectrum R) (hx : x ∈ U) (r : R) :
    Psi U x hx (algebraMap R ((Spec.structureSheaf R).obj.obj (op U)) r) =
      algebraMap R (FractionRing R) r := by
  have h := StructureSheaf.algebraMap_germ_apply U x hx r
  rw [← Phi_algebraMap x r]
  exact congrArg (Phi x) h

lemma Psi_res {U V : Opens (PrimeSpectrum R)} (h : U ≤ V) (x : PrimeSpectrum R) (hx : x ∈ U)
    (s : (Spec.structureSheaf R).presheaf.obj (op V)) :
    Psi U x hx ((Spec.structureSheaf R).1.map (homOfLE h).op s) = Psi V x (h hx) s :=
  congrArg (Phi x) (TopCat.Presheaf.germ_res_apply (Spec.structureSheaf R).presheaf
    (homOfLE h) x hx s)

lemma Psi_eq (U : Opens (PrimeSpectrum R)) (x : PrimeSpectrum R) (hx : x ∈ U)
    (hη : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ U)
    (s : (Spec.structureSheaf R).presheaf.obj (op U)) :
    Psi U x hx s = Psi U ⟨⊥, Ideal.isPrime_bot⟩ hη s := by
  have hle : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ≤ x := bot_le
  have hsp : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ⤳ x := (PrimeSpectrum.le_iff_specializes _ _).mp hle
  have hg := (Spec.structureSheaf R).presheaf.germ_stalkSpecializes hx hsp
  have key : (Phi ⟨⊥, Ideal.isPrime_bot⟩).comp
      ((Spec.structureSheaf R).presheaf.stalkSpecializes hsp).hom = Phi x := by
    apply IsLocalization.ringHom_ext x.asIdeal.primeCompl
    ext r
    have e1 : ((Spec.structureSheaf R).presheaf.stalkSpecializes hsp).hom
        (algebraMap R ((Spec.structureSheaf R).presheaf.stalk x) r) =
        algebraMap R ((Spec.structureSheaf R).presheaf.stalk (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)) r :=
      StructureSheaf.toStalk_stalkSpecializes_apply hsp r
    simp only [RingHom.comp_apply]
    rw [e1, Phi_algebraMap, Phi_algebraMap]
  change Phi x (((Spec.structureSheaf R).presheaf.germ U x hx).hom s) =
    Phi ⟨⊥, Ideal.isPrime_bot⟩ (((Spec.structureSheaf R).presheaf.germ U ⟨⊥, Ideal.isPrime_bot⟩ hη).hom s)
  rw [← key, ← hg]
  rfl

noncomputable instance stalkLoc (x : PrimeSpectrum R) :
    IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk x) x.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk R x

noncomputable instance basicOpenLoc (f : R) :
    IsLocalization.Away f ((Spec.structureSheaf R).obj.obj (op (PrimeSpectrum.basicOpen f))) :=
  StructureSheaf.IsLocalization.to_basicOpen R f

lemma Psi_fraction (U : Opens (PrimeSpectrum R)) (x : PrimeSpectrum R) (hx : x ∈ U)
    (s : (Spec.structureSheaf R).presheaf.obj (op U)) :
    ∃ c d : R, d ∉ x.asIdeal ∧
      Psi U x hx s * algebraMap R (FractionRing R) d = algebraMap R (FractionRing R) c := by
  obtain ⟨⟨c, d⟩, hcd⟩ := IsLocalization.mk'_surjective x.asIdeal.primeCompl
    (((Spec.structureSheaf R).presheaf.germ U x hx).hom s)
  refine ⟨c, d, d.2, ?_⟩
  have h2 : Psi U x hx s = Phi x (IsLocalization.mk' _ c d) := by
    exact (congrArg (Phi x) hcd).symm
  rw [h2]
  have h3 := IsLocalization.mk'_spec ((Spec.structureSheaf R).presheaf.stalk x) c d
  have h4 := congrArg (Phi x) h3
  rw [map_mul, Phi_algebraMap, Phi_algebraMap] at h4
  exact h4

section UFD

variable [UniqueFactorizationMonoid R] [IsNoetherianRing R]

lemma exists_f (I : Ideal R) (hI : I ≠ ⊥) :
    ∃ f : R, (∀ x : PrimeSpectrum R, ¬ I ≤ x.asIdeal → f ∉ x.asIdeal) ∧
      ∀ π : R, Prime π → I ≤ Ideal.span {π} → π ∣ f := by
  classical
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  let g : Ideal R → R := fun Q =>
    if h : ∃ ρ : R, Prime ρ ∧ Q = Ideal.span {ρ} then h.choose else 1
  refine ⟨∏ Q ∈ hfin.toFinset, g Q, ?_, ?_⟩
  · intro x hx hmem
    have := x.isPrime
    obtain ⟨Q, hQ, hgQ⟩ := (Ideal.IsPrime.prod_mem_iff).mp hmem
    have hQ' := hfin.mem_toFinset.mp hQ
    by_cases h : ∃ ρ : R, Prime ρ ∧ Q = Ideal.span {ρ}
    · have e : g Q = h.choose := dif_pos h
      rw [e] at hgQ
      apply hx
      refine le_trans hQ'.1.2 ?_
      rw [h.choose_spec.2]
      exact (Ideal.span_singleton_le_iff_mem _).mpr hgQ
    · have e : g Q = 1 := dif_neg h
      rw [e] at hgQ
      exact (Ideal.IsPrime.one_notMem x.isPrime) hgQ
  · intro π hπ hIπ
    have hpr : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    obtain ⟨Q, hQ, hQle⟩ := Ideal.exists_minimalPrimes_le hIπ
    have hQp : Q.IsPrime := hQ.1.1
    have hQne : Q ≠ ⊥ := by
      intro h
      apply hI
      have := hQ.1.2
      rw [h] at this
      exact le_bot_iff.mp this
    obtain ⟨ρ, hρQ, hρp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hQp hQne
    have hπρ : π ∣ ρ := Ideal.mem_span_singleton.mp (hQle hρQ)
    obtain ⟨u, hu⟩ := hπρ
    have hπQ : π ∈ Q := by
      rcases hρp.irreducible.isUnit_or_isUnit hu with h | h
      · exact absurd h hπ.not_isUnit
      · obtain ⟨v, hv⟩ := h.exists_right_inv
        have e : π = ρ * v := by
          calc π = π * (u * v) := by rw [hv, mul_one]
            _ = ρ * v := by rw [hu, mul_assoc]
        rw [e]
        exact Q.mul_mem_right v hρQ
    have hQeq : Q = Ideal.span {π} :=
      le_antisymm hQle ((Ideal.span_singleton_le_iff_mem _).mpr hπQ)
    have h : ∃ ρ : R, Prime ρ ∧ Q = Ideal.span {ρ} := ⟨π, hπ, hQeq⟩
    have e : g Q = h.choose := dif_pos h
    have hdvd : π ∣ g Q := by
      rw [e]
      have : h.choose ∈ Q := by
        exact h.choose_spec.2.ge (Ideal.mem_span_singleton_self _)
      exact Ideal.mem_span_singleton.mp (hQle this)
    exact dvd_trans hdvd (Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.mpr hQ))

omit [IsDomain R] [IsNoetherianRing R] in
lemma exists_pow_dvd (f b : R) (hb : b ≠ 0) (h : ∀ π : R, Prime π → π ∣ b → π ∣ f) :
    ∃ n : ℕ, b ∣ f ^ n := by
  induction b using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hb
  | h₂ x hx => exact ⟨0, by simpa using hx.dvd⟩
  | h₃ a p ha hp ih =>
    obtain ⟨n, hn⟩ := ih ha (fun π hπ hπa => h π hπ (dvd_mul_of_dvd_right hπa p))
    refine ⟨n + 1, ?_⟩
    rw [pow_succ']
    exact mul_dvd_mul (h p hp (dvd_mul_right p a)) hn

lemma key (U : Opens (PrimeSpectrum R)) (hη : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ U) :
    ∃ (f : R) (h : U ≤ PrimeSpectrum.basicOpen f),
      Function.Surjective ((Spec.structureSheaf R).1.map (homOfLE h).op) := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal ((U : Set (PrimeSpectrum R))ᶜ)).mp
    U.2.isClosed_compl
  have hmem : ∀ x : PrimeSpectrum R, x ∈ U ↔ ¬ I ≤ x.asIdeal := by
    intro x
    have h1 : x ∈ (U : Set (PrimeSpectrum R))ᶜ ↔ I ≤ x.asIdeal := by
      rw [hI, PrimeSpectrum.mem_zeroLocus]
      exact SetLike.coe_subset_coe
    rw [← not_iff_not, ← h1]
    simp
  have hI0 : I ≠ ⊥ := by
    intro h
    exact (hmem _).mp hη (by rw [h])
  obtain ⟨f, hf1, hf2⟩ := exists_f I hI0
  have hUf : U ≤ PrimeSpectrum.basicOpen f := by
    intro x hx
    exact hf1 x ((hmem x).mp hx)
  have hf0 : f ≠ 0 := by
    intro h
    have := hf1 _ ((hmem _).mp hη)
    exact this (h ▸ Ideal.zero_mem _)
  refine ⟨f, hUf, ?_⟩
  intro s
  obtain ⟨a, b, hrel, hab⟩ := IsFractionRing.exists_reduced_fraction R (Psi U _ hη s)
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.coe_ne_zero b
  have hta : Psi U _ hη s * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a := by
    rw [← hab]
    exact IsLocalization.mk'_spec _ a b
  have claim : ∀ π : R, Prime π → π ∣ (b : R) → π ∣ f := by
    intro π hπ hπb
    by_contra hnf
    have hpr : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    let x : PrimeSpectrum R := ⟨Ideal.span {π}, hpr⟩
    have hx : x ∈ U := (hmem x).mpr (fun hle => hnf (hf2 π hπ hle))
    have hts : Psi U x hx s = Psi U _ hη s := Psi_eq U x hx hη s
    obtain ⟨c, d, hd, h1⟩ := Psi_fraction U x hx s
    rw [hts] at h1
    have h5 : algebraMap R (FractionRing R) (a * d) = algebraMap R (FractionRing R) (c * b) := by
      rw [map_mul, map_mul, ← hta, ← h1]
      ring
    have h6 : a * d = c * b := IsFractionRing.injective R (FractionRing R) h5
    have h7 : π ∣ a * d := by
      rw [h6]
      exact dvd_mul_of_dvd_right hπb c
    rcases hπ.dvd_or_dvd h7 with h8 | h8
    · exact hπ.not_isUnit (hrel h8 hπb)
    · exact hd (Ideal.mem_span_singleton.mpr h8)
  obtain ⟨n, e, he⟩ := exists_pow_dvd f b hb0 claim
  have hfn : algebraMap R (FractionRing R) (f ^ n) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]
    exact pow_ne_zero n hf0
  let s' : (Spec.structureSheaf R).obj.obj (op (PrimeSpectrum.basicOpen f)) :=
    IsLocalization.mk' ((Spec.structureSheaf R).obj.obj (op (PrimeSpectrum.basicOpen f)))
      (a * e) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
  refine ⟨s', ?_⟩
  apply TopCat.Presheaf.section_ext (Spec.structureSheaf R) U
  intro x hx
  apply Phi_injective x
  have hs : Psi U x hx s = Psi U _ hη s := Psi_eq U x hx hη s
  show Psi U x hx ((Spec.structureSheaf R).1.map (homOfLE hUf).op s') = Psi U x hx s
  rw [hs, Psi_res hUf x hx s']
  have hmul : Psi _ x (hUf hx) s' * algebraMap R (FractionRing R) (f ^ n) =
      algebraMap R (FractionRing R) (a * e) := by
    have h1 := IsLocalization.mk'_spec ((Spec.structureSheaf R).obj.obj
      (op (PrimeSpectrum.basicOpen f))) (a * e) (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
    have e1 := Psi_algebraMap (PrimeSpectrum.basicOpen f) x (hUf hx) (f ^ n)
    have e2 := Psi_algebraMap (PrimeSpectrum.basicOpen f) x (hUf hx) (a * e)
    rw [← e1, ← e2, ← map_mul]
    exact congrArg (Psi _ x (hUf hx)) h1
  have ht : Psi U _ hη s * algebraMap R (FractionRing R) (f ^ n) =
      algebraMap R (FractionRing R) (a * e) := by
    rw [he, map_mul, ← mul_assoc, hta, map_mul]
  exact mul_right_cancel₀ hfn (hmul.trans ht.symm)

end UFD

end OMAHelp

theorem OMA.solution : type_of% @OMA.S_mo_329902.main := by
  intro R _ _ _ _ U
  have hsurj : ∃ (f : R) (h : U ≤ PrimeSpectrum.basicOpen f),
      Function.Surjective ((Spec.structureSheaf R).1.map (homOfLE h).op) := by
    by_cases hη : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ U
    · exact OMAHelp.key U hη
    · have hno : ∀ x : PrimeSpectrum R, x ∉ U := by
        intro x hx
        apply hη
        exact ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le).mem_open U.2 hx
      refine ⟨1, fun x hx => absurd hx (hno x), ?_⟩
      intro s
      refine ⟨0, ?_⟩
      apply TopCat.Presheaf.section_ext (Spec.structureSheaf R) U
      intro x hx
      exact absurd hx (hno x)
  refine ⟨?_, hsurj⟩
  obtain ⟨f, h, hs⟩ := hsurj
  have : IsNoetherianRing ((Spec.structureSheaf R).obj.obj (op (PrimeSpectrum.basicOpen f))) :=
    IsLocalization.isNoetherianRing (Submonoid.powers f) _ inferInstance
  exact isNoetherianRing_of_surjective
    ((Spec.structureSheaf R).obj.obj (op (PrimeSpectrum.basicOpen f)))
    ((Spec.structureSheaf R).obj.obj (op U))
    ((Spec.structureSheaf R).1.map (homOfLE h).op).hom hs
