import OMAStatements.S_mo_386183

open OMA.S_mo_386183

lemma mo386183_ann {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime] {E : Type}
    [AddCommGroup E] [Module R E] (ι : (R ⧸ p) →ₗ[R] E) (hι : Function.Injective ι)
    (y : R ⧸ p) (hy : y ≠ 0) (t : R) (h : t • ι y = 0) : t ∈ p := by
  rw [← map_smul, ← map_zero ι] at h
  have h1 := hι h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h2 : Ideal.Quotient.mk p (t * a) = 0 := by
    rw [map_mul]
    simpa [Algebra.smul_def] using h1
  rw [Ideal.Quotient.eq_zero_iff_mem] at h2
  rcases (Ideal.IsPrime.mem_or_mem inferInstance h2) with h3 | h3
  · exact h3
  · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mpr h3) hy

lemma mo386183_ess {R : Type} [CommRing R] (p : Ideal R) {E : Type}
    [AddCommGroup E] [Module R E] (ι : (R ⧸ p) →ₗ[R] E)
    (hess : ∀ N : Submodule R E, N ≠ ⊥ → N ⊓ LinearMap.range ι ≠ ⊥)
    (e : E) (he : e ≠ 0) : ∃ (r : R) (y : R ⧸ p), y ≠ 0 ∧ ι y = r • e ∧ r • e ≠ 0 := by
  have hne : Submodule.span R {e} ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]; exact he
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp (hess _ hne)
  obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.mp hz
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz1
  obtain ⟨y, hy⟩ := hz2
  refine ⟨r, y, ?_, hy, hz0⟩
  rintro rfl
  rw [map_zero] at hy
  exact hz0 hy.symm

lemma mo386183_mem {R : Type} [CommRing R] (p : Ideal R) (t : R) (ht : t ∈ p) (y : R ⧸ p) :
    t • y = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  have : t • Ideal.Quotient.mk p a = Ideal.Quotient.mk p (t * a) := by
    rw [map_mul, Algebra.smul_def]; rfl
  rw [this, Ideal.Quotient.eq_zero_iff_mem]
  exact p.mul_mem_right a ht

lemma mo386183_inj {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime] {E : Type}
    [AddCommGroup E] [Module R E] (ι : (R ⧸ p) →ₗ[R] E) (hι : Function.Injective ι)
    (hess : ∀ N : Submodule R E, N ≠ ⊥ → N ⊓ LinearMap.range ι ≠ ⊥)
    (s : R) (hs : s ∉ p) : Function.Injective (fun e : E => s • e) := by
  refine (injective_iff_map_eq_zero (AddMonoidHom.mk' (fun e : E => s • e) (smul_add s))).mpr ?_
  intro e he
  by_contra hne
  obtain ⟨r, y, hy, hyr, hr⟩ := mo386183_ess p ι hess e hne
  have : s • ι y = 0 := by
    rw [hyr, smul_comm]
    have : s • e = 0 := he
    rw [this, smul_zero]
  exact hs (mo386183_ann p ι hι y hy s this)

lemma mo386183_surj {R : Type} [CommRing R] {E : Type} [AddCommGroup E] [Module R E]
    [Module.Injective R E] (s : R) (h : Function.Injective (fun e : E => s • e)) :
    Function.Surjective (fun e : E => s • e) := by
  let σ : E →ₗ[R] E := s • LinearMap.id
  have hσ : Function.Injective σ := h
  let g : LinearMap.range σ →ₗ[R] E := (LinearEquiv.ofInjective σ hσ).symm.toLinearMap
  obtain ⟨H, hH⟩ := Module.Injective.extension_property R E (LinearMap.range σ) E
    (LinearMap.range σ).subtype (Submodule.injective_subtype _) g
  intro x
  refine ⟨H x, ?_⟩
  have key : H (σ x) = x := by
    have h1 := LinearMap.congr_fun hH (LinearEquiv.ofInjective σ hσ x)
    have h2 : (LinearEquiv.ofInjective σ hσ x : E) = σ x := rfl
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, h2] at h1
    rw [h1]
    exact (LinearEquiv.ofInjective σ hσ).symm_apply_apply x
  have h3 : σ x = s • x := rfl
  rw [h3, map_smul] at key
  exact key

theorem OMA.solution : type_of% @OMA.S_mo_386183.main := by
  intro R _ _ p _ E _ _ _ ι hι hess
  have hinj : ∀ s : R, s ∉ p → Function.Injective (fun e : E => s • e) :=
    fun s hs => mo386183_inj p ι hι hess s hs
  have hnt : Nontrivial (R ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
  have hass : associatedPrimes R E = {p} := by
    ext q
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hq
      obtain ⟨hqp, x, hx⟩ := (isAssociatedPrime_iff).mp hq
      have hx0 : x ≠ 0 := by
        rintro rfl
        apply hqp.ne_top
        rw [hx, Ideal.eq_top_iff_one]
        simp [Submodule.mem_colon_singleton]
      obtain ⟨r, y, hy, hyr, hr⟩ := mo386183_ess p ι hess x hx0
      have hrq : r ∉ q := by
        intro h
        rw [hx, Submodule.mem_colon_singleton] at h
        exact hr (by simpa using h)
      ext t
      constructor
      · intro ht
        rw [hx, Submodule.mem_colon_singleton] at ht
        apply mo386183_ann p ι hι y hy t
        rw [hyr, smul_comm]
        have : t • x = 0 := by simpa using ht
        rw [this, smul_zero]
      · intro ht
        have h0 : t • ι y = 0 := by rw [← map_smul, mo386183_mem p t ht y, map_zero]
        have h1 : t * r ∈ q := by
          rw [hx, Submodule.mem_colon_singleton]
          simp only [Submodule.mem_bot]
          rw [mul_smul, ← hyr]
          exact h0
        rcases hqp.mem_or_mem h1 with h2 | h2
        · exact h2
        · exact absurd h2 hrq
    · rintro rfl
      refine (isAssociatedPrime_iff).mpr ⟨inferInstance, ι 1, ?_⟩
      ext t
      rw [Submodule.mem_colon_singleton]
      simp only [Submodule.mem_bot]
      constructor
      · intro ht
        rw [← map_smul, mo386183_mem q t ht, map_zero]
      · intro ht
        exact mo386183_ann q ι hι 1 one_ne_zero t ht
  have htor : ∀ e : E, ∃ n : ℕ, ∀ a ∈ p ^ n, a • e = 0 := by
    intro e
    by_cases he : e = 0
    · exact ⟨0, fun a _ => by rw [he, smul_zero]⟩
    set M := Submodule.span R {e} with hM
    have hI : ∀ a : R, a ∈ Module.annihilator R M ↔ a • e = 0 := by
      intro a
      rw [Module.mem_annihilator]
      constructor
      · intro h
        exact congrArg Subtype.val (h ⟨e, Submodule.mem_span_singleton_self e⟩)
      · intro h m
        apply Subtype.ext
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp m.2
        show a • (m : E) = 0
        rw [← hc, smul_comm, h, smul_zero]
    have hne : Module.annihilator R M ≠ ⊤ := by
      intro h
      have : (1 : R) ∈ Module.annihilator R M := h ▸ Submodule.mem_top
      rw [hI, one_smul] at this
      exact he this
    have hall : ∀ q ∈ (Module.annihilator R M).minimalPrimes, q = p := by
      intro q hq
      have h1 := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R M hq
      have h2 : IsAssociatedPrime q E :=
        IsAssociatedPrime.map_of_injective M.subtype h1 (Submodule.injective_subtype M)
      have h3 : q ∈ ({p} : Set (Ideal R)) := hass ▸ h2
      exact h3
    obtain ⟨q0, hq0⟩ := Ideal.nonempty_minimalPrimes hne
    have hmin : (Module.annihilator R M).minimalPrimes = {p} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hall q0 hq0 ▸ hq0, hall⟩
    have hrad : (Module.annihilator R M).radical = p := by
      rw [← Ideal.sInf_minimalPrimes, hmin, sInf_singleton]
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := p)
      (J := Module.annihilator R M) (by rw [hrad]) (IsNoetherian.noetherian p)
    exact ⟨n, fun a ha => (hI a).mp (hn ha)⟩
  exact ⟨hass, fun s hs => ⟨hinj s hs, mo386183_surj s (hinj s hs)⟩, htor⟩
