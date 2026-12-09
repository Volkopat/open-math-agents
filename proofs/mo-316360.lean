import OMAStatements.S_mo_316360

open OMA.S_mo_316360

theorem OMA.solution : type_of% @OMA.S_mo_316360.main := by
  intro p hp E _ _
  have hp0 : p ≠ 0 := hp.out.ne_zero
  refine ⟨?_, ?_⟩
  · intro K _ _
    have : CharP K p := charP_of_injective_algebraMap (algebraMap E K).injective p
    ext t
    show (t : K) ^ p * 1 = 1 ↔ t ∈ ({1} : Set Kˣ)
    simp only [mul_one, Set.mem_singleton_iff]
    constructor
    · intro h
      have h1 : ((t : K) - 1) ^ p = 0 := by
        rw [sub_pow_char, h, one_pow, sub_self]
      have h2 : (t : K) = 1 := by
        have := pow_eq_zero_iff hp0 |>.1 h1
        exact sub_eq_zero.1 this
      exact Units.ext h2
    · intro h
      subst h
      simp
  · refine ⟨AdjoinRoot ((Polynomial.X : Polynomial E) ^ p), inferInstance, inferInstance, ?_⟩
    set a : AdjoinRoot ((Polynomial.X : Polynomial E) ^ p) := AdjoinRoot.root _ with ha
    have hne : Nontrivial (AdjoinRoot ((Polynomial.X : Polynomial E) ^ p)) := by
      refine ⟨⟨1, 0, fun h => ?_⟩⟩
      have h3 : AdjoinRoot.mk ((Polynomial.X : Polynomial E) ^ p) 1 = 0 := by simpa using h
      rw [AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff] at h3
      have := h3 0 (Nat.pos_of_ne_zero hp0)
      simp at this
    have hch : CharP (AdjoinRoot ((Polynomial.X : Polynomial E) ^ p)) p :=
      charP_of_injective_algebraMap (algebraMap E (AdjoinRoot ((Polynomial.X : Polynomial E) ^ p))).injective p
    have hap : a ^ p = 0 := by
      have := AdjoinRoot.eval₂_root ((Polynomial.X : Polynomial E) ^ p)
      simpa [ha] using this
    have hpow : (1 + a) ^ p = 1 := by
      rw [add_pow_char, one_pow, hap, add_zero]
    refine ⟨Units.ofPowEqOne (1 + a) p hpow hp0, ?_, ?_⟩
    · show ((1 + a) : AdjoinRoot ((Polynomial.X : Polynomial E) ^ p)) ^ p * 1 = 1
      simp [hpow]
    · intro h
      have h1 : (1 + a) = 1 := by
        have := congrArg Units.val h
        simpa using this
      have h2 : a = 0 := by simpa using h1
      have h3 : AdjoinRoot.mk ((Polynomial.X : Polynomial E) ^ p) Polynomial.X = 0 := h2
      rw [AdjoinRoot.mk_eq_zero, Polynomial.X_pow_dvd_iff] at h3
      have := h3 1 (hp.out.one_lt)
      simp at this
