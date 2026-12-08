import OMAStatements.S_mo_484365

open OMA.S_mo_484365

namespace OMA.P484365

open MvPolynomial

theorem key (k : Type) [Field k] (d n : ℕ) (hd : 0 < d)
    (p : MvPolynomial (Fin d) k) :
    (∀ i : Fin d, p * X i ∈ (idealOfVars (Fin d) k) ^ (n + 1)) ↔ p ∈ (idealOfVars (Fin d) k) ^ n := by
  constructor
  · intro h
    rw [mem_pow_idealOfVars_iff]
    intro s hs
    have h0 := (mem_pow_idealOfVars_iff (n + 1) _).1 (h ⟨0, hd⟩) (s + Finsupp.single ⟨0, hd⟩ 1)
      (by rw [mem_support_iff, coeff_mul_X]; exact mem_support_iff.1 hs)
    have : Finsupp.degree (s + Finsupp.single (⟨0, hd⟩ : Fin d) 1) = Finsupp.degree s + 1 := by
      rw [map_add, Finsupp.degree_single]
    omega
  · intro hp i
    rw [pow_succ]
    exact Ideal.mul_mem_mul hp (Ideal.subset_span ⟨i, rfl⟩)

theorem X_pow_not_mem (k : Type) [Field k] (d n : ℕ) (hd : 0 < d) :
    (X (⟨0, hd⟩ : Fin d) : MvPolynomial (Fin d) k) ^ n ∉ (idealOfVars (Fin d) k) ^ (n + 1) := by
  intro h
  rw [X_pow_eq_monomial, mem_pow_idealOfVars_iff] at h
  have := h (Finsupp.single ⟨0, hd⟩ n) (by simp)
  simp at this

theorem sub_const_mem (k : Type) [Field k] (d : ℕ) (q : MvPolynomial (Fin d) k) :
    q - C (constantCoeff q) ∈ idealOfVars (Fin d) k := by
  have := (mem_pow_idealOfVars_iff' (σ := Fin d) (R := k) 1 (q - C (constantCoeff q))).2
  rw [← pow_one (idealOfVars (Fin d) k)]
  apply this
  intro s hs
  have h0 : s = 0 := by
    have := (Finsupp.degree_eq_zero_iff s).1 (by omega)
    exact this
  subst h0
  simp [constantCoeff_eq]

theorem one_not_mem (k : Type) [Field k] (d n : ℕ) :
    (1 : MvPolynomial (Fin d) k) ∉ (idealOfVars (Fin d) k) ^ (n + 1) := by
  intro h
  have := (C_mem_pow_idealOfVars_iff (σ := Fin d) (R := k) (n + 1) 1).1 (by simpa using h)
  simp at this

end OMA.P484365

open OMA.P484365 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_484365.main := by
  intro k _ d n hd
  simp only [TM, TR]
  set m : Ideal (MvPolynomial (Fin d) k) := Ideal.span (Set.range (X : Fin d → MvPolynomial (Fin d) k))
    with hmdef
  set π := Ideal.Quotient.mk (m ^ (n + 1)) with hπ
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hker : ∀ p, π p = 0 ↔ p ∈ m ^ (n + 1) := fun p => Ideal.Quotient.eq_zero_iff_mem
  have hbot : (Ideal.map π m) ^ (n + 1) = ⊥ := by
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  have hnt : Nontrivial (MvPolynomial (Fin d) k ⧸ m ^ (n + 1)) := by
    apply Ideal.Quotient.nontrivial_iff.2
    intro h
    exact one_not_mem k d n (h ▸ Submodule.mem_top)
  have hle : ∀ J : Ideal (MvPolynomial (Fin d) k ⧸ m ^ (n + 1)), J.IsMaximal → Ideal.map π m ≤ J := by
    intro J hJ y hy
    have h1 : y ^ (n + 1) = 0 := by
      have := Ideal.pow_mem_pow hy (n + 1)
      rw [hbot] at this
      simpa using this
    exact hJ.isPrime.mem_of_pow_mem (n + 1) (h1 ▸ J.zero_mem)
  have hmax : ∀ J : Ideal (MvPolynomial (Fin d) k ⧸ m ^ (n + 1)), J.IsMaximal → J = Ideal.map π m := by
    intro J hJ
    refine le_antisymm ?_ (hle J hJ)
    intro y hy
    obtain ⟨q, rfl⟩ := hsurj y
    have h1 : π (C (constantCoeff q)) ∈ J := by
      have h2 : π (q - C (constantCoeff q)) ∈ Ideal.map π m := Ideal.mem_map_of_mem π (sub_const_mem k d q)
      have h3 := J.sub_mem hy (hle J hJ h2)
      simpa using h3
    by_cases hc : constantCoeff q = 0
    · have : q ∈ m := by
        have := sub_const_mem k d q
        rwa [hc, map_zero, sub_zero] at this
      exact Ideal.mem_map_of_mem π this
    · exfalso
      have hu : IsUnit (π (C (constantCoeff q))) :=
        (isUnit_iff_ne_zero.2 hc).map (π.comp C)
      exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem J h1 hu)
  have hmaxl : (Ideal.map π m).IsMaximal := by
    obtain ⟨J, hJ⟩ := Ideal.exists_maximal (MvPolynomial (Fin d) k ⧸ m ^ (n + 1))
    rw [← hmax J hJ]
    exact hJ
  refine ⟨⟨hmaxl, hmax⟩, hbot, ?_, ?_⟩
  · intro h
    rw [← Ideal.map_pow] at h
    have h1 : π ((X (⟨0, hd⟩ : Fin d)) ^ n) ∈ (⊥ : Ideal _) :=
      h ▸ Ideal.mem_map_of_mem π (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (⟨0, hd⟩ : Fin d)) : X (⟨0, hd⟩ : Fin d) ∈ m) n)
    exact X_pow_not_mem k d n hd ((hker _).1 h1)
  · ext x
    obtain ⟨p, rfl⟩ := hsurj x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · intro h
      have h2 : ∀ i : Fin d, p * X i ∈ m ^ (n + 1) := by
        intro i
        rw [← hker, map_mul]
        exact h _ (Ideal.mem_map_of_mem π (Ideal.subset_span ⟨i, rfl⟩))
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem π ((key k d n hd p).1 h2)
    · intro h y hy
      have h3 := Ideal.mul_mem_mul h hy
      rw [← pow_succ (Ideal.map π m) n, hbot] at h3
      simpa using h3
