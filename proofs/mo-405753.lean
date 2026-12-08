import OMAStatements.S_mo_405753

open OMA.S_mo_405753

lemma half_dim {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A B : V →ₗ[ℂ] V) (c : ℂ) (hc : c ≠ 0)
    (hA : ∀ x, A (A x) = x) (hB : ∀ x, B (B x) = c • x) (hAB : ∀ x, A (B x) = - B (A x)) :
    2 * Module.finrank ℂ (LinearMap.ker (A - LinearMap.id)) = Module.finrank ℂ V := by
  have hBinj : Function.Injective B := by
    intro x y hxy
    have h1 : c • x = c • y := by rw [← hB x, ← hB y, hxy]
    exact smul_right_injective V hc h1
  have mem1 : ∀ x, x ∈ LinearMap.ker (A - LinearMap.id) ↔ A x = x := by
    intro x
    simp [LinearMap.mem_ker, sub_eq_zero]
  have mem2 : ∀ x, x ∈ LinearMap.ker (A + LinearMap.id) ↔ A x = -x := by
    intro x
    simp [LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have le1 : Module.finrank ℂ (LinearMap.ker (A - LinearMap.id)) ≤
      Module.finrank ℂ (LinearMap.ker (A + LinearMap.id)) := by
    let g : LinearMap.ker (A - LinearMap.id) →ₗ[ℂ] LinearMap.ker (A + LinearMap.id) :=
      B.restrict (fun x hx => by
        rw [mem2, hAB, (mem1 x).1 hx])
    refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
    intro x y hxy
    apply Subtype.ext
    apply hBinj
    exact congrArg Subtype.val hxy
  have le2 : Module.finrank ℂ (LinearMap.ker (A + LinearMap.id)) ≤
      Module.finrank ℂ (LinearMap.ker (A - LinearMap.id)) := by
    let g : LinearMap.ker (A + LinearMap.id) →ₗ[ℂ] LinearMap.ker (A - LinearMap.id) :=
      B.restrict (fun x hx => by
        rw [mem1, hAB, (mem2 x).1 hx]; simp)
    refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
    intro x y hxy
    apply Subtype.ext
    apply hBinj
    exact congrArg Subtype.val hxy
  have heq := le_antisymm le1 le2
  have hsup : LinearMap.ker (A - LinearMap.id) ⊔ LinearMap.ker (A + LinearMap.id) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = (2 : ℂ)⁻¹ • (x + A x) + (2 : ℂ)⁻¹ • (x - A x) := by
      rw [← smul_add]
      have : x + A x + (x - A x) = (2 : ℂ) • x := by
        rw [two_smul]; abel
      rw [this, smul_smul]; norm_num
    rw [hx]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [mem1]
      simp only [map_smul, map_add, hA]
      rw [add_comm (A x) x]
    · rw [mem2]
      simp only [map_smul, map_sub, hA]
      rw [← smul_neg, neg_sub]
  have hinf : LinearMap.ker (A - LinearMap.id) ⊓ LinearMap.ker (A + LinearMap.id) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h1 := (mem1 x).1 hx.1
    have h2 := (mem2 x).1 hx.2
    have h3 : x = -x := h1.symm.trans h2
    have h4 : (2 : ℂ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h3]
      simp
    rcases smul_eq_zero.1 h4 with h | h
    · norm_num at h
    · simpa using h
  have key := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (A - LinearMap.id))
    (LinearMap.ker (A + LinearMap.id))
  rw [hsup, hinf, finrank_top, finrank_bot] at key
  omega

lemma exists_ortho (n : ℕ) (hn : 2 ≤ n) (v : Fin n → ℝ) :
    ∃ w : Fin n → ℝ, ∑ i, v i * w i = 0 ∧ 0 < ∑ i, w i ^ 2 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have := congrArg Fin.val h
    simp [a, b] at this
  by_cases h : v a = 0 ∧ v b = 0
  · refine ⟨Pi.single a 1, ?_, ?_⟩
    · simp [Pi.single_apply, h.1]
    · simp [Pi.single_apply]
  · refine ⟨Pi.single a (-(v b)) + Pi.single b (v a), ?_, ?_⟩
    · simp [Pi.single_apply, mul_add, Finset.sum_add_distrib]
      ring
    · have hpos : 0 < v a ^ 2 + v b ^ 2 := by
        by_contra hneg
        push Not at hneg
        apply h
        constructor <;> nlinarith [sq_nonneg (v a), sq_nonneg (v b)]
      have : ∑ i, (Pi.single a (-(v b)) + Pi.single b (v a) : Fin n → ℝ) i ^ 2
          = v b ^ 2 + v a ^ 2 := by
        simp [Pi.single_apply, Finset.sum_add_distrib, hab.symm, add_sq]
      rw [this]; linarith

lemma Q_apply (n : ℕ) (v : Fin n → ℝ) : Q n v = ∑ i, v i ^ 2 := by
  simp [Q, QuadraticMap.weightedSumSquares_apply, sq]

lemma polar_apply (n : ℕ) (v w : Fin n → ℝ) :
    QuadraticMap.polar (Q n) v w = 2 * ∑ i, v i * w i := by
  rw [QuadraticMap.polar, Q_apply, Q_apply, Q_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Pi.add_apply]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_405753.main := by
  intro n N hn ρ v hv
  obtain ⟨w, hw1, hw2⟩ := exists_ortho n (by omega) v
  have hA : ρ (CliffordAlgebra.ι (Q n) v) * ρ (CliffordAlgebra.ι (Q n) v) = 1 := by
    rw [← map_mul, CliffordAlgebra.ι_sq_scalar, Q_apply, hv]
    simp
  have hB : ρ (CliffordAlgebra.ι (Q n) w) * ρ (CliffordAlgebra.ι (Q n) w)
      = algebraMap ℝ _ (∑ i, w i ^ 2) := by
    rw [← map_mul, CliffordAlgebra.ι_sq_scalar, Q_apply]
    simp
  have hAB : ρ (CliffordAlgebra.ι (Q n) v) * ρ (CliffordAlgebra.ι (Q n) w)
      = - (ρ (CliffordAlgebra.ι (Q n) w) * ρ (CliffordAlgebra.ι (Q n) v)) := by
    rw [eq_neg_iff_add_eq_zero, ← map_mul ρ, ← map_mul ρ, ← map_add ρ,
      CliffordAlgebra.ι_mul_ι_add_swap, polar_apply, hw1]
    simp
  have key := half_dim (V := Fin N → ℂ) (Matrix.toLin' (ρ (CliffordAlgebra.ι (Q n) v)))
    (Matrix.toLin' (ρ (CliffordAlgebra.ι (Q n) w))) ((∑ i, w i ^ 2 : ℝ) : ℂ)
    (by exact_mod_cast hw2.ne') ?_ ?_ ?_
  · have h1 : (Matrix.toLin' (ρ (CliffordAlgebra.ι (Q n) v) - 1)) =
        Matrix.toLin' (ρ (CliffordAlgebra.ι (Q n) v)) - LinearMap.id := by
      rw [map_sub, Matrix.toLin'_one]
    rw [h1, key]
    simp
  · intro x
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  · intro x
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hB, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    exact (Complex.coe_smul _ _).symm
  · intro x
    simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hAB, Matrix.neg_mulVec]
