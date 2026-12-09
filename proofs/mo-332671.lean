import OMAStatements.S_mo_332671

open OMA.S_mo_332671 Matrix

def mo332671_B (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  Matrix.of fun k i => (if k = i.castSucc then 1 else 0) - (if k = i.succ then 1 else 0)

def mo332671_L (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℤ :=
  Matrix.of fun i k => if (k : ℕ) ≤ i then 1 else 0

theorem mo332671_LB (n : ℕ) : mo332671_L n * mo332671_B n = 1 := by
  ext i j
  simp only [mo332671_L, mo332671_B, Matrix.mul_apply, Matrix.of_apply, mul_sub,
    Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Fin.val_castSucc, Fin.val_succ, Matrix.one_apply,
    Fin.ext_iff]
  split_ifs <;> omega

theorem mo332671_BtB (n : ℕ) (x : Fin n → ℕ) :
    tri n x = (mo332671_B n)ᵀ * mo332671_B n + Matrix.diagonal (fun i => (x i : ℤ) - 2) := by
  ext i j
  simp only [tri, mo332671_B, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.diagonal_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

theorem mo332671_q_eq (n : ℕ) (x : Fin n → ℕ) (c : Fin n → ℤ) :
    dotProduct c (tri n x *ᵥ c) =
      dotProduct (mo332671_B n *ᵥ c) (mo332671_B n *ᵥ c) +
        ∑ i, ((x i : ℤ) - 2) * (c i * c i) := by
  rw [mo332671_BtB, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  congr 1
  simp only [Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mo332671_bound (n : ℕ) (x : Fin n → ℕ) (hx : ∀ i, 2 ≤ x i) (c : Fin n → ℤ) (i : Fin n) :
    |c i| ≤ ((n : ℤ) + 1) * dotProduct c (tri n x *ᵥ c) := by
  set w := mo332671_B n *ᵥ c with hw
  have hc : c = mo332671_L n *ᵥ w := by
    rw [hw, Matrix.mulVec_mulVec, mo332671_LB, Matrix.one_mulVec]
  have h2 : 0 ≤ ∑ i, ((x i : ℤ) - 2) * (c i * c i) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (by have := hx i; omega) (mul_self_nonneg _))
  have hqw : dotProduct w w ≤ dotProduct c (tri n x *ᵥ c) := by
    rw [mo332671_q_eq]; linarith
  have hk : ∀ k, |w k| ≤ dotProduct c (tri n x *ᵥ c) := by
    intro k
    have h1 : w k * w k ≤ dotProduct w w := by
      have := Finset.single_le_sum (f := fun l => w l * w l) (fun l _ => mul_self_nonneg (w l))
        (Finset.mem_univ k)
      simpa [dotProduct] using this
    have h3 : |w k| ≤ w k * w k := by
      rcases lt_trichotomy (w k) 0 with h | h | h
      · rw [abs_of_neg h]; nlinarith
      · simp [h]
      · rw [abs_of_pos h]
        have : 1 ≤ w k := h
        nlinarith
    linarith
  have hi : c i = ∑ k, mo332671_L n i k * w k := by
    conv_lhs => rw [hc]
    rfl
  rw [hi]
  calc |∑ k, mo332671_L n i k * w k| ≤ ∑ k, |mo332671_L n i k * w k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (n + 1), dotProduct c (tri n x *ᵥ c) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        have : |mo332671_L n i k| ≤ 1 := by
          simp only [mo332671_L, Matrix.of_apply]
          split_ifs <;> simp
        calc |mo332671_L n i k| * |w k| ≤ 1 * |w k| :=
              mul_le_mul_of_nonneg_right this (abs_nonneg _)
          _ = |w k| := one_mul _
          _ ≤ _ := hk k
    _ = ((n : ℤ) + 1) * dotProduct c (tri n x *ᵥ c) := by
        simp [Finset.sum_const, Finset.card_univ]

theorem mo332671_q_mul (n : ℕ) (x : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : Matrix.transpose A * tri n x * A = tri n x) (v : Fin n → ℤ) :
    dotProduct (A *ᵥ v) (tri n x *ᵥ (A *ᵥ v)) = dotProduct v (tri n x *ᵥ v) := by
  have h : dotProduct v ((Matrix.transpose A * tri n x * A) *ᵥ v) =
      dotProduct (A *ᵥ v) (tri n x *ᵥ (A *ᵥ v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [← h, hA]

theorem mo332671_inj (n : ℕ) (x : Fin n → ℕ) (hx : ∀ i, 2 ≤ x i) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : Matrix.transpose A * tri n x * A = tri n x) : Function.Injective A.mulVec := by
  intro v w hvw
  have hv' : A *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hvw
  have h := mo332671_q_mul n x A hA (v - w)
  rw [hv'] at h
  simp only [Matrix.mulVec_zero, dotProduct_zero] at h
  have hvw0 : v - w = 0 := by
    funext i
    have := mo332671_bound n x hx (v - w) i
    rw [← h] at this
    simp only [mul_zero] at this
    simpa using abs_nonpos_iff.mp this
  exact sub_eq_zero.mp hvw0

theorem mo332671_entry (n : ℕ) (x : Fin n → ℕ) (hx : ∀ i, 2 ≤ x i)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : Matrix.transpose A * tri n x * A = tri n x)
    (i j : Fin n) : |A i j| ≤ ((n : ℤ) + 1) * (x j : ℤ) := by
  have h1 := mo332671_bound n x hx (A *ᵥ Pi.single j 1) i
  rw [mo332671_q_mul n x A hA] at h1
  rw [Matrix.mulVec_single_one] at h1
  have h2 : dotProduct (Pi.single j (1 : ℤ)) (tri n x *ᵥ Pi.single j 1) = (x j : ℤ) := by
    simp [tri]
  rw [h2] at h1
  simpa [Matrix.col] using h1

theorem mo332671_finite (n : ℕ) (x : Fin n → ℕ) (hx : ∀ i, 2 ≤ x i) :
    {A : Matrix (Fin n) (Fin n) ℤ | Matrix.transpose A * tri n x * A = tri n x}.Finite := by
  set Bd : ℤ := ((n : ℤ) + 1) * ∑ j, (x j : ℤ) with hBd
  refine Set.Finite.subset (s := Set.pi Set.univ fun _ : Fin n =>
    Set.pi Set.univ fun _ : Fin n => Set.Icc (-Bd) Bd) ?_ ?_
  · exact Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  · intro A hA i _ j _
    have h := mo332671_entry n x hx A hA i j
    have hj : (x j : ℤ) ≤ ∑ j, (x j : ℤ) :=
      Finset.single_le_sum (f := fun j => (x j : ℤ)) (fun _ _ => by positivity)
        (Finset.mem_univ j)
    have hn : (0 : ℤ) ≤ (n : ℤ) + 1 := by positivity
    have : |A i j| ≤ Bd := h.trans (mul_le_mul_of_nonneg_left hj hn)
    exact abs_le.mp this

theorem mo332671_pow_mem (n : ℕ) (x : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : Matrix.transpose A * tri n x * A = tri n x) (k : ℕ) :
    Matrix.transpose (A ^ k) * tri n x * A ^ k = tri n x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul]
    calc Matrix.transpose A * Matrix.transpose (A ^ k) * tri n x * (A ^ k * A)
        = Matrix.transpose A * (Matrix.transpose (A ^ k) * tri n x * A ^ k) * A := by
          simp only [Matrix.mul_assoc]
      _ = tri n x := by rw [ih, hA]

theorem mo332671_finite_order (n : ℕ) [Nonempty (Fin n)] (x : Fin n → ℕ) (hx : ∀ i, 2 ≤ x i)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : Matrix.transpose A * tri n x * A = tri n x) :
    ∃ m, 0 < m ∧ A ^ m = 1 := by
  obtain ⟨i, j, hij, heq⟩ := (mo332671_finite n x hx).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => A ^ k) (fun k => mo332671_pow_mem n x A hA k)
  refine ⟨j - i, by omega, ?_⟩
  have hinj := mo332671_inj n x hx (A ^ i) (mo332671_pow_mem n x A hA i)
  have hreg := (Matrix.mul_right_injective_iff_mulVec_injective (A := A ^ i) (n := Fin n)).mpr hinj
  apply hreg
  simp only
  rw [mul_one, ← pow_add, Nat.add_sub_cancel' hij.le]
  exact heq.symm

theorem mo332671_roots (n : ℕ) [Nonempty (Fin n)] (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (hAm : A ^ m = 1) (z : ℂ)
    (hz : ((A.charpoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)).IsRoot z) : z ^ m = 1 := by
  rw [Polynomial.map_map] at hz
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  rw [hcomp, ← Matrix.charpoly_map] at hz
  have hspec : z ∈ spectrum ℂ (A.map (Int.castRingHom ℂ)) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz
  have h1 := spectrum.subset_polynomial_aeval (A.map (Int.castRingHom ℂ)) (Polynomial.X ^ m)
    ⟨z, hspec, rfl⟩
  have hpow : (A.map (Int.castRingHom ℂ)) ^ m = 1 := by
    have := congrArg (fun B => (Int.castRingHom ℂ).mapMatrix B) hAm
    simpa [map_pow] using this
  simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X] at h1
  rw [hpow, spectrum.one_eq] at h1
  exact h1

theorem mo332671_cyc_aux : ∀ D : ℕ, ∀ P : Polynomial ℚ, P.Monic → P.natDegree = D →
    (∀ z : ℂ, (P.map (algebraMap ℚ ℂ)).IsRoot z → ∃ m, 0 < m ∧ z ^ m = 1) →
    ∃ s : Multiset ℕ, (∀ d ∈ s, 0 < d) ∧ P = (s.map fun d => Polynomial.cyclotomic d ℚ).prod := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro P hP hD hroots
    by_cases h0 : P.natDegree = 0
    · exact ⟨0, by simp, by simpa using (Polynomial.Monic.natDegree_eq_zero hP).mp h0⟩
    · have hdeg : (P.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
        intro h
        apply h0
        have := Polynomial.natDegree_eq_of_degree_eq_some h
        rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at this
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
      obtain ⟨m, hm, hzm⟩ := hroots z hz
      have hzfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hzm⟩
      have hd0 : 0 < orderOf z := hzfin.orderOf_pos
      have hprim : IsPrimitiveRoot z (orderOf z) := IsPrimitiveRoot.orderOf z
      have hcyc : Polynomial.cyclotomic (orderOf z) ℚ = minpoly ℚ z :=
        Polynomial.cyclotomic_eq_minpoly_rat hprim hd0
      have hdvd : minpoly ℚ z ∣ P := by
        apply minpoly.dvd ℚ z
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]
        exact hz
      obtain ⟨Q, hQ⟩ := hdvd
      rw [← hcyc] at hQ
      have hQmonic : Q.Monic :=
        (Polynomial.cyclotomic.monic (orderOf z) ℚ).of_mul_monic_left (hQ ▸ hP)
      have hdegQ : Q.natDegree < D := by
        have h1 := Polynomial.Monic.natDegree_mul (Polynomial.cyclotomic.monic (orderOf z) ℚ)
          hQmonic
        rw [← hQ, Polynomial.natDegree_cyclotomic] at h1
        have h2 : 0 < Nat.totient (orderOf z) := Nat.totient_pos.mpr hd0
        omega
      have hrootsQ : ∀ w : ℂ, (Q.map (algebraMap ℚ ℂ)).IsRoot w → ∃ m, 0 < m ∧ w ^ m = 1 := by
        intro w hw
        apply hroots w
        rw [hQ, Polynomial.map_mul]
        exact Polynomial.root_mul.mpr (Or.inr hw)
      obtain ⟨s, hs, hsQ⟩ := ih Q.natDegree hdegQ Q hQmonic rfl hrootsQ
      refine ⟨orderOf z ::ₘ s, ?_, ?_⟩
      · intro e he
        rcases Multiset.mem_cons.mp he with rfl | he
        · exact hd0
        · exact hs e he
      · rw [Multiset.map_cons, Multiset.prod_cons, ← hsQ]
        exact hQ

theorem OMA.solution : type_of% @OMA.S_mo_332671.main := by
  intro n x hx hne
  obtain ⟨i0, -⟩ := hne
  have : Nonempty (Fin n) := ⟨i0⟩
  refine ⟨mo332671_finite n x hx, fun A hA => ?_⟩
  obtain ⟨m, hm, hAm⟩ := mo332671_finite_order n x hx A hA
  obtain ⟨s, hs, hsP⟩ := mo332671_cyc_aux _ (A.charpoly.map (Int.castRingHom ℚ))
    ((Matrix.charpoly_monic A).map _) rfl
    (fun z hz => ⟨m, hm, mo332671_roots n A m hAm z hz⟩)
  refine ⟨s, hs, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
  rw [hsP, Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro d _
  simp [Polynomial.map_cyclotomic]
