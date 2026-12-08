import OMAStatements.S_mo_17384

open OMA.S_mo_17384

lemma core_diag (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hH : (A.transpose * A).IsHermitian) (x : Fin n → ℝ) :
    ∃ c : Fin n → ℝ, (∑ j, (A.mulVec x j) ^ 2 = ∑ i, hH.eigenvalues i * c i ^ 2) ∧
      (∑ j, x j ^ 2 = ∑ i, c i ^ 2) := by
  classical
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
  have hUU : U * Matrix.transpose U = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [hU, Matrix.star_eq_conjTranspose] using this
  have hs := hH.spectral_theorem
  have hs' : A.transpose * A = U * Matrix.diagonal hH.eigenvalues * Matrix.transpose U := by
    refine hs.trans ?_
    simp [Unitary.conjStarAlgAut_apply, hU, Matrix.star_eq_conjTranspose]
  refine ⟨Matrix.transpose U |>.mulVec x, ?_, ?_⟩
  · have h1 : ∑ j, (A.mulVec x j) ^ 2 = x ⬝ᵥ (A.transpose * A).mulVec x := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    have h3 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => x ⬝ᵥ M.mulVec x) hs'
    rw [h1, h3, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp only [dotProduct, sq, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h2 : ∑ j, x j ^ 2 = x ⬝ᵥ (U * Matrix.transpose U).mulVec x := by
      rw [hUU]
      simp [dotProduct, sq]
    rw [h2, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp [dotProduct, sq]

lemma eig_nonneg (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hH : (A.transpose * A).IsHermitian) (i : Fin n) : 0 ≤ hH.eigenvalues i := by
  have hp : (A.transpose * A).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self A
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  exact hp.eigenvalues_nonneg i

lemma upper_bd (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hH : (A.transpose * A).IsHermitian) (M : ℝ) (hM : ∀ i, hH.eigenvalues i ≤ M)
    (x : Fin n → ℝ) : ∑ j, (A.mulVec x j) ^ 2 ≤ M * ∑ j, x j ^ 2 := by
  obtain ⟨c, h1, h2⟩ := core_diag n A hH x
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [hM i, sq_nonneg (c i)]

lemma lower_bd (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hH : (A.transpose * A).IsHermitian) (m : ℝ) (hm : ∀ i, m ≤ hH.eigenvalues i)
    (x : Fin n → ℝ) : m * ∑ j, x j ^ 2 ≤ ∑ j, (A.mulVec x j) ^ 2 := by
  obtain ⟨c, h1, h2⟩ := core_diag n A hH x
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [hm i, sq_nonneg (c i)]

lemma l1_sq (n : ℕ) (x : Fin n → ℝ) : (∑ i, |x i|) ^ 2 ≤ n * ∑ j, x j ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i|)
  simpa [sq_abs] using this

lemma l2_le_l1 (n : ℕ) (x : Fin n → ℝ) : ∑ j, x j ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
  have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |x i|)
    (fun i _ => abs_nonneg _)
  simpa [sq_abs] using this

theorem OMA.solution : type_of% @OMA.S_mo_17384.main := by
  intro n A hH
  constructor
  · intro r hr hs x hx
    have hl : ∀ i, hH.eigenvalues i ≤ r ^ 2 := fun i =>
      (Real.sqrt_le_iff.mp (hs i)).2
    have h1 := upper_bd n A hH (r ^ 2) hl x
    have h2 : ∑ j, x j ^ 2 ≤ 1 := by
      have h0 := l2_le_l1 n x
      have h3 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      nlinarith
    apply Real.sqrt_le_iff.mpr
    refine ⟨hr, ?_⟩
    nlinarith [sq_nonneg r]
  · intro r hr hs y hy
    have hy2 : ∑ j, y j ^ 2 ≤ r ^ 2 := (Real.sqrt_le_iff.mp hy).2
    have hl : ∀ i, r ^ 2 * n ≤ hH.eigenvalues i := by
      intro i
      have h := hs i
      have h0 : 0 ≤ r * Real.sqrt n := mul_nonneg hr (Real.sqrt_nonneg _)
      have h1 : (r * Real.sqrt n) ^ 2 ≤ hH.eigenvalues i :=
        (Real.le_sqrt h0 (eig_nonneg n A hH i)).mp h
      have h2 : (r * Real.sqrt n) ^ 2 = r ^ 2 * n := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      linarith
    by_cases hn : n = 0
    · subst hn
      exact ⟨0, by simp, Subsingleton.elim _ _⟩
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    by_cases hr0 : r = 0
    · subst hr0
      have hy0 : ∀ j, y j = 0 := by
        intro j
        have h1 : ∑ j, y j ^ 2 = 0 := le_antisymm (by simpa using hy2)
          (Finset.sum_nonneg fun i _ => sq_nonneg _)
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (y i))).mp h1 j
          (Finset.mem_univ _)
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      exact ⟨0, by simp, by ext j; simp [hy0 j]⟩
    have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hinj : Function.Injective A.mulVec := by
      intro u v huv
      have hlin : A.mulVec (u - v) = 0 := by
        rw [Matrix.mulVec_sub, huv, sub_self]
      have h1 := lower_bd n A hH (r ^ 2 * n) hl (u - v)
      rw [hlin] at h1
      have h2 : ∑ j, (u - v) j ^ 2 ≤ 0 := by
        have hp : 0 < r ^ 2 * n := by positivity
        have : r ^ 2 * n * ∑ j, (u - v) j ^ 2 ≤ 0 := by simpa using h1
        by_contra hc
        push Not at hc
        nlinarith
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ((u - v) i))).mp
        (le_antisymm h2 (Finset.sum_nonneg fun i _ => sq_nonneg _))
      funext j
      have := h3 j (Finset.mem_univ _)
      have h4 : (u - v) j = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp this
      simpa [sub_eq_zero] using h4
    have hU : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hU
    refine ⟨A⁻¹.mulVec y, ?_, ?_⟩
    · have hx : A.mulVec (A⁻¹.mulVec y) = y := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
      have h1 := lower_bd n A hH (r ^ 2 * n) hl (A⁻¹.mulVec y)
      rw [hx] at h1
      have h2 := l1_sq n (A⁻¹.mulVec y)
      have hp : 0 < r ^ 2 * n := by positivity
      have h3 : n * ∑ j, (A⁻¹.mulVec y) j ^ 2 ≤ 1 := by
        by_contra hc
        push Not at hc
        nlinarith
      have h4 : (∑ i, |(A⁻¹.mulVec y) i|) ^ 2 ≤ 1 := le_trans h2 h3
      have h5 : 0 ≤ ∑ i, |(A⁻¹.mulVec y) i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      nlinarith
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
