import OMAStatements.S_mo_350709

open OMA.S_mo_350709

lemma proj_apply {n : ℕ} (w u : Fin n → ℝ) :
    (1 - Matrix.vecMulVec w w).mulVec u = u - (w ⬝ᵥ u) • w := by
  ext i
  have : ∀ j, ((1 : Matrix (Fin n) (Fin n) ℝ) i j - w i * w j) * u j
      = (if i = j then u j else 0) - w i * (w j * u j) := by
    intro j
    by_cases h : i = j
    · subst h; simp; ring
    · simp [h]; ring
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_sub_distrib]
  simp [Finset.mul_sum, mul_comm]

lemma dot_proj {n : ℕ} (w u : Fin n → ℝ) (hw : w ⬝ᵥ w = 1) :
    w ⬝ᵥ ((1 - Matrix.vecMulVec w w).mulVec u) = 0 := by
  rw [proj_apply, dotProduct_sub, dotProduct_smul, hw]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_350709.main := by
  intro n l w v μ hw hv hμ hl hB
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hB
  have h0 : w ⬝ᵥ v = 0 := by
    have := congrArg (fun u => w ⬝ᵥ u) hB
    simp only [dot_proj w _ hw, dotProduct_smul, smul_eq_mul] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h hμ
    · exact h
  have hPv : (1 - Matrix.vecMulVec w w).mulVec v = v := by
    rw [proj_apply, h0]; simp
  rw [hPv, proj_apply] at hB
  set s := w ⬝ᵥ (Matrix.diagonal l).mulVec v with hs
  have hcomp : ∀ i, (l i - μ) * v i = s * w i := by
    intro i
    have := congrFun hB i
    simp [Matrix.mulVec_diagonal] at this
    linarith
  have hvi : ∀ i, v i = s * (w i / (l i - μ)) := by
    intro i
    have hne : l i - μ ≠ 0 := sub_ne_zero.mpr (hl i)
    field_simp
    linarith [hcomp i]
  have hsum : s * ∑ i, w i ^ 2 / (l i - μ) = 0 := by
    have h1 : w ⬝ᵥ v = ∑ i, w i * v i := rfl
    rw [← h0, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hvi i]
    ring
  have hnorm : s ^ 2 * ∑ k, (w k / (l k - μ)) ^ 2 = 1 := by
    have h1 : v ⬝ᵥ v = ∑ i, v i * v i := rfl
    rw [← hv, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hvi i]
    ring
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hnorm
    simp at hnorm
  refine ⟨?_, fun i => ?_⟩
  · rcases mul_eq_zero.mp hsum with h | h
    · exact absurd h hs0
    · exact h
  · have hpos : ∑ k, (w k / (l k - μ)) ^ 2 ≠ 0 := by
      intro h
      rw [h] at hnorm
      simp at hnorm
    rw [eq_div_iff hpos, hvi i]
    have : (s * (w i / (l i - μ))) ^ 2 * ∑ k, (w k / (l k - μ)) ^ 2
        = (w i / (l i - μ)) ^ 2 * (s ^ 2 * ∑ k, (w k / (l k - μ)) ^ 2) := by ring
    rw [this, hnorm, mul_one]
