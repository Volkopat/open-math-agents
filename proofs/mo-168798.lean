import OMAStatements.S_mo_168798
import Mathlib




open OMA.S_mo_168798
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_168798.main := by
  intro K Kfield n x hx
  have hdeg : ∀ j : Fin n, (L x j).natDegree < n := by
    intro j
    have hn : 0 < n := Fin.pos j
    unfold L
    calc
      (Polynomial.C ((Finset.prod (Finset.univ.erase j) (fun m => x j - x m))⁻¹) *
          Finset.prod (Finset.univ.erase j) (fun m => Polynomial.X - Polynomial.C (x m))).natDegree
          ≤ (Polynomial.C ((Finset.prod (Finset.univ.erase j) (fun m => x j - x m))⁻¹)).natDegree +
              (Finset.prod (Finset.univ.erase j) (fun m => Polynomial.X - Polynomial.C (x m))).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ 0 + Finset.sum (Finset.univ.erase j) (fun m => (Polynomial.X - Polynomial.C (x m)).natDegree) := by
            apply add_le_add
            · simp
            · exact Polynomial.natDegree_prod_le _ _
      _ = Finset.sum (Finset.univ.erase j) (fun _ => 1) := by
            simp
      _ = (Finset.univ.erase j).card := by
            simp
      _ = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
            simp
      _ < n := Nat.sub_lt hn (by norm_num)
  have h_eval : ∀ i j : Fin n, (L x j).eval (x i) = if i = j then 1 else 0 := by
    intro i j
    unfold L
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    by_cases hij : i = j
    · subst i
      rw [if_pos rfl]
      have hprod_ne : (Finset.prod (Finset.univ.erase j) (fun m => x j - x m)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro m hm
        have hmj : m ≠ j := by
          intro h
          exact (Finset.mem_erase.mp hm).1 h
        have hxne : x j ≠ x m := by
          intro h
          exact hmj (hx h).symm
        exact sub_ne_zero.mpr hxne
      exact inv_mul_cancel₀ hprod_ne
    · rw [if_neg hij]
      have hi_mem : i ∈ Finset.univ.erase j := by
        simp [hij]
      have hzero : (Finset.prod (Finset.univ.erase j) (fun m => x i - x m)) = 0 := by
        apply Finset.prod_eq_zero hi_mem
        simp
      rw [hzero, mul_zero]
  have h_sum_eval : ∀ i j : Fin n,
      (Finset.sum Finset.univ (fun k : Fin n => x i ^ (k:ℕ) * (L x j).coeff (k:ℕ))) = (L x j).eval (x i) := by
    intro i j
    have hdegj := hdeg j
    calc
      (Finset.sum Finset.univ (fun k : Fin n => x i ^ (k:ℕ) * (L x j).coeff (k:ℕ)))
          = Finset.sum Finset.univ (fun k : Fin n => (L x j).coeff (k:ℕ) * x i ^ (k:ℕ)) := by
            apply Finset.sum_congr rfl
            intro k _
            ring
      _ = Finset.sum (Finset.range n) (fun k => (L x j).coeff k * x i ^ k) := by
            rw [Fin.sum_univ_eq_sum_range (fun k => (L x j).coeff k * x i ^ k) n]
      _ = (L x j).eval (x i) := by
            exact (Polynomial.eval_eq_sum_range' (p := L x j) (n := n) hdegj (x i)).symm
  have hprod : V x * Minv x = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simp only [Matrix.mul_apply, V, Minv, Matrix.one_apply]
    rw [h_sum_eval i j, h_eval i j]
  constructor
  · exact hprod
  · have hdet : (V x).det ≠ 0 := by
      intro h
      have h1 := congrArg Matrix.det hprod
      rw [Matrix.det_mul, Matrix.det_one] at h1
      rw [h, zero_mul] at h1
      exact zero_ne_one h1
    have h1 : (V x).det • (Minv x * V x) = (V x).det • (1 : Matrix (Fin n) (Fin n) K) := by
      have h2 := congrArg (fun M => (V x).adjugate * M) hprod
      rw [Matrix.mul_one] at h2
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul] at h2
      rw [Matrix.smul_mul, Matrix.one_mul] at h2
      have h3 := congrArg (fun M => M * (V x)) h2
      rw [Matrix.smul_mul, Matrix.adjugate_mul] at h3
      exact h3
    ext i j
    have h1ij := congrArg (fun M => M i j) h1
    simp only [Matrix.smul_apply, smul_eq_mul] at h1ij
    exact mul_left_cancel₀ hdet h1ij
