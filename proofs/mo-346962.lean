import OMAStatements.S_mo_346962
import Mathlib

open OMA.S_mo_346962

lemma no_symm_sq_neg_one (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : S.transpose = S) (hsq : S * S = -1) : False := by
  have hsymm : S 1 0 = S 0 1 := by
    have h := congr_fun (congr_fun hS 0) 1
    simpa [Matrix.transpose] using h
  have h00 : S 0 0 * S 0 0 + S 0 1 * S 1 0 = -1 := by
    have h := congr_fun (congr_fun hsq 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    simpa using h
  rw [hsymm] at h00
  have hnonneg : 0 ≤ S 0 0 * S 0 0 + S 0 1 * S 0 1 :=
    add_nonneg (mul_self_nonneg (S 0 0)) (mul_self_nonneg (S 0 1))
  rw [h00] at hnonneg
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hSymm hS
  have hTT : T * T = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq : S * S = -1 := by
    rw [hS]
    calc
      (Q * T * P) * (Q * T * P) = Q * T * (P * Q) * T * P := by
        noncomm_ring
      _ = Q * T * 1 * T * P := by rw [hPQ]
      _ = Q * (T * T) * P := by noncomm_ring
      _ = Q * (-1) * P := by rw [hTT]
      _ = - (Q * P) := by noncomm_ring
      _ = -1 := by rw [hQP]
  exact no_symm_sq_neg_one S hSymm hsq
