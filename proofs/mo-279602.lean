import OMAStatements.S_mo_279602

open OMA.S_mo_279602

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz
    unfold S
    calc
      ‖∑ n ∈ Finset.Icc 1 N, z ^ (H n : ℂ)‖
          ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ := norm_sum_le _ _
      _ = N := by
        simp [Complex.norm_cpow_real, hz]
  · simp [S]
