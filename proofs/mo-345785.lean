import OMAStatements.S_mo_345785

open OMA.S_mo_345785

theorem OMA.solution : type_of% @OMA.S_mo_345785.main := by
  intro E _ _ a b R h
  have hma : dist (midpoint ℝ a b) a = dist a b / 2 := by
    calc
      dist (midpoint ℝ a b) a = ‖(2 : ℝ)‖⁻¹ * dist a b := dist_midpoint_left a b
      _ = dist a b / 2 := by norm_num [div_eq_mul_inv, mul_comm]
  have hmb : dist (midpoint ℝ a b) b = dist a b / 2 := by
    calc
      dist (midpoint ℝ a b) b = ‖(2 : ℝ)‖⁻¹ * dist a b := dist_midpoint_right a b
      _ = dist a b / 2 := by norm_num [div_eq_mul_inv, mul_comm]
  constructor
  · constructor
    · rw [Metric.mem_closedBall, hma]
      linarith
    · rw [Metric.mem_closedBall, hmb]
      linarith
  · intro x hx
    rw [Metric.mem_closedBall] at hx
    constructor
    · rw [Metric.mem_closedBall]
      calc
        dist x a ≤ dist x (midpoint ℝ a b) + dist (midpoint ℝ a b) a :=
          dist_triangle _ _ _
        _ ≤ (R - dist a b / 2) + dist a b / 2 := add_le_add hx (le_of_eq hma)
        _ = R := by ring
    · rw [Metric.mem_closedBall]
      calc
        dist x b ≤ dist x (midpoint ℝ a b) + dist (midpoint ℝ a b) b :=
          dist_triangle _ _ _
        _ ≤ (R - dist a b / 2) + dist a b / 2 := add_le_add hx (le_of_eq hmb)
        _ = R := by ring
