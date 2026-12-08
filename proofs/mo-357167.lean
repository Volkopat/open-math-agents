import OMAStatements.S_mo_357167

open OMA.S_mo_357167

theorem OMA.solution : type_of% @OMA.S_mo_357167.main := by
  intro R _ d A hd hA
  dsimp only
  have hcurv : ∀ x : R,
      d (d x + A * x) + A * (d x + A * x) = (d A + A * A) * x := by
    intro x
    rw [map_add, hA, hd, mul_add, ← mul_assoc, add_mul]
    abel
  constructor
  · exact hcurv
  · constructor
    · intro h
      calc
        d A + A * A = (d A + A * A) * (1 : R) := (mul_one _).symm
        _ = d (d 1 + A * 1) + A * (d 1 + A * 1) := (hcurv 1).symm
        _ = 0 := h 1
    · intro h x
      rw [hcurv x, h, zero_mul]
