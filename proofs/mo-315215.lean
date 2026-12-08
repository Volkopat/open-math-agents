import OMAStatements.S_mo_315215

open OMA.S_mo_315215

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W _hVW hWV
  have hcancel : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      W * (V * X * W) * V = X := by
    intro X
    calc
      W * (V * X * W) * V = (W * V) * X * (W * V) := by
        simp only [mul_assoc]
      _ = 1 * X * 1 := by
        simp only [hWV]
      _ = X := by
        simp only [one_mul, mul_one]
  have hmul : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      (V * X * W) * (V * Y * W) = V * (X * Y) * W := by
    intro X Y
    calc
      (V * X * W) * (V * Y * W) = V * X * (W * V) * Y * W := by
        simp only [mul_assoc]
      _ = V * X * 1 * Y * W := by
        simp only [hWV]
      _ = V * (X * Y) * W := by
        simp only [one_mul, mul_one, mul_assoc]
  constructor
  · intro h
    have h3 : V * (A * B) * W = V * (B * A) * W := by
      rw [← hmul A B, h, hmul B A]
    calc
      A * B = W * (V * (A * B) * W) * V := (hcancel (A * B)).symm
      _ = W * (V * (B * A) * W) * V := by rw [h3]
      _ = B * A := hcancel (B * A)
  · intro hAB
    calc
      (V * A * W) * (V * B * W) = V * (A * B) * W := hmul A B
      _ = V * (B * A) * W := by rw [hAB]
      _ = (V * B * W) * (V * A * W) := (hmul B A).symm
