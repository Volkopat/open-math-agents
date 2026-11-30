import OMAStatements.S_mo_465987


open OMA.S_mo_465987

theorem OMA.solution : type_of% @OMA.S_mo_465987.main := by
  intro p p' p'' t
  let a : Fin 6 → ℂ := plucker p p'
  let b : Fin 6 → ℂ := plucker p p''
  change Qform (fun i => a i + t * b i) = 0
  have ha : Qform a = 0 := by
    simp [Qform, a, plucker]
    ring
  have hb : Qform b = 0 := by
    simp [Qform, b, plucker]
    ring
  have hcross :
      a 0 * b 5 + b 0 * a 5 - a 1 * b 4 - b 1 * a 4 + a 2 * b 3 + b 2 * a 3 = 0 := by
    simp [a, b, plucker]
    ring
  calc
    Qform (fun i => a i + t * b i)
        = Qform a + t * (a 0 * b 5 + b 0 * a 5 - a 1 * b 4 - b 1 * a 4 + a 2 * b 3 + b 2 * a 3) + t ^ 2 * Qform b := by
          simp [Qform]
          ring
    _ = 0 := by
          rw [ha, hb, hcross]
          ring
