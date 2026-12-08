import OMAStatements.S_mo_397275

open OMA.S_mo_397275

lemma pos_cons_succ {d n : ℕ} (x : Fin d → ℤ) (e : Dir d) (s : Fin n → Dir d) (k : ℕ) :
    pos x (Fin.cons e s : Fin (n + 1) → Dir d) (k + 1) = pos (x + step e) s k := by
  unfold pos
  rw [Fin.sum_univ_succ]
  simp [add_assoc]

lemma pos_cons_zero {d n : ℕ} (x : Fin d → ℤ) (e : Dir d) (s : Fin n → Dir d) :
    pos x (Fin.cons e s : Fin (n + 1) → Dir d) 0 = x := by
  simp [pos]

theorem OMA.solution : type_of% @OMA.S_mo_397275.main := by
  intro d V f n
  induction n generalizing f with
  | zero =>
    intro x
    simp [pos]
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply']
    have hsum : ∀ g : (Fin (n + 1) → Dir d) → ℝ,
        ∑ s, g s = ∑ e : Dir d, ∑ s' : Fin n → Dir d, g (Fin.cons e s') := by
      intro g
      rw [← (Fin.consEquiv (fun _ => Dir d)).sum_comp, Fintype.sum_prod_type]
      rfl
    rw [hsum]
    have hT : ∀ (g : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ), T V g y =
        Real.exp (-V y) * ((1 / (2 * (d : ℝ))) * ∑ e : Dir d, g (y + step e)) := fun _ _ => rfl
    rw [hT]
    simp only [ih]
    have hterm : ∀ (e : Dir d) (s' : Fin n → Dir d),
        (∏ k : Fin (n + 1), Real.exp (-V (pos x (Fin.cons e s' : Fin (n + 1) → Dir d) k.val))) *
          f (pos x (Fin.cons e s' : Fin (n + 1) → Dir d) (n + 1)) =
        Real.exp (-V x) * ((∏ k : Fin n, Real.exp (-V (pos (x + step e) s' k.val))) *
          f (pos (x + step e) s' n)) := by
      intro e s'
      rw [Fin.prod_univ_succ, pos_cons_succ]
      simp only [Fin.val_zero, pos_cons_zero, Fin.val_succ, pos_cons_succ]
      ring
    simp only [hterm]
    rw [pow_succ]
    simp only [← Finset.mul_sum]
    field_simp
