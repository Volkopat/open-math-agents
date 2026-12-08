import OMAStatements.S_mo_268308

open OMA.S_mo_268308

private lemma transport_rebase {V : Type} [Quiver V] (d : V → ℕ)
    (A : Rep d) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ)
    {i j : V} (p : Quiver.Path i j) :
    transport d (rebase d A g) p =
      (g j).val * transport d A p * (g i)⁻¹.val := by
  induction p with
  | nil =>
      simp [transport]
  | cons p e ih =>
      have key : ∀ (b : V) {n : ℕ} (X : Matrix (Fin (d b)) (Fin n) ℂ),
          ((g b)⁻¹).val * ((g b).val * X) = X := by
        intro b n X
        rw [← Matrix.mul_assoc]
        simp
      simp only [transport, rebase, ih, Matrix.mul_assoc]
      rw [key]

private lemma charpoly_conjugate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (u.val * M * (u⁻¹).val).charpoly = M.charpoly := by
  calc
    (u.val * M * (u⁻¹).val).charpoly =
        ((u⁻¹).val * (u.val * M)).charpoly :=
      Matrix.charpoly_mul_comm _ _
    _ = M.charpoly := by
      rw [← Matrix.mul_assoc]
      simp

private lemma main_aux {V : Type} [Quiver V] (d : V → ℕ) :
    ∀ (A : Rep d) (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ)
      (v : V) (p : Quiver.Path v v), 0 < p.length → 0 < d v →
      spectral (transport d (rebase d A g) p) = spectral (transport d A p) := by
  intro A g v p _ _
  have h := transport_rebase d A g p
  have hc : (transport d (rebase d A g) p).charpoly =
      (transport d A p).charpoly := by
    rw [h]
    exact charpoly_conjugate _ _
  unfold spectral
  rw [hc]

theorem OMA.solution : type_of% @OMA.S_mo_268308.main := by
  exact main_aux
