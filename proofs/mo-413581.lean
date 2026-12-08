import OMAStatements.S_mo_413581

open OMA.S_mo_413581

namespace OMA.P413581

/-- a primitive sixth root of unity -/
noncomputable def zeta : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma zeta_sq : zeta ^ 2 = zeta - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [zeta, pow_two] <;> nlinarith

lemma zeta_cube : zeta ^ 3 = -1 := by
  have h : zeta ^ 3 = zeta * zeta ^ 2 := by ring
  rw [h, zeta_sq]
  have := zeta_sq
  linear_combination this

lemma zeta_unit : zeta * (1 - zeta) = 1 := by
  have := zeta_sq
  linear_combination -this

noncomputable def uz : ℂˣ := ⟨zeta, 1 - zeta, zeta_unit, by rw [mul_comm]; exact zeta_unit⟩

/-- rotation of order 6 about 0 -/
noncomputable def A : Equiv.Perm ℂ := Units.mulLeft uz

/-- translation by 1 -/
def T : Equiv.Perm ℂ := Equiv.addRight 1

noncomputable def B : Equiv.Perm ℂ := T * A * T⁻¹

lemma A_apply (x : ℂ) : A x = zeta * x := rfl

lemma B_apply (x : ℂ) : B x = zeta * (x - 1) + 1 := by
  simp [B, T, A, Equiv.Perm.mul_apply, uz, Units.mulLeft]
  left; ring

lemma A_pow (n : ℕ) (x : ℂ) : (A ^ n) x = zeta ^ n * x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, A_apply, ih]; ring

lemma A_pow6 : A ^ 6 = 1 := by
  ext x
  rw [A_pow]
  have : zeta ^ 6 = 1 := by
    have h : zeta ^ 6 = (zeta ^ 3) ^ 2 := by ring
    rw [h, zeta_cube]; norm_num
  simp [this]

lemma B_pow6 : B ^ 6 = 1 := by
  have : B ^ 6 = T * A ^ 6 * T⁻¹ := by
    exact conj_pow
  rw [this, A_pow6]; simp

lemma braid : A * B * A = B * A * B := by
  ext x
  simp only [Equiv.Perm.mul_apply, A_apply, B_apply]
  have := zeta_sq
  linear_combination (zeta - 1) * this

lemma A_eq : A = Equiv.addRight (zeta - 1) * B := by
  ext x
  simp only [Equiv.Perm.mul_apply, A_apply, B_apply, Equiv.coe_addRight]
  ring

lemma C_pow (n : ℕ) (x : ℂ) : ((Equiv.addRight (zeta - 1)) ^ n) x = x + n * (zeta - 1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, Equiv.coe_addRight, ih]; push_cast; ring

lemma zeta_ne_one : zeta ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp [zeta] at this

lemma rels_ok : ∀ r ∈ rels, FreeGroup.lift (![A, B] : Fin 2 → Equiv.Perm ℂ) r = 1 := by
  intro r hr
  rcases hr with rfl | rfl | rfl
  · simp [braid]
  · simp [A_pow6]
  · simp [B_pow6]

end OMA.P413581

open OMA.P413581

theorem OMA.solution : type_of% @OMA.S_mo_413581.main := by
  intro k _ hfin
  let φ : PresentedGroup rels →* Equiv.Perm ℂ := PresentedGroup.toGroup rels_ok
  have hinf : Infinite (PresentedGroup rels) := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    let g : PresentedGroup rels := PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹
    have hn := orderOf_pos g
    have hgn := pow_orderOf_eq_one g
    set n := orderOf g
    have h1 : (φ g) = Equiv.addRight (zeta - 1) := by
      have e : φ g = A * B⁻¹ := by simp [g, φ, PresentedGroup.toGroup.of]
      rw [e, A_eq]; simp
    have h2 : (φ g) ^ n = 1 := by rw [← map_pow, hgn, map_one]
    rw [h1] at h2
    have h3 := congrArg (fun p : Equiv.Perm ℂ => p 0) h2
    simp only [C_pow, Equiv.Perm.coe_one, id_eq, zero_add] at h3
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have := mul_eq_zero.mp h3
    rcases this with h | h
    · exact hn' h
    · exact zeta_ne_one (by linear_combination h)
  have := Module.Finite.finite_basis (MonoidAlgebra.basis (PresentedGroup rels) k)
  exact not_finite (PresentedGroup rels)
