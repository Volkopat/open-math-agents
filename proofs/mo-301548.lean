import OMAStatements.S_mo_301548

open OMA.S_mo_301548

namespace Q301548

variable {k : Type} [Field k] {B : Type} [Ring B] [Algebra k B]

/-- polynomial `r + s X` -/
def P (X : B) (r s : k) : B := r • (1 : B) + s • X

lemma P_mul (a : k) (X : B) (hXX : X * X = a • (1 : B) + X) (r s r' s' : k) :
    P X r s * P X r' s' =
      P X (r * r' + a * s * s') (r * s' + s * r' + s * s') := by
  unfold P
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hXX,
    smul_add]
  module

lemma Y_P (X Y : B) (hYX : Y * X = X * Y + Y) (r s : k) :
    Y * P X r s = P X (r + s) s * Y := by
  unfold P
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hYX, smul_add]
  module

lemma P_comm (X : B) (r s : k) : X * P X r s = P X r s * X := by
  unfold P
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

lemma two_smul_zero [CharP k 2] (T : B) : (2 : k) • T = 0 := by
  have h : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  rw [h, zero_smul]

lemma triple_X [CharP k 2] (a u : k) (X : B) (hXX : X * X = a • (1 : B) + X) :
    (X + u • (1 : B)) * (X + u • (1 : B)) = (a + (u ^ 2 + u)) • (1 : B) + (X + u • (1 : B)) := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, hXX,
    smul_add]
  linear_combination (norm := module) (u • two_smul_zero (k := k) (X - 1))

lemma P_norm [CharP k 2] (a : k) (X : B) (hXX : X * X = a • (1 : B) + X) (p q : k) :
    P X p q * P X (p + q) q = (p ^ 2 + p * q + a * q ^ 2) • (1 : B) := by
  rw [P_mul a X hXX]
  have h2 : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  have h : p * q + q * (p + q) + q * q = 0 := by linear_combination (p * q + q * q) * h2
  rw [h]
  unfold P
  rw [zero_smul, add_zero]
  congr 1
  ring

lemma triple_Y [CharP k 2] (a b p q : k) (X Y : B) (hXX : X * X = a • (1 : B) + X)
    (hYX : Y * X = X * Y + Y) (hYY : Y * Y = b • (1 : B)) :
    (P X p q * Y) * (P X p q * Y) = ((p ^ 2 + p * q + a * q ^ 2) * b) • (1 : B) := by
  have e : (P X p q * Y) * (P X p q * Y) = (P X p q * P X (p + q) q) * (Y * Y) := by
    rw [mul_assoc, ← mul_assoc Y, Y_P X Y hYX]
    simp only [mul_assoc]
  rw [e, P_norm a X hXX, hYY, smul_mul_assoc, one_mul, smul_smul]

lemma triple_XY (u p q : k) (X Y : B) (hYX : Y * X = X * Y + Y) :
    (P X p q * Y) * (X + u • (1 : B)) = (X + u • (1 : B)) * (P X p q * Y) + P X p q * Y := by
  have hc : X * (P X p q * Y) = P X p q * (X * Y) := by
    rw [← mul_assoc, P_comm, mul_assoc]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, hYX, hc]
  module

lemma add_self_B [CharP k 2] (T : B) : T + T = 0 := by
  rw [← two_smul k T]
  exact two_smul_zero (k := k) T

noncomputable def gx (a b : k) : Quat k a b := RingQuot.mkAlgHom k (Rel k a b) (FreeAlgebra.ι k 0)

noncomputable def gy (a b : k) : Quat k a b := RingQuot.mkAlgHom k (Rel k a b) (FreeAlgebra.ι k 1)

lemma hom_of [CharP k 2] (a b : k) (X Y : B) (hXX : X * X = a • (1 : B) + X)
    (hYX : Y * X = X * Y + Y) (hYY : Y * Y = b • (1 : B)) :
    ∃ f : Quat k a b →ₐ[k] B, f (gx a b) = X ∧ f (gy a b) = Y := by
  have hX' : X * X + X = algebraMap k B a := by
    rw [hXX, Algebra.algebraMap_eq_smul_one, add_assoc, add_self_B (k := k), add_zero]
  have hY' : Y * Y = algebraMap k B b := by
    rw [hYY, Algebra.algebraMap_eq_smul_one]
  have hXY' : X * Y = Y * X + Y := by
    rw [hYX, add_assoc, add_self_B (k := k), add_zero]
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k ![X, Y], ?_⟩, ?_, ?_⟩
  · intro x y h
    cases h with
    | sqx => simpa using hX'
    | sqy => simpa using hY'
    | comm => simpa using hXY'
  · simp [gx]
  · simp [gy]

lemma hom_ext [CharP k 2] (a b : k) (f g : Quat k a b →ₐ[k] B) (hx : f (gx a b) = g (gx a b))
    (hy : f (gy a b) = g (gy a b)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  fin_cases i
  · simpa [gx] using hx
  · simpa [gy] using hy

lemma map_P {C : Type} [Ring C] [Algebra k C] (f : B →ₐ[k] C) (X : B) (r s : k) :
    f (P X r s) = P (f X) r s := by
  simp [P]

lemma quat_rels [CharP k 2] (a b : k) :
    gx a b * gx a b = a • (1 : Quat k a b) + gx a b ∧
    gy a b * gx a b = gx a b * gy a b + gy a b ∧
    gy a b * gy a b = b • (1 : Quat k a b) := by
  have h1 : gx a b * gx a b + gx a b = algebraMap k _ a := by
    simpa [gx] using RingQuot.mkAlgHom_rel k (OMA.S_mo_301548.Rel.sqx (k := k) (a := a) (b := b))
  have h2 : gy a b * gy a b = algebraMap k _ b := by
    simpa [gy] using RingQuot.mkAlgHom_rel k (OMA.S_mo_301548.Rel.sqy (k := k) (a := a) (b := b))
  have h3 : gx a b * gy a b = gy a b * gx a b + gy a b := by
    simpa [gx, gy] using
      RingQuot.mkAlgHom_rel k (OMA.S_mo_301548.Rel.comm (k := k) (a := a) (b := b))
  refine ⟨?_, ?_, ?_⟩
  · calc gx a b * gx a b = (gx a b * gx a b + gx a b) + gx a b := by
          rw [add_assoc, add_self_B (k := k), add_zero]
      _ = a • 1 + gx a b := by rw [h1, Algebra.algebraMap_eq_smul_one]
  · rw [h3, add_assoc, add_self_B (k := k), add_zero]
  · rw [h2, Algebra.algebraMap_eq_smul_one]

lemma P_shift (X : B) (u r s : k) : P (X + u • (1 : B)) r s = P X (r + s * u) s := by
  unfold P
  rw [smul_add, smul_smul]
  module

lemma P_one (X : B) : P X (1 : k) 0 = 1 := by
  simp [P]

end Q301548

open Q301548

theorem OMA.solution : type_of% @OMA.S_mo_301548.main := by
  intro k _ _ a b a' b' u p q _ _ ha hN hb2
  have h2 : (2 : k) = 0 := by simpa using CharP.cast_eq_zero k 2
  obtain ⟨M, hM⟩ : ∃ M : k, (p ^ 2 + p * q + a' * q ^ 2) * M = 1 := ⟨_, mul_inv_cancel₀ hN⟩
  subst ha
  obtain ⟨hXX, hYX, hYY⟩ := quat_rels (k := k) (a' + (u ^ 2 + u)) b
  obtain ⟨hXX', hYX', hYY'⟩ := quat_rels (k := k) a' b'
  have hMa : a' + (u ^ 2 + u) + (u ^ 2 + u) = a' := by linear_combination (u ^ 2 + u) * h2
  obtain ⟨φ, hφx, hφy⟩ := hom_of (a' + (u ^ 2 + u)) b (gx a' b' + u • (1 : Quat k a' b'))
    (P (gx a' b') p q * gy a' b')
    (triple_X a' u _ hXX') (triple_XY u p q _ _ hYX')
    (by rw [triple_Y a' b' p q _ _ hXX' hYX' hYY', hb2])
  have hc : (M * (p + q + q * u)) ^ 2 + (M * (p + q + q * u)) * (M * q)
      + (a' + (u ^ 2 + u)) * (M * q) ^ 2 = M := by
    linear_combination M * hM + (M ^ 2 * (q * (u + 1) * (p + q * u + q))) * h2
  obtain ⟨ψ, hψx, hψy⟩ := hom_of a' b' (gx (a' + (u ^ 2 + u)) b + u • (1 : Quat k _ b))
    (P (gx (a' + (u ^ 2 + u)) b) (M * (p + q + q * u)) (M * q) * gy (a' + (u ^ 2 + u)) b)
    (by rw [triple_X _ u _ hXX, hMa])
    (triple_XY u _ _ _ _ hYX)
    (by
      rw [triple_Y _ b _ _ _ _ hXX hYX hYY, hc, hb2]
      congr 1
      linear_combination b' * hM)
  refine ⟨AlgEquiv.ofAlgHom φ ψ ?_ ?_⟩
  · apply hom_ext a' b'
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [hψx, map_add, map_smul, map_one, hφx, add_assoc, add_self_B (k := k), add_zero]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [hψy, map_mul, map_P, hφx, hφy, P_shift, ← mul_assoc, P_mul a' _ hXX']
      have e1 : (M * (p + q + q * u) + M * q * u) * p + a' * (M * q) * q = 1 := by
        linear_combination hM + (M * p * q * u) * h2
      have e2 : (M * (p + q + q * u) + M * q * u) * q + (M * q) * p + (M * q) * q = 0 := by
        linear_combination (M * (p * q + q ^ 2 + q ^ 2 * u)) * h2
      rw [e1, e2, P_one, one_mul]
  · apply hom_ext (a' + (u ^ 2 + u)) b
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [hφx, map_add, map_smul, map_one, hψx, add_assoc, add_self_B (k := k), add_zero]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [hφy, map_mul, map_P, hψx, hψy, P_shift, ← mul_assoc, P_mul (a' + (u ^ 2 + u)) _ hXX]
      have e3 : (p + q * u) * (M * (p + q + q * u)) + (a' + (u ^ 2 + u)) * q * (M * q) = 1 := by
        linear_combination hM + (M * (p * q * u + q ^ 2 * u ^ 2 + q ^ 2 * u)) * h2
      have e4 : (p + q * u) * (M * q) + q * (M * (p + q + q * u)) + q * (M * q) = 0 := by
        linear_combination (M * (p * q + q ^ 2 * u + q ^ 2)) * h2
      rw [e3, e4, P_one, one_mul]
