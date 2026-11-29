import OMAStatements.S_oeis_a381365
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OeisA381365Proof

open OMA.S_oeis_a381365

private lemma coeff_succ_X_mul {R : Type*} [CommRing R] (F : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff (k + 1) (PowerSeries.X * F) = PowerSeries.coeff k F := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, k)]
  · simp
  · intro x hx hne
    have hx' : x.1 + x.2 = k + 1 := by simpa using hx
    have hx1 : x.1 ≠ 1 := fun h => hne (Prod.ext h (by omega))
    simp [PowerSeries.coeff_X, hx1]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

private noncomputable def allOnes3 : PowerSeries (ZMod 3) :=
  PowerSeries.mk fun _ => (1 : ZMod 3)

private lemma allOnes3_mul_one_add_2X :
    allOnes3 * (1 + 2 * PowerSeries.X : PowerSeries (ZMod 3)) = 1 := by
  rw [mul_comm]
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add, map_mul, map_one,
      PowerSeries.constantCoeff_X, mul_zero, add_zero, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [allOnes3]
  | succ k =>
    rw [add_mul, one_mul, map_add, mul_assoc,
      show (2 : PowerSeries (ZMod 3)) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul, coeff_succ_X_mul]
    simp only [allOnes3, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
    decide

private lemma cancel_three_ps (F G : PowerSeries ℤ) (h : 3 * F = 3 * G) : F = G := by
  ext k
  have hk := congrArg (PowerSeries.coeff k) h
  rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from (map_ofNat PowerSeries.C 3).symm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at hk
  omega

private noncomputable def phi3 : PowerSeries ℤ →+* PowerSeries (ZMod 3) :=
  PowerSeries.map (Int.castRingHom (ZMod 3))

private lemma phi3_three : phi3 3 = 0 := by
  ext k
  rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from (map_ofNat PowerSeries.C 3).symm]
  simp only [phi3, PowerSeries.map_C, PowerSeries.coeff_C, map_zero]
  split_ifs
  · decide
  · rfl

private lemma phi3_two : phi3 2 = 2 := by
  rw [show (2 : PowerSeries ℤ) = 1 + 1 by norm_num, map_add, map_one]
  norm_num

private lemma phi3_one_add_2X :
    phi3 (1 + 2 * PowerSeries.X) = 1 + 2 * PowerSeries.X := by
  rw [map_add, map_one, map_mul, phi3_two, phi3, PowerSeries.map_X]

private lemma phi3_rhs (X Y Z : PowerSeries ℤ) : phi3 (3 + 3 * X * Y * Z) = 0 := by
  rw [map_add, map_mul, map_mul, map_mul, phi3_three, zero_mul, zero_mul, zero_mul, add_zero]

private lemma phi3_rhs1 (X Y Z : PowerSeries ℤ) : phi3 (1 + 3 * X * Y * Z) = 1 := by
  rw [map_add, map_one, map_mul, map_mul, map_mul, phi3_three, zero_mul, zero_mul, zero_mul, add_zero]

end OeisA381365Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a381365.main := by
  intro A hA n hn
  have h12A_dvd : ∀ k : ℕ, (3 : ℤ) ∣ PowerSeries.coeff k (1 + 2 * A) := by
    have hmod3 : (1 + 2 * PowerSeries.X : PowerSeries (ZMod 3)) *
        OeisA381365Proof.phi3 (1 + 2 * A) = 0 := by
      have h := congrArg OeisA381365Proof.phi3 hA.2
      rw [map_mul, OeisA381365Proof.phi3_one_add_2X, OeisA381365Proof.phi3_rhs] at h
      exact h
    have hzero : OeisA381365Proof.phi3 (1 + 2 * A) = 0 := by
      calc OeisA381365Proof.phi3 (1 + 2 * A)
          = 1 * OeisA381365Proof.phi3 (1 + 2 * A) := (one_mul _).symm
        _ = (OeisA381365Proof.allOnes3 * (1 + 2 * PowerSeries.X)) *
              OeisA381365Proof.phi3 (1 + 2 * A) := by
            rw [OeisA381365Proof.allOnes3_mul_one_add_2X]
        _ = OeisA381365Proof.allOnes3 *
              ((1 + 2 * PowerSeries.X) * OeisA381365Proof.phi3 (1 + 2 * A)) := by rw [mul_assoc]
        _ = OeisA381365Proof.allOnes3 * 0 := by rw [hmod3]
        _ = 0 := mul_zero _
    intro k
    have hk := congrArg (PowerSeries.coeff k) hzero
    simp only [OeisA381365Proof.phi3, PowerSeries.coeff_map, Int.coe_castRingHom, map_zero] at hk
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hk
  let B : PowerSeries ℤ := PowerSeries.mk fun k => PowerSeries.coeff k (1 + 2 * A) / 3
  have h12A_eq : 1 + 2 * A = 3 * B := by
    ext k
    rw [show (3 : PowerSeries ℤ) = PowerSeries.C 3 from (map_ofNat PowerSeries.C 3).symm,
      PowerSeries.coeff_C_mul]
    simp only [B, PowerSeries.coeff_mk]
    exact (Int.mul_ediv_cancel' (h12A_dvd k)).symm
  have hB_eq : (1 + 2 * PowerSeries.X) * B =
      1 + 3 * (1 + 2 * PowerSeries.X) * B * OMA.S_oeis_a381365.bilateralSum A := by
    apply OeisA381365Proof.cancel_three_ps
    have h := hA.2
    rw [h12A_eq] at h
    calc 3 * ((1 + 2 * PowerSeries.X) * B) = (1 + 2 * PowerSeries.X) * (3 * B) := by ring
      _ = 3 + 3 * (1 + 2 * PowerSeries.X) * (3 * B) * OMA.S_oeis_a381365.bilateralSum A := h
      _ = 3 * (1 + 3 * (1 + 2 * PowerSeries.X) * B * OMA.S_oeis_a381365.bilateralSum A) := by ring
  have hB_mod3 : OeisA381365Proof.phi3 B = OeisA381365Proof.allOnes3 := by
    have h := congrArg OeisA381365Proof.phi3 hB_eq
    rw [map_mul, OeisA381365Proof.phi3_one_add_2X, OeisA381365Proof.phi3_rhs1] at h
    calc OeisA381365Proof.phi3 B = 1 * OeisA381365Proof.phi3 B := (one_mul _).symm
      _ = (OeisA381365Proof.allOnes3 * (1 + 2 * PowerSeries.X)) * OeisA381365Proof.phi3 B := by
          rw [OeisA381365Proof.allOnes3_mul_one_add_2X]
      _ = OeisA381365Proof.allOnes3 * ((1 + 2 * PowerSeries.X) * OeisA381365Proof.phi3 B) := by
          rw [mul_assoc]
      _ = OeisA381365Proof.allOnes3 * 1 := by rw [h]
      _ = OeisA381365Proof.allOnes3 := mul_one _
  have hBn : ((PowerSeries.coeff n B : ℤ) : ZMod 3) = 1 := by
    have h := congrArg (PowerSeries.coeff n) hB_mod3
    simpa [OeisA381365Proof.phi3, OeisA381365Proof.allOnes3] using h
  have hAn : 2 * PowerSeries.coeff n A = 3 * PowerSeries.coeff n B := by
    have h := congrArg (PowerSeries.coeff n) h12A_eq
    rw [map_add, PowerSeries.coeff_one, if_neg (by omega), zero_add,
      show (2 : PowerSeries ℤ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul,
      show (3 : PowerSeries ℤ) = PowerSeries.C 3 from (map_ofNat PowerSeries.C 3).symm,
      PowerSeries.coeff_C_mul] at h
    exact h
  have hB1 : PowerSeries.coeff n B ≡ 1 [ZMOD ((3 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa using hBn
  rw [Int.modEq_iff_dvd] at hB1 ⊢
  obtain ⟨q, hq⟩ := hB1
  have h2a : (9 : ℤ) ∣ 3 - 2 * PowerSeries.coeff n A := by
    refine ⟨q, ?_⟩
    push_cast at hq
    linarith
  obtain ⟨r, hr⟩ := h2a
  refine ⟨5 * r + PowerSeries.coeff n A - 1, ?_⟩
  linarith
