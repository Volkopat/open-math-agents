import OMAStatements.S_oeis_a377100
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OeisA377100Proof

open OMA.S_oeis_a377100

private noncomputable def psSubPow3 (F : PowerSeries (ZMod 3)) (m : ℕ) : PowerSeries (ZMod 3) :=
  PowerSeries.mk fun n => if m ∣ n then PowerSeries.coeff (n / m) F else 0

private noncomputable def geomX : PowerSeries (ZMod 3) :=
  PowerSeries.mk fun n => if n = 0 then 0 else 1

private lemma map_psSubPow (A : PowerSeries ℤ) (m : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod 3)) (psSubPow A m) =
      psSubPow3 (PowerSeries.map (Int.castRingHom (ZMod 3)) A) m := by
  ext n
  simp only [PowerSeries.coeff_map, psSubPow, psSubPow3, PowerSeries.coeff_mk]
  split_ifs <;> simp

private lemma coeff_X_pow_mul_ps {R : Type*} [CommRing R] (k n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) =
      if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']

private lemma one_sub_X_pow_mul_subPow_geom (m : ℕ) (hm : 1 ≤ m) :
    (1 - PowerSeries.X ^ m) * psSubPow3 geomX m = PowerSeries.X ^ m := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul_ps, PowerSeries.coeff_X_pow]
  simp only [psSubPow3, geomX, PowerSeries.coeff_mk]
  by_cases hmn : m ≤ n
  · rw [if_pos hmn]
    by_cases hdvd : m ∣ n
    · have hdvd' : m ∣ n - m := by
        rcases hdvd with ⟨q, hq⟩
        exact ⟨q - 1, by
          have hq1 : 1 ≤ q := by nlinarith
          zify [hq1, hmn] at hq ⊢; linarith⟩
      rw [if_pos hdvd, if_pos hdvd']
      have hdiv_pos : n / m ≠ 0 := by
        rcases hdvd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by nlinarith
        rw [hq, Nat.mul_div_cancel_left q (by omega)]
        omega
      rw [if_neg hdiv_pos]
      by_cases heq : n = m
      · subst heq
        simp
      · have hdiv_sub : (n - m) / m ≠ 0 := by
          rcases hdvd with ⟨q, hq⟩
          have hq2 : 2 ≤ q := by
            by_contra hlt
            have : q = 0 ∨ q = 1 := by omega
            rcases this with rfl | rfl <;> omega
          have hsub : n - m = m * (q - 1) := by
            zify [hmn, (by omega : 1 ≤ q)] at hq ⊢; linarith
          rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
          omega
        rw [if_neg hdiv_sub, if_neg heq]
        simp
    · have hndvd' : ¬ (m ∣ n - m) := by
        intro h; apply hdvd
        rcases h with ⟨q, hq⟩
        exact ⟨q + 1, by rw [mul_add, mul_one]; omega⟩
      have hne : n ≠ m := fun h => hdvd (h ▸ dvd_refl m)
      rw [if_neg hdvd, if_neg hndvd', if_neg hne]
      simp
  · rw [if_neg hmn]
    have hne : n ≠ m := by omega
    rw [if_neg hne]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hndvd : ¬ (m ∣ n) := by
        intro h
        have := Nat.le_of_dvd (by omega) h
        omega
      rw [if_neg hndvd]; simp

private lemma cancel_coeff0_one (U F G : PowerSeries (ZMod 3))
    (hU0 : PowerSeries.coeff 0 U = 1) (h : U * F = U * G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i U * PowerSeries.coeff j F),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i U * PowerSeries.coeff j G)] at hn
    conv at hn => lhs; rw [Finset.sum_range_succ']
    conv at hn => rhs; rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, hU0, one_mul] at hn
    have htail :
        ∑ k ∈ Finset.range n, PowerSeries.coeff (k + 1) U * PowerSeries.coeff (n - (k + 1)) F =
        ∑ k ∈ Finset.range n, PowerSeries.coeff (k + 1) U * PowerSeries.coeff (n - (k + 1)) G := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      rw [ih (n - (k + 1)) (by omega)]
    rw [htail] at hn
    exact add_left_cancel hn

private lemma geomX_satisfies_eq :
    geomX * psSubPow3 geomX 2 = psSubPow3 geomX 3 + geomX ^ 2 * psSubPow3 geomX 2 := by
  have h1 : (1 - PowerSeries.X) * geomX = PowerSeries.X := by
    have h := one_sub_X_pow_mul_subPow_geom 1 (by decide)
    have hsub1 : psSubPow3 geomX 1 = geomX := by
      ext n; simp [psSubPow3]
    simpa [hsub1] using h
  have h2 : (1 - PowerSeries.X ^ 2) * psSubPow3 geomX 2 = PowerSeries.X ^ 2 :=
    one_sub_X_pow_mul_subPow_geom 2 (by decide)
  have h3 : (1 - PowerSeries.X ^ 3) * psSubPow3 geomX 3 = PowerSeries.X ^ 3 :=
    one_sub_X_pow_mul_subPow_geom 3 (by decide)
  have h3z : (3 : PowerSeries (ZMod 3)) = 0 := by
    ext k; rw [show (3 : PowerSeries (ZMod 3)) = PowerSeries.C 3 from rfl, PowerSeries.coeff_C]
    split_ifs <;> simp [show (3 : ZMod 3) = 0 by decide]
  have hcube : (1 - PowerSeries.X : PowerSeries (ZMod 3)) ^ 3 = 1 - PowerSeries.X ^ 3 := by
    calc (1 - PowerSeries.X : PowerSeries (ZMod 3)) ^ 3
        = 1 - PowerSeries.X ^ 3 - 3 * PowerSeries.X * (1 - PowerSeries.X) := by ring
      _ = 1 - PowerSeries.X ^ 3 := by rw [h3z, zero_mul, zero_mul, sub_zero]
  let U : PowerSeries (ZMod 3) := (1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)
  have hU0 : PowerSeries.coeff 0 U = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [U]
  have hmul : U * (geomX * psSubPow3 geomX 2) =
      U * (psSubPow3 geomX 3 + geomX ^ 2 * psSubPow3 geomX 2) := by
    have hL : U * (geomX * psSubPow3 geomX 2) = PowerSeries.X ^ 3 - PowerSeries.X ^ 4 := by
      calc U * (geomX * psSubPow3 geomX 2)
          = (1 - PowerSeries.X) * ((1 - PowerSeries.X) * geomX) *
              ((1 - PowerSeries.X ^ 2) * psSubPow3 geomX 2) := by dsimp only [U]; ring
        _ = (1 - PowerSeries.X) * PowerSeries.X * PowerSeries.X ^ 2 := by rw [h1, h2]
        _ = PowerSeries.X ^ 3 - PowerSeries.X ^ 4 := by ring
    have hR1 : U * psSubPow3 geomX 3 = PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
      have hUfac : U = (1 + PowerSeries.X) * (1 - PowerSeries.X ^ 3) := by
        rw [← hcube]; dsimp only [U]; ring
      calc U * psSubPow3 geomX 3
          = (1 + PowerSeries.X) * ((1 - PowerSeries.X ^ 3) * psSubPow3 geomX 3) := by
            rw [hUfac, mul_assoc]
        _ = (1 + PowerSeries.X) * PowerSeries.X ^ 3 := by rw [h3]
        _ = PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by ring
    have hR2 : U * (geomX ^ 2 * psSubPow3 geomX 2) = PowerSeries.X ^ 4 := by
      calc U * (geomX ^ 2 * psSubPow3 geomX 2)
          = ((1 - PowerSeries.X) * geomX) ^ 2 *
              ((1 - PowerSeries.X ^ 2) * psSubPow3 geomX 2) := by dsimp only [U]; ring
        _ = PowerSeries.X ^ 2 * PowerSeries.X ^ 2 := by rw [h1, h2]
        _ = PowerSeries.X ^ 4 := by ring
    rw [hL, mul_add, hR1, hR2]
    calc (PowerSeries.X ^ 3 - PowerSeries.X ^ 4 : PowerSeries (ZMod 3))
        = (PowerSeries.X ^ 3 + PowerSeries.X ^ 4) + PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 4 := by ring
      _ = (PowerSeries.X ^ 3 + PowerSeries.X ^ 4) + PowerSeries.X ^ 4 := by rw [h3z, zero_mul, sub_zero]
  exact cancel_coeff0_one U _ _ hU0 hmul

private lemma unique_A3_eq_geomX (A3 : PowerSeries (ZMod 3))
    (hA30 : PowerSeries.coeff 0 A3 = 0) (hA31 : PowerSeries.coeff 1 A3 = 1)
    (hA3eq : A3 * psSubPow3 A3 2 = psSubPow3 A3 3 + A3 ^ 2 * psSubPow3 A3 2) :
    A3 = geomX := by
  have hG0 : PowerSeries.coeff 0 geomX = 0 := by simp [geomX]
  have hG1 : PowerSeries.coeff 1 geomX = 1 := by simp [geomX]
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [hA30, hG0]
    | 1 => rw [hA31, hG1]
    | m + 2 =>
      have hsub2_0 : PowerSeries.coeff 0 (psSubPow3 A3 2) = 0 ∧
          PowerSeries.coeff 0 (psSubPow3 geomX 2) = 0 := by
        simp [psSubPow3, hA30, hG0]
      have hsub2_1 : PowerSeries.coeff 1 (psSubPow3 A3 2) = 0 ∧
          PowerSeries.coeff 1 (psSubPow3 geomX 2) = 0 := by
        simp [psSubPow3]
      have hsub2_2 : PowerSeries.coeff 2 (psSubPow3 A3 2) = 1 ∧
          PowerSeries.coeff 2 (psSubPow3 geomX 2) = 1 := by
        simp [psSubPow3, hA31, hG1]
      have hsub2_agree : ∀ j ≤ m + 3,
          PowerSeries.coeff j (psSubPow3 A3 2) = PowerSeries.coeff j (psSubPow3 geomX 2) := by
        intro j hj
        simp only [psSubPow3, PowerSeries.coeff_mk]
        split_ifs
        · exact ih (j / 2) (by omega)
        · rfl
      have hsub3_eq : PowerSeries.coeff (m + 4) (psSubPow3 A3 3) =
          PowerSeries.coeff (m + 4) (psSubPow3 geomX 3) := by
        simp only [psSubPow3, PowerSeries.coeff_mk]
        split_ifs
        · exact ih ((m + 4) / 3) (by omega)
        · rfl
      have hsq_agree : ∀ j ≤ m + 2,
          PowerSeries.coeff j (A3 ^ 2) = PowerSeries.coeff j (geomX ^ 2) := by
        intro j hj
        rw [sq, sq, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i l => PowerSeries.coeff i A3 * PowerSeries.coeff l A3),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i l => PowerSeries.coeff i geomX * PowerSeries.coeff l geomX)]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hi0 : i = 0
        · subst hi0; rw [hA30, hG0, zero_mul, zero_mul]
        · by_cases hij : i = j
          · subst hij; rw [Nat.sub_self, hA30, hG0, mul_zero, mul_zero]
          · rw [ih i (by omega), ih (j - i) (by omega)]
      have hR2_eq : PowerSeries.coeff (m + 4) (A3 ^ 2 * psSubPow3 A3 2) =
          PowerSeries.coeff (m + 4) (geomX ^ 2 * psSubPow3 geomX 2) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i l => PowerSeries.coeff i (A3 ^ 2) * PowerSeries.coeff l (psSubPow3 A3 2)),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i l => PowerSeries.coeff i (geomX ^ 2) * PowerSeries.coeff l (psSubPow3 geomX 2))]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases hlt : m + 4 - i < 2
        · have h01 : m + 4 - i = 0 ∨ m + 4 - i = 1 := by omega
          rcases h01 with h | h
          · rw [h, hsub2_0.1, hsub2_0.2, mul_zero, mul_zero]
          · rw [h, hsub2_1.1, hsub2_1.2, mul_zero, mul_zero]
        · by_cases hi0 : i = 0
          · subst hi0
            have hA20 : PowerSeries.coeff 0 (A3 ^ 2) = 0 := by
              rw [sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hA30, zero_mul]
            have hG20 : PowerSeries.coeff 0 (geomX ^ 2) = 0 := by
              rw [sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hG0, zero_mul]
            rw [hA20, hG20, zero_mul, zero_mul]
          · rw [hsq_agree i (by omega), hsub2_agree (m + 4 - i) (by omega)]
      have hLHS_eq : PowerSeries.coeff (m + 4) (A3 * psSubPow3 A3 2) =
          PowerSeries.coeff (m + 4) (geomX * psSubPow3 geomX 2) := by
        rw [hA3eq, geomX_satisfies_eq, map_add, map_add, hsub3_eq, hR2_eq]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i l => PowerSeries.coeff i A3 * PowerSeries.coeff l (psSubPow3 A3 2)),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i l => PowerSeries.coeff i geomX * PowerSeries.coeff l (psSubPow3 geomX 2))] at hLHS_eq
      conv at hLHS_eq => lhs; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      conv at hLHS_eq => rhs; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.sub_self, hsub2_0.1, hsub2_0.2, mul_zero, add_zero,
        show m + 4 - (m + 3) = 1 by omega, hsub2_1.1, hsub2_1.2,
        show m + 4 - (m + 2) = 2 by omega, hsub2_2.1, hsub2_2.2, mul_one] at hLHS_eq
      have hpre :
          ∑ x ∈ Finset.range (m + 2), PowerSeries.coeff x A3 * PowerSeries.coeff (m + 4 - x) (psSubPow3 A3 2) =
          ∑ x ∈ Finset.range (m + 2), PowerSeries.coeff x geomX * PowerSeries.coeff (m + 4 - x) (psSubPow3 geomX 2) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_range] at hx
        by_cases hx0 : x = 0
        · subst hx0; rw [hA30, hG0, zero_mul, zero_mul]
        · rw [ih x hx, hsub2_agree (m + 4 - x) (by omega)]
      rw [hpre] at hLHS_eq
      exact add_left_cancel hLHS_eq

private lemma map_A_eq_geomX {A : PowerSeries ℤ} (hA : IsA377100 A) :
    PowerSeries.map (Int.castRingHom (ZMod 3)) A = geomX := by
  let phi : PowerSeries ℤ →+* PowerSeries (ZMod 3) := PowerSeries.map (Int.castRingHom (ZMod 3))
  have hA30 : PowerSeries.coeff 0 (phi A) = 0 := by simp [phi, hA.1]
  have hA31 : PowerSeries.coeff 1 (phi A) = 1 := by simp [phi, hA.2.1]
  have hA3eq : phi A * psSubPow3 (phi A) 2 = psSubPow3 (phi A) 3 + (phi A) ^ 2 * psSubPow3 (phi A) 2 := by
    have h := congrArg phi hA.2.2
    simp only [map_mul, map_add, map_pow, phi, map_psSubPow] at h
    exact h
  exact unique_A3_eq_geomX (phi A) hA30 hA31 hA3eq

end OeisA377100Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a377100.main := by
  intro A hA n hn
  change PowerSeries.coeff n A ≡ 1 [ZMOD ((3 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff]
  have h := congrArg (PowerSeries.coeff n) (OeisA377100Proof.map_A_eq_geomX hA)
  simp only [PowerSeries.coeff_map, Int.coe_castRingHom, OeisA377100Proof.geomX,
    PowerSeries.coeff_mk, show n ≠ 0 by omega, ↓reduceIte] at h
  exact h
