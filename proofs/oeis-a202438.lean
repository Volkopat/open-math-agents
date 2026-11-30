import OMAStatements.S_oeis_a202438
import Mathlib

/-!
Proof of both congruences of OEIS A202438.

Notation: `B = Sum_n 9^n (2n+1) (-x)^(n(n+1)/2)`, `A^3 * B = 1`, `sec r F = Sum_k [x^(5k+r)] F x^k`,
`E5 F = F(x^5)`.

mod 25.
1. `A = A^25 * B^8`, and `A^25 = E5 (A^5) + 25 * Q` (Frobenius mod 5, lifted once).
2. Key fact (M): `sec 4 (B^8) = 5 * B^8 + 25 * R`.
   Then `sec 4 A = 5 * A^5 * B^8 + 25 * (..)` and `sec 4 (A^5 * B^8) = A * sec 4 (B^8) + 5 * (..)`,
   so `sec 4 (sec 4 A) = 25 * (..)`, which is the claim.
3. Proof of (M): `B = E5 b0 + x * E5 b1 + 5 * x^3 * E5 xi` (triangular numbers are 0, 1, 3 mod 5), so
   `sec 4 (B^8) = 5 * (14 (b0 b1)^4 + 56 xi (b0 b1) (b0^5 + x b1^5)) + 25 * (..)`, and modulo 5:
   `b0^5 + x b1^5 = B`, `xi = -B^5`, `b0 b1 = 3 B^2`. The last identity is equivalent to
   `[x^(5m+1)] B^2 = [x^m] B^2 (mod 5)` (lemma `lemH`), which is proved by writing
   `B = Sum_{t in Z} (-1)^t (4t+1) x^(2t^2+t) (mod 5)` and using the two maps
   `(s,t) -> (2t-s, -2s-t-1)` and `(s,t) -> (-s-2t-1, 2s-t)` on pairs with `2s^2+s+2t^2+t = m`.

mod 7. The argument already accepted for the mod 7 half: `A = B^2 * A^7` in characteristic 7.
-/

open PowerSeries

namespace A202438

theorem five_ne : (5 : ℕ) ≠ 0 := by norm_num

/-- `E5 F = F(x^5)`. -/
noncomputable abbrev E5 {R : Type*} [CommRing R] : PowerSeries R →ₐ[R] PowerSeries R :=
  PowerSeries.expand 5 five_ne

/-- Reduction of the coefficients modulo 5. -/
noncomputable abbrev red5 : PowerSeries ℤ →+* PowerSeries (ZMod 5) :=
  PowerSeries.map (Int.castRingHom (ZMod 5))

section Sec

variable {R : Type*} [CommRing R]

/-- `sec r F = Sum_k [x^(5k+r)] F * x^k`. -/
noncomputable def sec (r : ℕ) (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun k => coeff (5 * k + r) F

lemma coeff_sec (r k : ℕ) (F : PowerSeries R) : coeff k (sec r F) = coeff (5 * k + r) F := by
  unfold sec
  exact coeff_mk _ _

lemma coeff_congr {a b : ℕ} (F : PowerSeries R) (h : a = b) : coeff a F = coeff b F := by
  rw [h]

lemma sec_add (r : ℕ) (F G : PowerSeries R) : sec r (F + G) = sec r F + sec r G := by
  ext k
  simp only [coeff_sec, map_add]

lemma sec_C_mul (r : ℕ) (c : R) (F : PowerSeries R) : sec r (C c * F) = C c * sec r F := by
  ext k
  simp only [coeff_sec, coeff_C_mul]

lemma coeff_Xpow_E5 (s n : ℕ) (G : PowerSeries R) :
    coeff n (X ^ s * E5 G) = if s ≤ n ∧ 5 ∣ (n - s) then coeff ((n - s) / 5) G else 0 := by
  rw [coeff_X_pow_mul']
  by_cases h1 : s ≤ n
  · rw [if_pos h1, coeff_expand]
    by_cases h2 : 5 ∣ (n - s)
    · rw [if_pos h2, if_pos (And.intro h1 h2)]
    · rw [if_neg h2, if_neg (show ¬(s ≤ n ∧ 5 ∣ (n - s)) from fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (show ¬(s ≤ n ∧ 5 ∣ (n - s)) from fun h => h1 h.1)]

lemma sec_self (r : ℕ) (G : PowerSeries R) : sec r (X ^ r * E5 G) = G := by
  ext k
  rw [coeff_sec, coeff_Xpow_E5,
    if_pos (show r ≤ 5 * k + r ∧ 5 ∣ (5 * k + r - r) from ⟨by omega, by omega⟩)]
  exact coeff_congr G (by omega)

lemma sec_ne (r s : ℕ) (hr : r < 5) (hs : s < 5) (h : s ≠ r) (G : PowerSeries R) :
    sec r (X ^ s * E5 G) = 0 := by
  ext k
  rw [coeff_sec, coeff_Xpow_E5,
    if_neg (show ¬(s ≤ 5 * k + r ∧ 5 ∣ (5 * k + r - s)) from by omega), map_zero]

lemma dissect (F : PowerSeries R) :
    F = X ^ 0 * E5 (sec 0 F) + X ^ 1 * E5 (sec 1 F) + X ^ 2 * E5 (sec 2 F) +
      X ^ 3 * E5 (sec 3 F) + X ^ 4 * E5 (sec 4 F) := by
  ext n
  simp only [map_add, coeff_Xpow_E5, coeff_sec]
  split_ifs <;> first
    | (exfalso; omega)
    | (simp only [zero_add, add_zero]; exact coeff_congr F (by omega))

lemma sec4_E5_mul (G F : PowerSeries R) : sec 4 (E5 G * F) = G * sec 4 F := by
  have h : E5 G * F = X ^ 0 * E5 (G * sec 0 F) + X ^ 1 * E5 (G * sec 1 F) +
      X ^ 2 * E5 (G * sec 2 F) + X ^ 3 * E5 (G * sec 3 F) + X ^ 4 * E5 (G * sec 4 F) := by
    have hF := dissect F
    simp only [map_mul]
    linear_combination (E5 G) * hF
  rw [h, sec_add, sec_add, sec_add, sec_add,
    sec_ne 4 0 (by norm_num) (by norm_num) (by norm_num),
    sec_ne 4 1 (by norm_num) (by norm_num) (by norm_num),
    sec_ne 4 2 (by norm_num) (by norm_num) (by norm_num),
    sec_ne 4 3 (by norm_num) (by norm_num) (by norm_num), sec_self]
  simp only [zero_add]

lemma pow8_split (u v : PowerSeries R) :
    (u + 5 * v) ^ 8 = u ^ 8 + 40 * (u ^ 7 * v) +
      25 * (v ^ 2 * (28 * u ^ 6 + 280 * u ^ 5 * v + 1750 * u ^ 4 * v ^ 2 + 7000 * u ^ 3 * v ^ 3 +
        17500 * u ^ 2 * v ^ 4 + 25000 * u * v ^ 5 + 15625 * v ^ 6)) := by
  ring

lemma u8_expand (b0 b1 : PowerSeries R) :
    (E5 b0 + X * E5 b1) ^ 8 =
      X ^ 0 * E5 (b0 ^ 8 + 56 * X * b0 ^ 3 * b1 ^ 5) +
      X ^ 1 * E5 (8 * b0 ^ 7 * b1 + 28 * X * b0 ^ 2 * b1 ^ 6) +
      X ^ 2 * E5 (28 * b0 ^ 6 * b1 ^ 2 + 8 * X * b0 * b1 ^ 7) +
      X ^ 3 * E5 (56 * b0 ^ 5 * b1 ^ 3 + X * b1 ^ 8) +
      X ^ 4 * E5 (70 * b0 ^ 4 * b1 ^ 4) := by
  simp only [map_add, map_mul, map_pow, expand_X, map_ofNat]
  ring

lemma u7_expand (b0 b1 xi : PowerSeries R) :
    (E5 b0 + X * E5 b1) ^ 7 * (X ^ 3 * E5 xi) =
      X ^ 0 * E5 (21 * X * b0 ^ 5 * b1 ^ 2 * xi + X ^ 2 * b1 ^ 7 * xi) +
      X ^ 1 * E5 (35 * X * b0 ^ 4 * b1 ^ 3 * xi) +
      X ^ 2 * E5 (35 * X * b0 ^ 3 * b1 ^ 4 * xi) +
      X ^ 3 * E5 (b0 ^ 7 * xi + 21 * X * b0 ^ 2 * b1 ^ 5 * xi) +
      X ^ 4 * E5 (7 * b0 ^ 6 * b1 * xi + 7 * X * b0 * b1 ^ 6 * xi) := by
  simp only [map_add, map_mul, map_pow, expand_X, map_ofNat]
  ring

lemma sec4_u8 (b0 b1 : PowerSeries R) :
    sec 4 ((E5 b0 + X * E5 b1) ^ 8) = 70 * b0 ^ 4 * b1 ^ 4 := by
  rw [u8_expand, sec_add, sec_add, sec_add, sec_add,
    sec_ne 4 0 (by norm_num) (by norm_num) (by norm_num),
    sec_ne 4 1 (by norm_num) (by norm_num) (by norm_num),
    sec_ne 4 2 (by norm_num) (by norm_num) (by norm_num),
    sec_ne 4 3 (by norm_num) (by norm_num) (by norm_num), sec_self]
  simp only [zero_add]

lemma sec4_u7 (b0 b1 xi : PowerSeries R) :
    sec 4 ((E5 b0 + X * E5 b1) ^ 7 * (X ^ 3 * E5 xi)) =
      7 * b0 ^ 6 * b1 * xi + 7 * X * b0 * b1 ^ 6 * xi := by
  rw [u7_expand, sec_add, sec_add, sec_add, sec_add,
    sec_ne 4 0 (by norm_num) (by norm_num) (by norm_num),
    sec_ne 4 1 (by norm_num) (by norm_num) (by norm_num),
    sec_ne 4 2 (by norm_num) (by norm_num) (by norm_num),
    sec_ne 4 3 (by norm_num) (by norm_num) (by norm_num), sec_self]
  simp only [zero_add]

lemma sq_expand (b0 b1 : PowerSeries R) :
    (E5 b0 + X * E5 b1) ^ 2 =
      X ^ 0 * E5 (b0 ^ 2) + X ^ 1 * E5 (2 * b0 * b1) + X ^ 2 * E5 (b1 ^ 2) := by
  simp only [map_mul, map_pow, map_ofNat]
  ring

lemma sec1_sq (b0 b1 : PowerSeries R) : sec 1 ((E5 b0 + X * E5 b1) ^ 2) = 2 * b0 * b1 := by
  rw [sq_expand, sec_add, sec_add, sec_ne 1 0 (by norm_num) (by norm_num) (by norm_num), sec_self,
    sec_ne 1 2 (by norm_num) (by norm_num) (by norm_num)]
  simp only [zero_add, add_zero]

end Sec

/-! ### Frobenius modulo 5 and lifting -/

lemma frob5 (F : PowerSeries (ZMod 5)) : F ^ 5 = E5 F := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 5) 5 five_ne (f := F)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply] at h
  exact h.symm

lemma five_zero : (5 : PowerSeries (ZMod 5)) = 0 := by
  have h : (C (5 : ZMod 5) : PowerSeries (ZMod 5)) = 5 := map_ofNat C 5
  rw [← h, show (5 : ZMod 5) = 0 from by decide, map_zero]

lemma exists_C5_mul (G : PowerSeries ℤ) (h : red5 G = 0) :
    ∃ H : PowerSeries ℤ, G = C (5 : ℤ) * H := by
  refine ⟨PowerSeries.mk fun n => coeff n G / 5, ?_⟩
  ext n
  simp only [coeff_C_mul, coeff_mk]
  have hn : ((coeff n G : ℤ) : ZMod 5) = 0 := by
    have h' := congrArg (fun T => coeff n T) h
    simpa [coeff_map] using h'
  have hd : (5 : ℤ) ∣ coeff n G := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hn
  omega

/-! ### The descent: from the key fact (M) to the congruence modulo 25 -/

lemma descent (A B : PowerSeries ℤ) (hAB : A ^ 3 * B = 1)
    (hM : ∃ Rb : PowerSeries ℤ, sec 4 (B ^ 8) = C (5 : ℤ) * B ^ 8 + C (25 : ℤ) * Rb) :
    ∀ n : ℕ, (25 : ℤ) ∣ coeff (25 * n + 24) A := by
  obtain ⟨Rb, hRb⟩ := hM
  have hC5 : (C (5 : ℤ) : PowerSeries ℤ) = 5 := map_ofNat C 5
  have hC25 : (C (25 : ℤ) : PowerSeries ℤ) = 25 := map_ofNat C 25
  obtain ⟨H, hH⟩ := exists_C5_mul (A ^ 5 - E5 A) (by
    rw [map_sub, map_pow, map_expand, frob5, sub_self])
  have hA5 : A ^ 5 = E5 A + C (5 : ℤ) * H := by linear_combination hH
  have hA : A = A ^ 25 * B ^ 8 := by
    calc A = A * (A ^ 3 * B) ^ 8 := by rw [hAB, one_pow, mul_one]
      _ = A ^ 25 * B ^ 8 := by ring
  obtain ⟨Q, hQ⟩ : ∃ Q : PowerSeries ℤ, A ^ 25 = E5 (A ^ 5) + C (25 : ℤ) * Q := by
    refine ⟨E5 A ^ 4 * H + 10 * E5 A ^ 3 * H ^ 2 + 50 * E5 A ^ 2 * H ^ 3 + 125 * E5 A * H ^ 4 +
      125 * H ^ 5, ?_⟩
    rw [map_pow, hC25]
    calc A ^ 25 = (A ^ 5) ^ 5 := by ring
      _ = (E5 A + 5 * H) ^ 5 := by rw [hA5, hC5]
      _ = _ := by ring
  have e1 : A = E5 (A ^ 5) * B ^ 8 + C (25 : ℤ) * (Q * B ^ 8) := by
    calc A = A ^ 25 * B ^ 8 := hA
      _ = (E5 (A ^ 5) + C (25 : ℤ) * Q) * B ^ 8 := by rw [hQ]
      _ = _ := by ring
  have h1 : sec 4 A =
      C (5 : ℤ) * (A ^ 5 * B ^ 8) + C (25 : ℤ) * (A ^ 5 * Rb + sec 4 (Q * B ^ 8)) := by
    calc sec 4 A = sec 4 (E5 (A ^ 5) * B ^ 8 + C (25 : ℤ) * (Q * B ^ 8)) := congrArg (sec 4) e1
      _ = A ^ 5 * sec 4 (B ^ 8) + C (25 : ℤ) * sec 4 (Q * B ^ 8) := by
          rw [sec_add, sec4_E5_mul, sec_C_mul]
      _ = _ := by rw [hRb]; ring
  have e3 : A ^ 5 * B ^ 8 = E5 A * B ^ 8 + C (5 : ℤ) * (H * B ^ 8) := by rw [hA5]; ring
  have h3 : sec 4 (A ^ 5 * B ^ 8) =
      C (5 : ℤ) * (A * B ^ 8 + sec 4 (H * B ^ 8)) + C (25 : ℤ) * (A * Rb) := by
    rw [e3, sec_add, sec4_E5_mul, sec_C_mul, hRb, hC5, hC25]
    ring
  have h4 : sec 4 (sec 4 A) = C (25 : ℤ) * (A * B ^ 8 + sec 4 (H * B ^ 8) + 5 * (A * Rb) +
      sec 4 (A ^ 5 * Rb + sec 4 (Q * B ^ 8))) := by
    rw [h1, sec_add, sec_C_mul, sec_C_mul, h3, hC5, hC25]
    ring
  intro n
  have h6 := congrArg (fun T => coeff n T) h4
  simp only [coeff_sec, coeff_C_mul] at h6
  have e : 25 * n + 24 = 5 * (5 * n + 4) + 4 := by ring
  rw [e, h6]
  exact dvd_mul_right _ _

/-! ### The key fact (M), from three facts about `B` modulo 5 -/

lemma red5_dissect (B b0 b1 xi : PowerSeries ℤ)
    (hB : B = E5 b0 + X * E5 b1 + C (5 : ℤ) * (X ^ 3 * E5 xi)) :
    red5 B = E5 (red5 b0) + X * E5 (red5 b1) := by
  rw [hB, show (C (5 : ℤ) : PowerSeries ℤ) = 5 from map_ofNat C 5]
  simp only [map_add, map_mul, map_pow, map_expand, map_X, map_ofNat]
  rw [five_zero, zero_mul, add_zero]

lemma prod_of_sec1 (B5 β0 β1 : PowerSeries (ZMod 5)) (hB5 : B5 = E5 β0 + X * E5 β1)
    (hs : sec 1 (B5 ^ 2) = B5 ^ 2) : β0 * β1 = 3 * B5 ^ 2 := by
  have h1 : sec 1 (B5 ^ 2) = 2 * β0 * β1 := by
    rw [hB5]
    exact sec1_sq β0 β1
  rw [hs] at h1
  linear_combination (-3 : PowerSeries (ZMod 5)) * h1 - (β0 * β1) * five_zero

lemma mainM_alg (B b0 b1 xi : PowerSeries ℤ)
    (hB : B = E5 b0 + X * E5 b1 + C (5 : ℤ) * (X ^ 3 * E5 xi))
    (hH : red5 b0 * red5 b1 = 3 * (red5 B) ^ 2)
    (hXi : red5 xi = -(red5 B) ^ 5) :
    ∃ Rb : PowerSeries ℤ, sec 4 (B ^ 8) = C (5 : ℤ) * B ^ 8 + C (25 : ℤ) * Rb := by
  have hC5 : (C (5 : ℤ) : PowerSeries ℤ) = 5 := map_ofNat C 5
  have hC25 : (C (25 : ℤ) : PowerSeries ℤ) = 25 := map_ofNat C 25
  have hC40 : (C (40 : ℤ) : PowerSeries ℤ) = 40 := map_ofNat C 40
  obtain ⟨u, hu⟩ : ∃ u : PowerSeries ℤ, u = E5 b0 + X * E5 b1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : PowerSeries ℤ, v = X ^ 3 * E5 xi := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : PowerSeries ℤ, P = v ^ 2 * (28 * u ^ 6 + 280 * u ^ 5 * v +
      1750 * u ^ 4 * v ^ 2 + 7000 * u ^ 3 * v ^ 3 + 17500 * u ^ 2 * v ^ 4 + 25000 * u * v ^ 5 +
      15625 * v ^ 6) := ⟨_, rfl⟩
  have hB8 : B ^ 8 = u ^ 8 + C (40 : ℤ) * (u ^ 7 * v) + C (25 : ℤ) * P := by
    rw [hB, ← hu, ← hv, hC5, hC25, hC40, hP]
    exact pow8_split u v
  have hs8 : sec 4 (u ^ 8) = 70 * b0 ^ 4 * b1 ^ 4 := by
    rw [hu]
    exact sec4_u8 b0 b1
  have hs7 : sec 4 (u ^ 7 * v) = 7 * b0 ^ 6 * b1 * xi + 7 * X * b0 * b1 ^ 6 * xi := by
    rw [hu, hv]
    exact sec4_u7 b0 b1 xi
  have hsec : sec 4 (B ^ 8) =
      C (5 : ℤ) * (14 * (b0 * b1) ^ 4 + 56 * xi * (b0 * b1) * (b0 ^ 5 + X * b1 ^ 5)) +
        C (25 : ℤ) * sec 4 P := by
    rw [hB8, sec_add, sec_add, sec_C_mul, sec_C_mul, hs8, hs7, hC5, hC40]
    ring
  have hB5 := red5_dissect B b0 b1 xi hB
  have hG : (red5 b0) ^ 5 + X * (red5 b1) ^ 5 = red5 B := by
    rw [frob5, frob5, hB5]
  have hmod : red5 (14 * (b0 * b1) ^ 4 + 56 * xi * (b0 * b1) * (b0 ^ 5 + X * b1 ^ 5)) =
      (red5 B) ^ 8 := by
    calc red5 (14 * (b0 * b1) ^ 4 + 56 * xi * (b0 * b1) * (b0 ^ 5 + X * b1 ^ 5))
        = 14 * (red5 b0 * red5 b1) ^ 4 +
            56 * red5 xi * (red5 b0 * red5 b1) * ((red5 b0) ^ 5 + X * (red5 b1) ^ 5) := by
          simp only [map_add, map_mul, map_pow, map_ofNat, map_X]
      _ = 14 * (3 * (red5 B) ^ 2) ^ 4 + 56 * (-(red5 B) ^ 5) * (3 * (red5 B) ^ 2) * red5 B := by
          rw [hH, hXi, hG]
      _ = (red5 B) ^ 8 := by linear_combination (193 * (red5 B) ^ 8) * five_zero
  obtain ⟨H1, hH1⟩ := exists_C5_mul
    (14 * (b0 * b1) ^ 4 + 56 * xi * (b0 * b1) * (b0 ^ 5 + X * b1 ^ 5) - B ^ 8)
    (by rw [map_sub, hmod, map_pow, sub_self])
  refine ⟨H1 + sec 4 P, ?_⟩
  rw [hsec]
  rw [hC5] at hH1 ⊢
  rw [hC25]
  linear_combination 5 * hH1

/-! ### Arithmetic of the exponents and coefficients of `B` -/

def tri (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The coefficients of `B`. -/
def bb (m : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (m + 1),
    if tri n = m then (9 : ℤ) ^ n * (2 * (n : ℤ) + 1) * (-1 : ℤ) ^ m else 0

lemma two_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  unfold tri
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

lemma tri_mod5 (n : ℕ) :
    (tri n % 5 = 0 ∧ (n % 5 = 0 ∨ n % 5 = 4)) ∨ (tri n % 5 = 1 ∧ (n % 5 = 1 ∨ n % 5 = 3)) ∨
      (tri n % 5 = 3 ∧ n % 5 = 2) := by
  have h := two_tri n
  obtain ⟨q, hq⟩ : ∃ q, n = 5 * q ∨ n = 5 * q + 1 ∨ n = 5 * q + 2 ∨ n = 5 * q + 3 ∨
      n = 5 * q + 4 := ⟨n / 5, by omega⟩
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · have e : 5 * q * (5 * q + 1) = 5 * (q * (5 * q + 1)) := by ring
    omega
  · have e : (5 * q + 1) * (5 * q + 1 + 1) = 5 * (5 * q * q + 3 * q) + 2 := by ring
    omega
  · have e : (5 * q + 2) * (5 * q + 2 + 1) = 5 * (5 * q * q + 5 * q + 1) + 1 := by ring
    omega
  · have e : (5 * q + 3) * (5 * q + 3 + 1) = 5 * (5 * q * q + 7 * q + 2) + 2 := by ring
    omega
  · have e : (5 * q + 4) * (5 * q + 4 + 1) = 5 * ((5 * q + 4) * (q + 1)) := by ring
    omega

lemma le_tri (n : ℕ) : n ≤ tri n := by
  have h := two_tri n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · have h2 : n * 2 ≤ n * (n + 1) := Nat.mul_le_mul_left n (by omega)
    omega

lemma tri_lt {a b : ℕ} (h : a < b) : tri a < tri b := by
  have h1 := two_tri a
  have h2 := two_tri b
  have h3 : (a + 1) * (a + 1 + 1) ≤ b * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : (a + 1) * (a + 1 + 1) = a * (a + 1) + 2 * (a + 1) := by ring
  omega

lemma tri_inj {a b : ℕ} (h : tri a = tri b) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have := tri_lt hlt
    omega
  · exact heq
  · have := tri_lt hgt
    omega

lemma tri_five (j : ℕ) : tri (5 * j + 2) = 25 * tri j + 3 := by
  have h1 := two_tri (5 * j + 2)
  have h2 := two_tri j
  have e : (5 * j + 2) * (5 * j + 2 + 1) = 25 * (j * (j + 1)) + 6 := by ring
  omega

lemma tri_even (k : ℕ) : tri (2 * k) = k * (2 * k + 1) := by
  unfold tri
  rw [mul_assoc]
  exact Nat.mul_div_cancel_left _ (by norm_num)

lemma tri_odd (k : ℕ) : tri (2 * k + 1) = (2 * k + 1) * (k + 1) := by
  unfold tri
  have e : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
  rw [e]
  exact Nat.mul_div_cancel_left _ (by norm_num)

lemma bb_zero_of (m : ℕ) (h : m % 5 = 2 ∨ m % 5 = 4) : bb m = 0 := by
  unfold bb
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [if_neg]
  intro hn
  have := tri_mod5 n
  omega

lemma bb_dvd (k : ℕ) : (5 : ℤ) ∣ bb (5 * k + 3) := by
  unfold bb
  refine Finset.dvd_sum fun n _ => ?_
  split_ifs with hn
  · have := tri_mod5 n
    have h5 : (5 : ℤ) ∣ 2 * (n : ℤ) + 1 := by omega
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h5 _) _
  · exact dvd_zero _

lemma bb_tri (n : ℕ) : bb (tri n) = (9 : ℤ) ^ n * (2 * (n : ℤ) + 1) * (-1 : ℤ) ^ tri n := by
  unfold bb
  rw [Finset.sum_eq_single n]
  · rw [if_pos rfl]
  · intro n' _ hne
    rw [if_neg (fun h => hne (tri_inj h))]
  · intro hn
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_tri n))) hn

lemma bb_nontri (m : ℕ) (h : ∀ n, tri n ≠ m) : bb m = 0 := by
  unfold bb
  exact Finset.sum_eq_zero fun n _ => if_neg (h n)

lemma neg_one_pow_a (j : ℕ) : (-1 : ZMod 5) ^ (5 * j + 2) = (-1) ^ j := by
  rw [pow_add, pow_mul, Odd.neg_one_pow (by decide : Odd 5), Even.neg_one_pow (by decide : Even 2),
    mul_one]

lemma neg_one_pow_b (T : ℕ) : (-1 : ZMod 5) ^ (25 * T + 3) = -(-1) ^ T := by
  rw [pow_add, pow_mul, Odd.neg_one_pow (by decide : Odd 25), Odd.neg_one_pow (by decide : Odd 3),
    mul_neg, mul_one]

lemma xi_cast (k : ℕ) :
    ((bb (5 * k + 3) / 5 : ℤ) : ZMod 5) =
      -(if 5 ∣ k then ((bb (k / 5) : ℤ) : ZMod 5) else 0) := by
  have h9 : (9 : ZMod 5) = -1 := by decide
  by_cases hex : ∃ n, tri n = 5 * k + 3
  · obtain ⟨n, hn⟩ := hex
    have hmod := tri_mod5 n
    obtain ⟨j, rfl⟩ : ∃ j, n = 5 * j + 2 := ⟨n / 5, by omega⟩
    have htf := tri_five j
    have hk5 : k / 5 = tri j := by omega
    have hdiv : 5 ∣ k := by omega
    have hX : (9 : ℤ) ^ (5 * j + 2) * (2 * ((5 * j + 2 : ℕ) : ℤ) + 1) * (-1 : ℤ) ^ tri (5 * j + 2) =
        5 * ((9 : ℤ) ^ (5 * j + 2) * (2 * (j : ℤ) + 1) * (-1 : ℤ) ^ tri (5 * j + 2)) := by
      push_cast
      ring
    rw [← hn, bb_tri, if_pos hdiv, hk5, bb_tri, hX, Int.mul_ediv_cancel_left _ (by norm_num), htf]
    push_cast
    rw [h9, neg_one_pow_a, neg_one_pow_b]
    ring
  · have h0 : bb (5 * k + 3) = 0 := bb_nontri _ (fun n hn => hex ⟨n, hn⟩)
    rw [h0]
    by_cases hd : 5 ∣ k
    · have h1 : bb (k / 5) = 0 :=
        bb_nontri _ (fun j hj => hex ⟨5 * j + 2, by have := tri_five j; omega⟩)
      rw [if_pos hd, h1]
      simp
    · rw [if_neg hd]
      simp

/-! ### `B` modulo 5 as a sum over the integers, and the lattice lemma -/

def sgn (t : ℤ) : ℤ := if t % 2 = 0 then 1 else -1

def wt (t : ℤ) : ℤ := sgn t * (4 * t + 1)

def ee (t : ℤ) : ℕ := (2 * t ^ 2 + t).toNat

lemma sgn_congr {a b : ℤ} (h : (a - b) % 2 = 0) : sgn a = sgn b := by
  unfold sgn
  split_ifs <;> omega

lemma sgn_anti {a b : ℤ} (h : (a - b) % 2 = 1) : sgn a = -sgn b := by
  unfold sgn
  split_ifs <;> omega

lemma sgn_nat (k : ℕ) : sgn (k : ℤ) = (-1) ^ k := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · rw [Even.neg_one_pow ⟨r, hr⟩]
    unfold sgn
    rw [if_pos (by omega)]
  · rw [Odd.neg_one_pow ⟨r, hr⟩]
    unfold sgn
    rw [if_neg (by omega)]

lemma ee_nonneg (t : ℤ) : 0 ≤ 2 * t ^ 2 + t := by
  rcases le_or_gt 0 t with h | h
  · nlinarith [sq_nonneg t]
  · nlinarith [mul_nonneg (show (0 : ℤ) ≤ -t by omega) (show (0 : ℤ) ≤ -(2 * t + 1) by omega)]

lemma ee_cast (t : ℤ) : ((ee t : ℕ) : ℤ) = 2 * t ^ 2 + t :=
  Int.toNat_of_nonneg (ee_nonneg t)

lemma le_ee (t : ℤ) : t ≤ 2 * t ^ 2 + t ∧ -t ≤ 2 * t ^ 2 + t := by
  constructor
  · nlinarith [sq_nonneg t]
  · rcases le_or_gt 0 t with h | h
    · nlinarith [sq_nonneg t]
    · nlinarith [mul_nonneg (show (0 : ℤ) ≤ -t by omega) (show (0 : ℤ) ≤ -(t + 1) by omega)]

def tOf (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n + 1) / 2 : ℕ) : ℤ)

def nOf (t : ℤ) : ℕ := if 0 ≤ t then (2 * t).toNat else (-2 * t - 1).toNat

lemma tOf_even (k : ℕ) : tOf (2 * k) = (k : ℤ) := by
  unfold tOf
  rw [if_pos (by omega)]
  omega

lemma tOf_odd (k : ℕ) : tOf (2 * k + 1) = -((k : ℤ) + 1) := by
  unfold tOf
  rw [if_neg (by omega)]
  omega

lemma nOf_tOf (n : ℕ) : nOf (tOf n) = n := by
  unfold tOf
  by_cases hn : n % 2 = 0
  · rw [if_pos hn]
    unfold nOf
    rw [if_pos (by omega)]
    have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ 2 * ((n / 2 : ℕ) : ℤ) by omega)
    omega
  · rw [if_neg hn]
    unfold nOf
    rw [if_neg (by omega)]
    have h := Int.toNat_of_nonneg
      (show (0 : ℤ) ≤ -2 * (-(((n + 1) / 2 : ℕ) : ℤ)) - 1 by omega)
    omega

lemma tOf_nOf (t : ℤ) : tOf (nOf t) = t := by
  unfold nOf
  by_cases ht : 0 ≤ t
  · rw [if_pos ht]
    have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ 2 * t by omega)
    unfold tOf
    split_ifs <;> omega
  · rw [if_neg ht]
    have h := Int.toNat_of_nonneg (show (0 : ℤ) ≤ -2 * t - 1 by omega)
    unfold tOf
    split_ifs <;> omega

lemma ee_tOf (n : ℕ) : ee (tOf n) = tri n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [tOf_even, tri_even]
    have e : ((ee (k : ℤ) : ℕ) : ℤ) = ((k * (2 * k + 1) : ℕ) : ℤ) := by
      rw [ee_cast]
      push_cast
      ring
    exact_mod_cast e
  · rw [tOf_odd, tri_odd]
    have e : ((ee (-((k : ℤ) + 1)) : ℕ) : ℤ) = (((2 * k + 1) * (k + 1) : ℕ) : ℤ) := by
      rw [ee_cast]
      push_cast
      ring
    exact_mod_cast e

lemma tri_nOf (t : ℤ) : tri (nOf t) = ee t := by
  rw [← ee_tOf (nOf t), tOf_nOf]

lemma wt_tOf (n : ℕ) :
    (((9 : ℤ) ^ n * (2 * (n : ℤ) + 1) * (-1 : ℤ) ^ tri n : ℤ) : ZMod 5) =
      ((wt (tOf n) : ℤ) : ZMod 5) := by
  have h9 : (9 : ZMod 5) = -1 := by decide
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [tOf_even, tri_even, wt, sgn_nat]
    push_cast
    rw [h9, Even.neg_one_pow (⟨k, by omega⟩ : Even (2 * k)), pow_mul',
      Odd.neg_one_pow (⟨k, rfl⟩ : Odd (2 * k + 1))]
    ring
  · have h3 : sgn (-((k : ℤ) + 1)) = (-1) ^ (k + 1) := by
      rw [← sgn_nat (k + 1)]
      exact sgn_congr (by push_cast; omega)
    rw [tOf_odd, tri_odd, wt, h3]
    push_cast
    rw [h9, Odd.neg_one_pow (⟨k, rfl⟩ : Odd (2 * k + 1)), pow_mul,
      Odd.neg_one_pow (⟨k, rfl⟩ : Odd (2 * k + 1))]
    ring

noncomputable def Ibox (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) N

lemma claimT (N m : ℕ) (hm : m ≤ N) :
    ((bb m : ℤ) : ZMod 5) =
      ∑ t ∈ (Ibox N).filter (fun t => m = ee t), ((wt t : ℤ) : ZMod 5) := by
  have hL : ((bb m : ℤ) : ZMod 5) =
      ∑ n ∈ (Finset.range (m + 1)).filter (fun n => tri n = m),
        (((9 : ℤ) ^ n * (2 * (n : ℤ) + 1) * (-1 : ℤ) ^ m : ℤ) : ZMod 5) := by
    rw [bb, Int.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : tri n = m
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, Int.cast_zero]
  rw [hL]
  refine Finset.sum_nbij' tOf nOf ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    simp only [Finset.mem_filter, Ibox, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · unfold tOf
      split_ifs <;> omega
    · rw [ee_tOf]
      exact hn.2.symm
  · intro t ht
    simp only [Finset.mem_filter, Ibox, Finset.mem_Icc] at ht
    simp only [Finset.mem_filter, Finset.mem_range]
    have h1 := tri_nOf t
    have h2 := le_tri (nOf t)
    omega
  · intro n _
    exact nOf_tOf n
  · intro t _
    exact tOf_nOf t
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rw [← hn.2]
    exact wt_tOf n

noncomputable def th (N : ℕ) : PowerSeries (ZMod 5) :=
  ∑ t ∈ Ibox N, C ((wt t : ℤ) : ZMod 5) * X ^ ee t

noncomputable def SS (M : ℕ) : Finset (ℤ × ℤ) :=
  (Ibox M ×ˢ Ibox M).filter (fun z : ℤ × ℤ => M = ee z.1 + ee z.2)

def FF (z : ℤ × ℤ) : ZMod 5 := ((wt z.1 * wt z.2 : ℤ) : ZMod 5)

lemma coeff_sq (M : ℕ) :
    coeff M ((red5 (PowerSeries.mk bb)) ^ 2) = ∑ z ∈ SS M, FF z := by
  have hT : ∀ i ≤ M, coeff i (red5 (PowerSeries.mk bb)) = coeff i (th M) := by
    intro i hi
    rw [coeff_map, coeff_mk, eq_intCast, claimT M i hi, Finset.sum_filter, th, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [coeff_C_mul_X_pow]
  have h1 : coeff M ((red5 (PowerSeries.mk bb)) ^ 2) = coeff M (th M ^ 2) := by
    rw [pow_two, pow_two, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hT p.1 (by omega), hT p.2 (by omega)]
  have h2 : th M ^ 2 =
      ∑ z ∈ Ibox M ×ˢ Ibox M, C ((wt z.1 * wt z.2 : ℤ) : ZMod 5) * X ^ (ee z.1 + ee z.2) := by
    rw [pow_two, th, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun z _ => ?_
    show C ((wt z.1 : ℤ) : ZMod 5) * X ^ ee z.1 * (C ((wt z.2 : ℤ) : ZMod 5) * X ^ ee z.2) =
      C ((wt z.1 * wt z.2 : ℤ) : ZMod 5) * X ^ (ee z.1 + ee z.2)
    rw [Int.cast_mul, map_mul, pow_add]
    ring
  rw [h1, h2, map_sum, SS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [coeff_C_mul_X_pow, FF]

lemma mem_SS (M : ℕ) (z : ℤ × ℤ) :
    z ∈ SS M ↔ (M : ℤ) = 2 * z.1 ^ 2 + z.1 + 2 * z.2 ^ 2 + z.2 := by
  have h1 := ee_cast z.1
  have h2 := ee_cast z.2
  have b1 := le_ee z.1
  have b2 := le_ee z.2
  have n1 := ee_nonneg z.1
  have n2 := ee_nonneg z.2
  simp only [SS, Ibox, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩
    omega
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩ <;> omega

lemma wt_pair (s t : ℤ) :
    wt (2 * t - s) * wt (-2 * s - t - 1) + wt (-s - 2 * t - 1) * wt (2 * s - t) =
      6 * (wt s * wt t) := by
  have a1 : sgn (2 * t - s) = sgn s := sgn_congr (by omega)
  have a2 : sgn (-2 * s - t - 1) = -sgn t := sgn_anti (by omega)
  have a3 : sgn (-s - 2 * t - 1) = -sgn s := sgn_anti (by omega)
  have a4 : sgn (2 * s - t) = sgn t := sgn_congr (by omega)
  unfold wt
  rw [a1, a2, a3, a4]
  ring

def phiP (w : ℤ × ℤ) : ℤ × ℤ := (2 * w.2 - w.1, -2 * w.1 - w.2 - 1)

def psiP (z : ℤ × ℤ) : ℤ × ℤ := ((-z.1 - 2 * z.2 - 2) / 5, (2 * z.1 - z.2 - 1) / 5)

def phiQ (w : ℤ × ℤ) : ℤ × ℤ := (-w.1 - 2 * w.2 - 1, 2 * w.1 - w.2)

def psiQ (z : ℤ × ℤ) : ℤ × ℤ := ((2 * z.2 - z.1 - 1) / 5, (-z.2 - 2 * z.1 - 2) / 5)

lemma eq_fwd (m : ℕ) (s t : ℤ) (h : (m : ℤ) = 2 * s ^ 2 + s + 2 * t ^ 2 + t) :
    ((5 * m + 1 : ℕ) : ℤ) =
      2 * (2 * t - s) ^ 2 + (2 * t - s) + 2 * (-2 * s - t - 1) ^ 2 + (-2 * s - t - 1) := by
  push_cast
  linear_combination 5 * h

lemma eq_fwdQ (m : ℕ) (s t : ℤ) (h : (m : ℤ) = 2 * s ^ 2 + s + 2 * t ^ 2 + t) :
    ((5 * m + 1 : ℕ) : ℤ) =
      2 * (-s - 2 * t - 1) ^ 2 + (-s - 2 * t - 1) + 2 * (2 * s - t) ^ 2 + (2 * s - t) := by
  push_cast
  linear_combination 5 * h

lemma eq_bwd (m : ℕ) (s' t' : ℤ)
    (h : ((5 * m + 1 : ℕ) : ℤ) = 2 * s' ^ 2 + s' + 2 * t' ^ 2 + t')
    (hP : (2 * s' - t' - 1) % 5 = 0) :
    (m : ℤ) = 2 * ((-s' - 2 * t' - 2) / 5) ^ 2 + (-s' - 2 * t' - 2) / 5 +
      2 * ((2 * s' - t' - 1) / 5) ^ 2 + (2 * s' - t' - 1) / 5 := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * s' - t' - 1 = 5 * t := ⟨(2 * s' - t' - 1) / 5, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s : ℤ, -s' - 2 * t' - 2 = 5 * s := ⟨(-s' - 2 * t' - 2) / 5, by omega⟩
  have e1 : (-s' - 2 * t' - 2) / 5 = s := by omega
  have e2 : (2 * s' - t' - 1) / 5 = t := by omega
  rw [e1, e2]
  have hs' : s' = 2 * t - s := by omega
  have ht' : t' = -2 * s - t - 1 := by omega
  rw [hs', ht'] at h
  push_cast at h
  have h5 : 5 * (m : ℤ) = 5 * (2 * s ^ 2 + s + 2 * t ^ 2 + t) := by linear_combination h
  omega

lemma eq_bwdQ (m : ℕ) (s' t' : ℤ)
    (h : ((5 * m + 1 : ℕ) : ℤ) = 2 * s' ^ 2 + s' + 2 * t' ^ 2 + t')
    (hQ : (2 * t' - s' - 1) % 5 = 0) :
    (m : ℤ) = 2 * ((2 * t' - s' - 1) / 5) ^ 2 + (2 * t' - s' - 1) / 5 +
      2 * ((-t' - 2 * s' - 2) / 5) ^ 2 + (-t' - 2 * s' - 2) / 5 := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ, 2 * t' - s' - 1 = 5 * s := ⟨(2 * t' - s' - 1) / 5, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, -t' - 2 * s' - 2 = 5 * t := ⟨(-t' - 2 * s' - 2) / 5, by omega⟩
  have e1 : (2 * t' - s' - 1) / 5 = s := by omega
  have e2 : (-t' - 2 * s' - 2) / 5 = t := by omega
  rw [e1, e2]
  have hs' : s' = -s - 2 * t - 1 := by omega
  have ht' : t' = 2 * s - t := by omega
  rw [hs', ht'] at h
  push_cast at h
  have h5 : 5 * (m : ℤ) = 5 * (2 * s ^ 2 + s + 2 * t ^ 2 + t) := by linear_combination h
  omega

lemma sumP (m : ℕ) :
    ∑ z ∈ (SS (5 * m + 1)).filter (fun z : ℤ × ℤ => (2 * z.1 - z.2 - 1) % 5 = 0), FF z =
      ∑ w ∈ SS m, FF (phiP w) := by
  symm
  refine Finset.sum_nbij' phiP psiP ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_SS] at hw
    rw [Finset.mem_filter, mem_SS]
    refine ⟨eq_fwd m w.1 w.2 hw, ?_⟩
    show (2 * (2 * w.2 - w.1) - (-2 * w.1 - w.2 - 1) - 1) % 5 = 0
    omega
  · intro z hz
    rw [Finset.mem_filter, mem_SS] at hz
    rw [mem_SS]
    exact eq_bwd m z.1 z.2 hz.1 hz.2
  · intro w _
    apply Prod.ext
    · show (-(2 * w.2 - w.1) - 2 * (-2 * w.1 - w.2 - 1) - 2) / 5 = w.1
      omega
    · show (2 * (2 * w.2 - w.1) - (-2 * w.1 - w.2 - 1) - 1) / 5 = w.2
      omega
  · intro z hz
    rw [Finset.mem_filter] at hz
    have hP : (2 * z.1 - z.2 - 1) % 5 = 0 := hz.2
    apply Prod.ext
    · show 2 * ((2 * z.1 - z.2 - 1) / 5) - (-z.1 - 2 * z.2 - 2) / 5 = z.1
      omega
    · show -2 * ((-z.1 - 2 * z.2 - 2) / 5) - (2 * z.1 - z.2 - 1) / 5 - 1 = z.2
      omega
  · intro w _
    rfl

lemma sumQ (m : ℕ) :
    ∑ z ∈ (SS (5 * m + 1)).filter (fun z : ℤ × ℤ => (2 * z.2 - z.1 - 1) % 5 = 0), FF z =
      ∑ w ∈ SS m, FF (phiQ w) := by
  symm
  refine Finset.sum_nbij' phiQ psiQ ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_SS] at hw
    rw [Finset.mem_filter, mem_SS]
    refine ⟨eq_fwdQ m w.1 w.2 hw, ?_⟩
    show (2 * (2 * w.1 - w.2) - (-w.1 - 2 * w.2 - 1) - 1) % 5 = 0
    omega
  · intro z hz
    rw [Finset.mem_filter, mem_SS] at hz
    rw [mem_SS]
    exact eq_bwdQ m z.1 z.2 hz.1 hz.2
  · intro w _
    apply Prod.ext
    · show (2 * (2 * w.1 - w.2) - (-w.1 - 2 * w.2 - 1) - 1) / 5 = w.1
      omega
    · show (-(2 * w.1 - w.2) - 2 * (-w.1 - 2 * w.2 - 1) - 2) / 5 = w.2
      omega
  · intro z hz
    rw [Finset.mem_filter] at hz
    have hQ : (2 * z.2 - z.1 - 1) % 5 = 0 := hz.2
    apply Prod.ext
    · show -((2 * z.2 - z.1 - 1) / 5) - 2 * ((-z.2 - 2 * z.1 - 2) / 5) - 1 = z.1
      omega
    · show 2 * ((2 * z.2 - z.1 - 1) / 5) - (-z.2 - 2 * z.1 - 2) / 5 = z.2
      omega
  · intro w _
    rfl

lemma sum_split (S : Finset (ℤ × ℤ)) (F : ℤ × ℤ → ZMod 5) (P Q : ℤ × ℤ → Prop)
    [DecidablePred P] [DecidablePred Q]
    (h : ∀ z ∈ S, F z = (if P z then F z else 0) + (if Q z then F z else 0)) :
    ∑ z ∈ S, F z = ∑ z ∈ S.filter P, F z + ∑ z ∈ S.filter Q, F z := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h

lemma split_pt (m : ℕ) (z : ℤ × ℤ) (hz : z ∈ SS (5 * m + 1)) :
    FF z = (if (2 * z.1 - z.2 - 1) % 5 = 0 then FF z else 0) +
      (if (2 * z.2 - z.1 - 1) % 5 = 0 then FF z else 0) := by
  rw [mem_SS] at hz
  push_cast at hz
  have hpq : (2 * z.1 - z.2 - 1) * (2 * z.2 - z.1 - 1) = 5 * (z.1 * z.2 - m) := by
    linear_combination hz
  have hprime : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hor := hprime.dvd_or_dvd (Dvd.intro _ hpq.symm)
  by_cases h1 : (2 * z.1 - z.2 - 1) % 5 = 0
  · by_cases h2 : (2 * z.2 - z.1 - 1) % 5 = 0
    · have h4 : (5 : ℤ) ∣ 4 * z.1 + 1 := by omega
      have hd : (5 : ℤ) ∣ wt z.1 * wt z.2 :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_left h4 (sgn z.1)) (wt z.2)
      have hF : FF z = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd
      simp only [if_pos h1, if_pos h2, hF, add_zero]
    · simp only [if_pos h1, if_neg h2, add_zero]
  · have h2 : (2 * z.2 - z.1 - 1) % 5 = 0 := by
      rcases hor with h | h
      · exact absurd (Int.emod_eq_zero_of_dvd h) h1
      · exact Int.emod_eq_zero_of_dvd h
    simp only [if_neg h1, if_pos h2, zero_add]

lemma lattice (m : ℕ) : ∑ z ∈ SS (5 * m + 1), FF z = ∑ w ∈ SS m, FF w := by
  rw [sum_split (SS (5 * m + 1)) FF (fun z : ℤ × ℤ => (2 * z.1 - z.2 - 1) % 5 = 0)
    (fun z : ℤ × ℤ => (2 * z.2 - z.1 - 1) % 5 = 0) (fun z hz => split_pt m z hz),
    sumP, sumQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h := wt_pair w.1 w.2
  have h6 : (6 : ZMod 5) = 1 := by decide
  show ((wt (2 * w.2 - w.1) * wt (-2 * w.1 - w.2 - 1) : ℤ) : ZMod 5) +
      ((wt (-w.1 - 2 * w.2 - 1) * wt (2 * w.1 - w.2) : ℤ) : ZMod 5) =
        ((wt w.1 * wt w.2 : ℤ) : ZMod 5)
  rw [← Int.cast_add, h]
  push_cast
  rw [h6, one_mul]

lemma lemH : sec 1 ((red5 (PowerSeries.mk bb)) ^ 2) = (red5 (PowerSeries.mk bb)) ^ 2 := by
  ext m
  rw [coeff_sec, coeff_sq, coeff_sq, lattice]

/-! ### Assembly for the series `B` of the statement -/

lemma bb_dissect :
    (PowerSeries.mk bb : PowerSeries ℤ) =
      E5 (sec 0 (PowerSeries.mk bb)) + X * E5 (sec 1 (PowerSeries.mk bb)) +
        C (5 : ℤ) * (X ^ 3 * E5 (PowerSeries.mk fun k => bb (5 * k + 3) / 5)) := by
  have hs2 : sec 2 (PowerSeries.mk bb : PowerSeries ℤ) = 0 := by
    ext k
    simp only [coeff_sec, coeff_mk, map_zero]
    exact bb_zero_of _ (by omega)
  have hs4 : sec 4 (PowerSeries.mk bb : PowerSeries ℤ) = 0 := by
    ext k
    simp only [coeff_sec, coeff_mk, map_zero]
    exact bb_zero_of _ (by omega)
  have hs3 : sec 3 (PowerSeries.mk bb : PowerSeries ℤ) =
      C (5 : ℤ) * (PowerSeries.mk fun k => bb (5 * k + 3) / 5) := by
    ext k
    simp only [coeff_sec, coeff_mk, coeff_C_mul]
    have := bb_dvd k
    omega
  calc (PowerSeries.mk bb : PowerSeries ℤ)
      = X ^ 0 * E5 (sec 0 (PowerSeries.mk bb)) + X ^ 1 * E5 (sec 1 (PowerSeries.mk bb)) +
          X ^ 2 * E5 (sec 2 (PowerSeries.mk bb)) + X ^ 3 * E5 (sec 3 (PowerSeries.mk bb)) +
          X ^ 4 * E5 (sec 4 (PowerSeries.mk bb)) := dissect _
    _ = _ := by
        rw [hs2, hs3, hs4, map_zero, map_mul, expand_C]
        ring

lemma xi_mod5 :
    red5 (PowerSeries.mk fun k => bb (5 * k + 3) / 5) = -(red5 (PowerSeries.mk bb)) ^ 5 := by
  rw [frob5]
  ext k
  simp only [coeff_map, coeff_mk, map_neg, coeff_expand, eq_intCast]
  exact xi_cast k

lemma mainM : ∃ Rb : PowerSeries ℤ,
    sec 4 ((PowerSeries.mk bb : PowerSeries ℤ) ^ 8) =
      C (5 : ℤ) * (PowerSeries.mk bb) ^ 8 + C (25 : ℤ) * Rb := by
  refine mainM_alg (PowerSeries.mk bb) (sec 0 (PowerSeries.mk bb)) (sec 1 (PowerSeries.mk bb))
    (PowerSeries.mk fun k => bb (5 * k + 3) / 5) bb_dissect ?_ xi_mod5
  exact prod_of_sec1 _ _ _ (red5_dissect _ _ _ _ bb_dissect) lemH

theorem mod25 (a : ℕ → ℤ) (hAB : (PowerSeries.mk a) ^ 3 * PowerSeries.mk bb = 1) :
    ∀ n : ℕ, (25 : ℤ) ∣ a (25 * n + 24) := by
  intro n
  have h := descent (PowerSeries.mk a) (PowerSeries.mk bb) hAB mainM n
  rwa [coeff_mk] at h

end A202438

namespace OMA.P_oeis_a202438

-- 1. Frobenius in PowerSeries (ZMod 7): coeff m (F ^ 7) = 0 whenever ¬(7 ∣ m)
private lemma add_pow_seven_zmod7 (f g : PowerSeries (ZMod 7)) :
    (f + g) ^ 7 = f ^ 7 + g ^ 7 := by
  have h1 : (f + g) ^ 7 = f ^ 7 + g ^ 7 +
      7 * (f ^ 6 * g + 3 * f ^ 5 * g ^ 2 + 5 * f ^ 4 * g ^ 3 +
           5 * f ^ 3 * g ^ 4 + 3 * f ^ 2 * g ^ 5 + f * g ^ 6) := by ring
  have h7z : (7 : ZMod 7) = 0 := by decide
  have h7 : (7 : PowerSeries (ZMod 7)) = 0 := by
    rw [show (7 : PowerSeries (ZMod 7)) = PowerSeries.C (7 : ZMod 7) from (map_ofNat _ 7).symm,
      h7z, map_zero]
  rw [h1, h7, zero_mul, add_zero]

private lemma coeff_pow_seven_eq_zero (F : PowerSeries (ZMod 7)) (m : ℕ) (hm : ¬(7 ∣ m)) :
    coeff m (F ^ 7) = 0 := by
  have hpoly : ∀ P : Polynomial (ZMod 7), coeff m ((P : PowerSeries (ZMod 7)) ^ 7) = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [Polynomial.coe_add, add_pow_seven_zmod7, map_add, ihp, ihq, add_zero]
    | monomial k c =>
      rw [Polynomial.coe_monomial, monomial_pow, coeff_monomial]
      have hne : m ≠ 7 * k := by intro h; apply hm; exact ⟨k, h⟩
      simp [hne]
  let P : Polynomial (ZMod 7) := ∑ k ∈ Finset.range (m + 1), Polynomial.monomial k (coeff k F)
  have hagree : ∀ r ≤ m, coeff r F = coeff r (P : PowerSeries (ZMod 7)) := by
    intro r hr
    rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range,
      show r < m + 1 by omega, ↓reduceIte]
  have hpow_agree : ∀ t : ℕ, ∀ r ≤ m,
      coeff r (F ^ t) = coeff r ((P : PowerSeries (ZMod 7)) ^ t) := by
    intro t
    induction t with
    | zero => intro r _; simp
    | succ t iht =>
      intro r hr
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (f := fun i j => coeff i (F ^ t) * coeff j F),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (f := fun i j => coeff i ((P : PowerSeries (ZMod 7)) ^ t) *
            coeff j (P : PowerSeries (ZMod 7)))]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [iht k (by omega), hagree (r - k) (by omega)]
  rw [hpow_agree 7 m le_rfl, hpoly P]

-- 2. Triangular numbers mod 7: if n*(n+1)/2 % 7 ∉ {0, 1, 3}, then 7 ∣ (2*n + 1)!
private lemma tri_mod7_dvd (n : ℕ) (h0 : (n * (n + 1) / 2) % 7 ≠ 0)
    (h1 : (n * (n + 1) / 2) % 7 ≠ 1) (h3 : (n * (n + 1) / 2) % 7 ≠ 3) :
    (7 : ℤ) ∣ (2 * (n : ℤ) + 1) := by
  set t := n * (n + 1) / 2
  have hev : 2 * t = n * (n + 1) := by
    have h2 : 2 ∣ n * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r + 1), by ring⟩
      · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
    exact Nat.mul_div_cancel' h2
  obtain ⟨q, hq⟩ : ∃ q, n = 7 * q ∨ n = 7 * q + 1 ∨ n = 7 * q + 2 ∨ n = 7 * q + 3 ∨
      n = 7 * q + 4 ∨ n = 7 * q + 5 ∨ n = 7 * q + 6 := ⟨n / 7, by omega⟩
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; apply h0
    have : 2 * t = 7 * (q * (7 * q + 1)) := by rw [hev]; ring
    omega
  · exfalso; apply h1
    have : 2 * t = 7 * (7 * q ^ 2 + 3 * q) + 2 := by rw [hev]; ring
    omega
  · exfalso; apply h3
    have : 2 * t = 7 * (7 * q ^ 2 + 5 * q) + 6 := by rw [hev]; ring
    omega
  · refine ⟨2 * (q : ℤ) + 1, by push_cast; ring⟩
  · exfalso; apply h3
    have : 2 * t = 7 * (7 * q ^ 2 + 9 * q + 2) + 6 := by rw [hev]; ring
    omega
  · exfalso; apply h1
    have : 2 * t = 7 * (7 * q ^ 2 + 11 * q + 4) + 2 := by rw [hev]; ring
    omega
  · exfalso; apply h0
    have : 2 * t = 7 * ((7 * q + 6) * (q + 1)) := by rw [hev]; ring
    omega

theorem mod7 :
    ∀ a : ℕ → ℤ,
      (let A : PowerSeries ℤ := mk a
       let B : PowerSeries ℤ :=
         mk (fun m =>
           ∑ n ∈ Finset.range (m + 1),
             if n * (n + 1) / 2 = m then
               (9 : ℤ) ^ n * (2 * (n : ℤ) + 1) * (-1 : ℤ) ^ m
             else 0)
       A ^ 3 * B = 1) →
      ∀ n : ℕ, (7 : ℤ) ∣ a (7 * n + 5) := by
  intro a hAB n
  let b : ℕ → ℤ := fun m =>
    ∑ k ∈ Finset.range (m + 1),
      if k * (k + 1) / 2 = m then (9 : ℤ) ^ k * (2 * (k : ℤ) + 1) * (-1 : ℤ) ^ m else 0
  let A7 : PowerSeries (ZMod 7) := map (Int.castRingHom (ZMod 7)) (mk a)
  let B7 : PowerSeries (ZMod 7) := map (Int.castRingHom (ZMod 7)) (mk b)
  have hA7B7 : A7 ^ 3 * B7 = 1 := by
    have hmap := congr_arg (map (Int.castRingHom (ZMod 7))) hAB
    simpa [A7, B7, b] using hmap
  -- Key identity: A7 = B7 ^ 2 * A7 ^ 7
  have hkey : A7 = B7 ^ 2 * A7 ^ 7 := by
    calc A7 = A7 * (A7 ^ 3 * B7) ^ 2 := by rw [hA7B7, one_pow, mul_one]
      _ = B7 ^ 2 * A7 ^ 7 := by ring
  -- B7 has zero coeff when m % 7 ∉ {0, 1, 3}
  have hB7_zero : ∀ m : ℕ, m % 7 ≠ 0 → m % 7 ≠ 1 → m % 7 ≠ 3 → coeff m B7 = 0 := by
    intro m hm0 hm1 hm3
    simp only [B7, coeff_map, coeff_mk, eq_intCast]
    have hdvd : (7 : ℤ) ∣ b m := by
      refine Finset.dvd_sum fun k _ => ?_
      split_ifs with hk
      · subst hk
        have hd := tri_mod7_dvd k hm0 hm1 hm3
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
      · exact dvd_zero _
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hdvd
  -- B7 ^ 2 has zero coeff when m % 7 = 5!
  have hB7sq_zero : ∀ m : ℕ, m % 7 = 5 → coeff m (B7 ^ 2) = 0 := by
    intro m hm5
    rw [pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun i j => coeff i B7 * coeff j B7)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi_ok : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 3
    · have hj_bad : (m - i) % 7 ≠ 0 ∧ (m - i) % 7 ≠ 1 ∧ (m - i) % 7 ≠ 3 := by omega
      rw [hB7_zero (m - i) hj_bad.1 hj_bad.2.1 hj_bad.2.2, mul_zero]
    · push Not at hi_ok
      rw [hB7_zero i hi_ok.1 hi_ok.2.1 hi_ok.2.2, zero_mul]
  -- Evaluate coeff (7 * n + 5) A7 = coeff (7 * n + 5) (B7^2 * A7^7) = 0!
  have hzero : coeff (7 * n + 5) A7 = 0 := by
    rw [hkey, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun i j => coeff i (B7 ^ 2) * coeff j (A7 ^ 7))]
    refine Finset.sum_eq_zero fun i hi => ?_
    have him : i ≤ 7 * n + 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hj : 7 ∣ (7 * n + 5 - i)
    · have hi5 : i % 7 = 5 := by obtain ⟨q, hq⟩ := hj; omega
      rw [hB7sq_zero i hi5, zero_mul]
    · rw [coeff_pow_seven_eq_zero A7 (7 * n + 5 - i) hj, mul_zero]
  simp only [A7, coeff_map, coeff_mk, eq_intCast] at hzero
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hzero

end OMA.P_oeis_a202438

theorem OMA.solution : type_of% @OMA.S_oeis_a202438.main := by
  intro a hAB
  exact ⟨A202438.mod25 a hAB, OMA.P_oeis_a202438.mod7 a hAB⟩
