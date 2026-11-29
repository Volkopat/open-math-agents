import OMAStatements.S_oeis_a389474
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a389474

open OMA.S_oeis_a389474

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) {d n : ℕ} (h : n < d) :
    PowerSeries.coeff n (g ^ d) = 0 := by
  have hgX : g = PowerSeries.X * PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) g) := by
    ext k
    cases k with
    | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hg0]
    | succ m =>
      rw [← pow_one (PowerSeries.X : PowerSeries R), PowerSeries.coeff_X_pow_mul',
          if_pos (by omega), Nat.add_sub_cancel, PowerSeries.coeff_mk]
  rw [hgX, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

private lemma coeff_subst_eq_sum {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) (F : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst g F) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d F * PowerSeries.coeff n (g ^ d) := by
  have hg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0
  rw [PowerSeries.coeff_subst' hg]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro d hd
  simp only [Function.mem_support, ne_eq] at hd
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hlt
  apply hd
  rw [coeff_pow_eq_zero_of_lt hg0 (by omega), mul_zero]

private lemma dvd_coeff_pow_of_lt (g : PowerSeries ℤ) (m : ℕ)
    (hg0 : PowerSeries.constantCoeff g = 0)
    (hdiv : ∀ j < m, (3 : ℤ) ∣ PowerSeries.coeff j g) :
    ∀ d : ℕ, 2 ≤ d → (3 : ℤ) ∣ PowerSeries.coeff m (g ^ d) := by
  intro d hd
  have hstep : ∀ (u v : PowerSeries ℤ),
      PowerSeries.constantCoeff u = 0 → PowerSeries.constantCoeff v = 0 →
      (∀ j < m, (3 : ℤ) ∣ PowerSeries.coeff j u) →
      (3 : ℤ) ∣ PowerSeries.coeff m (u * v) := by
    intro u v hu0 hv0 hu
    rw [PowerSeries.coeff_mul]
    refine Finset.dvd_sum fun p hp => ?_
    have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hv0, mul_zero]; exact dvd_zero 3
    · exact dvd_mul_of_dvd_left (hu p.1 (by omega)) _
  rcases d with _ | _ | k
  · omega
  · omega
  · rw [pow_succ, pow_succ, mul_comm (g ^ k * g) g]
    have h0 : PowerSeries.constantCoeff (g ^ k * g) = 0 := by
      simp [map_mul, hg0]
    exact hstep g (g ^ k * g) hg0 h0 hdiv

private lemma coeff_two_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (2 * f) = 2 * PowerSeries.coeff n f := by
  rw [show (2 : PowerSeries ℤ) * f = PowerSeries.C 2 * f by simp, PowerSeries.coeff_C_mul]

private lemma coeff_three_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (3 * f) = 3 * PowerSeries.coeff n f := by
  rw [show (3 : PowerSeries ℤ) * f = PowerSeries.C 3 * f by simp, PowerSeries.coeff_C_mul]

theorem solution : type_of% @OMA.S_oeis_a389474.main := by
  intro A hA0 hA1 hEq
  set g : PowerSeries ℤ := PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + 2 * A ^ 2
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    simp [g, map_add, map_mul, map_pow, hA0]
  -- Step 1: Prove 3 ∣ coeff m g for all m by strong induction
  have h3g : ∀ m : ℕ, (3 : ℤ) ∣ PowerSeries.coeff m g := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0]; exact dvd_zero 3
      | succ k =>
        have hm := congrArg (PowerSeries.coeff (k + 1)) hEq
        rw [coeff_subst_eq_sum hg0 A (k + 1), coeff_three_mul] at hm
        rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hm
        simp only [PowerSeries.coeff_zero_eq_constantCoeff, hA0, zero_mul, add_zero,
                   hA1, one_mul] at hm
        have htail : (3 : ℤ) ∣ ∑ x ∈ Finset.range k,
            PowerSeries.coeff (x + 2) A * PowerSeries.coeff (k + 1) (g ^ (x + 2)) := by
          refine Finset.dvd_sum fun x _ => ?_
          exact dvd_mul_of_dvd_right (dvd_coeff_pow_of_lt g (k + 1) hg0 ih (x + 2) (by omega)) _
        rcases htail with ⟨q, hq⟩
        rw [hq, show (0 : ℕ) + 1 = 1 by rfl, pow_one] at hm
        exact ⟨PowerSeries.coeff (k + 1) (A ^ 2) - q, by linarith⟩
  -- Step 2: Therefore 3 ∣ coeff m (A^2 - (X^2 + 2*X^3)), so write A^2 = X^2 + 2*X^3 + 3*C
  have h3C : ∀ m : ℕ, (3 : ℤ) ∣ PowerSeries.coeff m (A ^ 2 - (PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3)) := by
    intro m
    have h := h3g m
    have hlin : PowerSeries.coeff m g =
        PowerSeries.coeff m (PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) +
        2 * PowerSeries.coeff m (A ^ 2) := by
      simp [g, map_add, coeff_two_mul]
    rw [hlin] at h
    rcases h with ⟨q, hq⟩
    rw [map_sub]
    refine ⟨PowerSeries.coeff m (A ^ 2) - q, ?_⟩
    linarith
  let C : PowerSeries ℤ := PowerSeries.mk (fun m =>
    PowerSeries.coeff m (A ^ 2 - (PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3)) / 3)
  have hA2 : A ^ 2 = PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + 3 * C := by
    ext m
    rw [map_add, coeff_three_mul, PowerSeries.coeff_mk,
        Int.mul_ediv_cancel' (h3C m), map_sub]
    ring
  -- Step 3: Now g = 3 * h where h = X^2 + 2*X^3 + 2*C, plug into A(3*h) = 3*A^2 to get 3 ∣ C!
  let h : PowerSeries ℤ := PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 + 2 * C
  have hg3h : g = 3 * h := by
    dsimp only [g, h]
    rw [hA2]; ring
  have hC_div3 : ∀ n : ℕ, (3 : ℤ) ∣ PowerSeries.coeff n C := by
    intro n
    have hn := congrArg (PowerSeries.coeff n) hEq
    rw [coeff_subst_eq_sum hg0 A n] at hn
    cases n with
    | zero =>
      have h0 : PowerSeries.coeff 0 (A ^ 2) = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hA0, zero_pow (by omega)]
      have hC0 : PowerSeries.coeff 0 C = 0 := by
        simp [C, PowerSeries.coeff_mk, map_sub, h0, PowerSeries.coeff_zero_eq_constantCoeff]
      rw [hC0]; exact dvd_zero 3
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hn
      simp only [PowerSeries.coeff_zero_eq_constantCoeff, hA0, zero_mul, add_zero,
                 hA1, one_mul] at hn
      -- Every term with d = x + 2 ≥ 2 has g^d = 3^d * h^d, divisible by 9!
      have htail9 : (9 : ℤ) ∣ ∑ x ∈ Finset.range m,
          PowerSeries.coeff (x + 2) A * PowerSeries.coeff (m + 1) (g ^ (x + 2)) := by
        refine Finset.dvd_sum fun x _ => ?_
        rw [hg3h, mul_pow, show (3 : PowerSeries ℤ) ^ (x + 2) * h ^ (x + 2) =
            PowerSeries.C ((3 : ℤ) ^ (x + 2)) * h ^ (x + 2) by simp, PowerSeries.coeff_C_mul]
        have h9 : (9 : ℤ) ∣ (3 : ℤ) ^ (x + 2) := by
          rw [pow_add]; exact ⟨(3 : ℤ) ^ x, by ring⟩
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h9 _) _
      rcases htail9 with ⟨q, hq⟩
      rw [hq, hg3h, show (0 : ℕ) + 1 = 1 by rfl, pow_one, coeff_three_mul, coeff_three_mul] at hn
      have hA2_m := congrArg (PowerSeries.coeff (m + 1)) hA2
      have hh_m : PowerSeries.coeff (m + 1) h =
          PowerSeries.coeff (m + 1) (PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) +
          2 * PowerSeries.coeff (m + 1) C := by
        simp [h, map_add, coeff_two_mul]
      rw [map_add, coeff_three_mul] at hA2_m
      rw [hh_m, hA2_m] at hn
      -- hn : 9 * q + 3 * (P + 2 * C) = 3 * (P + 3 * C) => 3 * C = 9 * q => C = 3 * q!
      exact ⟨q, by linarith⟩
  -- Step 4: For n > 3, coeff n (X^2 + 2*X^3) = 0, so coeff n (A^2) = 3 * coeff n C is divisible by 9!
  intro n hn
  have h1 := congrArg (PowerSeries.coeff n) hA2
  rw [map_add, map_add, PowerSeries.coeff_X_pow, if_neg (by omega), zero_add,
      coeff_two_mul, PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero,
      zero_add, coeff_three_mul] at h1
  rcases hC_div3 n with ⟨q, hq⟩
  exact ⟨q, by linarith⟩

end OMA.P_oeis_a389474

theorem OMA.solution : type_of% @OMA.S_oeis_a389474.main := OMA.P_oeis_a389474.solution
