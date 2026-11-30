import OMAStatements.S_oeis_a221078
import Mathlib

/-!
Disproof of the printed claim (pure periodicity for every prime `p`) at `p = 2`.

Let `T = tan(x)` as a formal power series. From `T' = 1 + T^2` we get `(T^(m+1))' = (m+1) (T^m + T^(m+2))`, hence
the integers `t n m = n! [x^n] T^m` satisfy `t (n+1) (m+1) = (m+1) (t n m + t n (m+2))`.
So `a(n) = sum_m m^n t n m`, `a(1) = 1`, and `t n m` is even for all `n >= 2`: `a(n)` is even for `n >= 2`.
A period `T >= 1` modulo `2` would give `a(1 + T) == a(1) = 1 (mod 2)`, a contradiction.
-/

open OMA.S_oeis_a221078
open PowerSeries

namespace A221078Disproof

lemma amap (x : ℚ) : algebraMap ℚ ℚ x = x := by simp

lemma deriv_sin : derivative ℚ (PowerSeries.sin ℚ) = PowerSeries.cos ℚ := by
  ext n
  rw [coeff_derivative]
  simp only [PowerSeries.sin, PowerSeries.cos, coeff_mk]
  rcases Nat.even_or_odd n with he | ho
  · have h1 : ¬ Even (n + 1) := by simp [Nat.even_add_one, he]
    rw [if_neg h1, if_pos he]
    have e1 : (n + 1) / 2 = n / 2 := by
      obtain ⟨k, hk⟩ := he
      omega
    rw [e1, Nat.factorial_succ]
    simp only [amap]
    push_cast
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  · have h2 : ¬ Even n := Nat.not_even_iff_odd.mpr ho
    have h1 : Even (n + 1) := by simp [Nat.even_add_one, h2]
    rw [if_pos h1, if_neg h2, zero_mul]

lemma deriv_cos : derivative ℚ (PowerSeries.cos ℚ) = -PowerSeries.sin ℚ := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [PowerSeries.sin, PowerSeries.cos, coeff_mk]
  rcases Nat.even_or_odd n with he | ho
  · have h1 : ¬ Even (n + 1) := by simp [Nat.even_add_one, he]
    rw [if_neg h1, if_pos he, zero_mul, neg_zero]
  · have h2 : ¬ Even n := Nat.not_even_iff_odd.mpr ho
    have h1 : Even (n + 1) := by simp [Nat.even_add_one, h2]
    rw [if_pos h1, if_neg h2]
    have e1 : (n + 1) / 2 = n / 2 + 1 := by
      obtain ⟨k, hk⟩ := ho
      omega
    rw [e1, Nat.factorial_succ]
    simp only [amap]
    push_cast
    rw [pow_succ, ← neg_div, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    ring

lemma sin_const : constantCoeff (PowerSeries.sin ℚ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [PowerSeries.sin]

lemma cos_const : constantCoeff (PowerSeries.cos ℚ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [PowerSeries.cos]

lemma tan_const : constantCoeff tanSeries = 0 := by
  unfold tanSeries
  rw [map_mul, sin_const, zero_mul]

lemma deriv_tan : derivative ℚ tanSeries = 1 + tanSeries ^ 2 := by
  have hc : (PowerSeries.cos ℚ)⁻¹ * PowerSeries.cos ℚ = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [cos_const]; exact one_ne_zero)
  unfold tanSeries
  rw [Derivation.leibniz, derivative_inv', deriv_sin, deriv_cos]
  simp only [smul_eq_mul]
  linear_combination hc

lemma deriv_tan_pow (m : ℕ) :
    derivative ℚ (tanSeries ^ (m + 1)) =
      C ((m : ℚ) + 1) * (tanSeries ^ m + tanSeries ^ (m + 2)) := by
  have hC : ((m + 1 : ℕ) : PowerSeries ℚ) = C ((m : ℚ) + 1) := by simp
  rw [derivative_pow, deriv_tan, Nat.add_sub_cancel, hC]
  ring

lemma step (n m : ℕ) :
    ((n + 1).factorial : ℚ) * coeff (n + 1) (tanSeries ^ (m + 1)) =
      ((m : ℚ) + 1) * ((n.factorial : ℚ) * coeff n (tanSeries ^ m) +
        (n.factorial : ℚ) * coeff n (tanSeries ^ (m + 2))) := by
  have h : coeff n (derivative ℚ (tanSeries ^ (m + 1))) =
      coeff n (C ((m : ℚ) + 1) * (tanSeries ^ m + tanSeries ^ (m + 2))) := by
    rw [deriv_tan_pow]
  rw [coeff_derivative, coeff_C_mul, map_add] at h
  rw [Nat.factorial_succ]
  push_cast
  linear_combination (n.factorial : ℚ) * h

/-- `t n m = n! * [x^n] tan(x)^m`. -/
def t : ℕ → ℕ → ℤ
  | 0, m => if m = 0 then 1 else 0
  | _ + 1, 0 => 0
  | n + 1, m + 1 => ((m : ℤ) + 1) * (t n m + t n (m + 2))

lemma t_succ (n m : ℕ) : t (n + 1) (m + 1) = ((m : ℤ) + 1) * (t n m + t n (m + 2)) := by
  simp [t]

lemma t_succ_zero (n : ℕ) : t (n + 1) 0 = 0 := by
  simp [t]

lemma t_zero (m : ℕ) : t 0 m = if m = 0 then 1 else 0 := by
  simp [t]

lemma bridge : ∀ n m : ℕ, (n.factorial : ℚ) * coeff n (tanSeries ^ m) = (t n m : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro m
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, tan_const, t_zero]
    cases m with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    intro m
    cases m with
    | zero =>
      rw [t_succ_zero, pow_zero, coeff_one, if_neg (Nat.succ_ne_zero n)]
      simp
    | succ k =>
      rw [step, ih k, ih (k + 2), t_succ]
      push_cast
      ring

lemma t_one (m : ℕ) : t 1 m = if m = 1 then 1 else 0 := by
  rcases m with _ | _ | m
  · simp [t]
  · simp [t]
  · rw [t_succ, t_zero, t_zero, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

lemma t_two (m : ℕ) : (2 : ℤ) ∣ t 2 m := by
  cases m with
  | zero => simp [t]
  | succ k =>
    rw [t_succ, t_one, t_one]
    by_cases hk : k = 1
    · subst hk
      norm_num
    · rw [if_neg hk, if_neg (by omega)]
      simp

lemma t_even : ∀ n : ℕ, 2 ≤ n → ∀ m : ℕ, (2 : ℤ) ∣ t n m := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact t_two
  | succ n hn ih =>
    intro m
    cases m with
    | zero => simp [t]
    | succ k =>
      rw [t_succ]
      exact Dvd.dvd.mul_left (dvd_add (ih k) (ih (k + 2))) _

/-- The integer sequence A221078. -/
def seq (n : ℕ) : ℤ := ∑ m ∈ Finset.range (n + 1), (m : ℤ) ^ n * t n m

lemma isA : IsA221078 seq := by
  intro n
  unfold seq egfCoeff
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_pow, coeff_rescale, ← bridge n m]
  ring

lemma seq_one : seq 1 = 1 := by
  unfold seq
  simp [t_one]

lemma seq_even (n : ℕ) (hn : 2 ≤ n) : (2 : ℤ) ∣ seq n := by
  unfold seq
  exact Finset.dvd_sum fun m _ => Dvd.dvd.mul_left (t_even n hn m) _

end A221078Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221078.main) := by
  intro h
  obtain ⟨⟨T, hT0, hT⟩, -, -⟩ := h A221078Disproof.seq A221078Disproof.isA 2 Nat.prime_two
  have h1 := hT 1 le_rfl
  have h2 := h1.dvd
  rw [A221078Disproof.seq_one] at h2
  obtain ⟨k, hk⟩ := A221078Disproof.seq_even (1 + T) (by omega)
  obtain ⟨j, hj⟩ := h2
  push_cast at hj
  omega
