import OMAStatements.S_oeis_a245322
import Mathlib

/-!
Proof of the lemma: existence of the integer sequence, the parity pattern, and pure periodicity modulo 2.

Let `S = sin(x)`, `K = cos(x)` as formal power series. From `S' = K`, `K' = -S`, `S^2 + K^2 = 1`:
`(S^(m+1))' = (m+1) S^m K` and `(S^(m+1) K)' = (m+1) S^m - (m+2) S^(m+2)`.
So the integers `P n m = n! [x^n] S^m` and `Q n m = n! [x^n] S^m K` satisfy
`P (n+1) (m+1) = (m+1) Q n m`, `Q (n+1) 0 = -P n 1`, `Q (n+1) (m+1) = (m+1) P n m - (m+2) P n (m+2)`.
Hence `a(n) = sum_m m^n P n m` is an integer, `P n m` is even for `m >= 2`, and `P n 1 == n (mod 2)`,
which gives `a(n) == n (mod 2)` for `n >= 1`.
-/

open OMA.S_oeis_a245322
open PowerSeries

namespace A245322Parity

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

lemma sin_sq_add_cos_sq :
    PowerSeries.sin ℚ * PowerSeries.sin ℚ + PowerSeries.cos ℚ * PowerSeries.cos ℚ = 1 := by
  apply PowerSeries.derivative.ext
  · rw [map_add, Derivation.leibniz, Derivation.leibniz, deriv_sin, deriv_cos,
      Derivation.map_one_eq_zero]
    simp only [smul_eq_mul]
    ring
  · rw [map_add, map_mul, map_mul, sin_const, cos_const, map_one]
    norm_num

lemma step (n : ℕ) (F : PowerSeries ℚ) :
    ((n + 1).factorial : ℚ) * coeff (n + 1) F = (n.factorial : ℚ) * coeff n (derivative ℚ F) := by
  rw [coeff_derivative, Nat.factorial_succ]
  push_cast
  ring

lemma coeff_natCast_mul (k n : ℕ) (F : PowerSeries ℚ) :
    coeff n ((k : PowerSeries ℚ) * F) = (k : ℚ) * coeff n F := by
  rw [← map_natCast (C (R := ℚ)) k, coeff_C_mul]

lemma d_sin_pow (m : ℕ) :
    derivative ℚ (PowerSeries.sin ℚ ^ (m + 1)) =
      ((m + 1 : ℕ) : PowerSeries ℚ) * (PowerSeries.sin ℚ ^ m * PowerSeries.cos ℚ) := by
  rw [derivative_pow, deriv_sin, Nat.add_sub_cancel]
  ring

lemma d_sin_pow_cos (m : ℕ) :
    derivative ℚ (PowerSeries.sin ℚ ^ (m + 1) * PowerSeries.cos ℚ) =
      ((m + 1 : ℕ) : PowerSeries ℚ) * PowerSeries.sin ℚ ^ m -
        ((m + 2 : ℕ) : PowerSeries ℚ) * PowerSeries.sin ℚ ^ (m + 2) := by
  rw [Derivation.leibniz, deriv_cos, d_sin_pow]
  simp only [smul_eq_mul]
  push_cast
  linear_combination (((m : PowerSeries ℚ) + 1) * PowerSeries.sin ℚ ^ m) * sin_sq_add_cos_sq

/-- `(PQ n).1 m = n! [x^n] sin^m`, `(PQ n).2 m = n! [x^n] sin^m cos`. -/
def PQ : ℕ → (ℕ → ℤ) × (ℕ → ℤ)
  | 0 => (fun m => if m = 0 then 1 else 0, fun m => if m = 0 then 1 else 0)
  | n + 1 =>
    (fun m => match m with
      | 0 => 0
      | k + 1 => ((k : ℤ) + 1) * (PQ n).2 k,
     fun m => match m with
      | 0 => -(PQ n).1 1
      | k + 1 => ((k : ℤ) + 1) * (PQ n).1 k - ((k : ℤ) + 2) * (PQ n).1 (k + 2))

lemma P_zero (m : ℕ) : (PQ 0).1 m = if m = 0 then 1 else 0 := rfl

lemma Q_zero (m : ℕ) : (PQ 0).2 m = if m = 0 then 1 else 0 := rfl

lemma P_succ_zero (n : ℕ) : (PQ (n + 1)).1 0 = 0 := rfl

lemma P_succ (n k : ℕ) : (PQ (n + 1)).1 (k + 1) = ((k : ℤ) + 1) * (PQ n).2 k := rfl

lemma Q_succ_zero (n : ℕ) : (PQ (n + 1)).2 0 = -(PQ n).1 1 := rfl

lemma Q_succ (n k : ℕ) :
    (PQ (n + 1)).2 (k + 1) = ((k : ℤ) + 1) * (PQ n).1 k - ((k : ℤ) + 2) * (PQ n).1 (k + 2) := rfl

lemma bridge : ∀ n m : ℕ,
    (n.factorial : ℚ) * coeff n (PowerSeries.sin ℚ ^ m) = ((PQ n).1 m : ℚ) ∧
    (n.factorial : ℚ) * coeff n (PowerSeries.sin ℚ ^ m * PowerSeries.cos ℚ) = ((PQ n).2 m : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro m
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow,
      sin_const, cos_const, P_zero, Q_zero]
    cases m with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    intro m
    cases m with
    | zero =>
      constructor
      · rw [P_succ_zero, pow_zero, coeff_one, if_neg (Nat.succ_ne_zero n)]
        simp
      · rw [step, pow_zero, one_mul, deriv_cos, map_neg, Q_succ_zero]
        have h := (ih 1).1
        rw [pow_one] at h
        push_cast
        linear_combination -h
    | succ k =>
      constructor
      · rw [step, d_sin_pow, coeff_natCast_mul, P_succ]
        have h := (ih k).2
        push_cast
        rw [← h]
        ring
      · rw [step, d_sin_pow_cos, map_sub, coeff_natCast_mul, coeff_natCast_mul, Q_succ]
        have h1 := (ih k).1
        have h2 := (ih (k + 2)).1
        push_cast
        rw [← h1, ← h2]
        ring

/-- The integer sequence A245322. -/
def seq (n : ℕ) : ℤ := ∑ m ∈ Finset.range (n + 1), (m : ℤ) ^ n * (PQ n).1 m

lemma isA : IsA245322 seq := by
  intro n
  unfold seq egfCoeff
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← map_pow, coeff_rescale, ← (bridge n m).1]
  ring

lemma eq_seq (a : ℕ → ℤ) (ha : IsA245322 a) (n : ℕ) : a n = seq n := by
  have h1 := ha n
  have h2 := isA n
  have h3 : (a n : ℚ) = (seq n : ℚ) := by rw [h1, h2]
  exact_mod_cast h3

lemma inv2 : ∀ n m : ℕ, 2 ≤ m → (2 : ℤ) ∣ (PQ n).1 m ∧ (2 : ℤ) ∣ (PQ n).2 m := by
  intro n
  induction n with
  | zero =>
    intro m hm
    rw [P_zero, Q_zero, if_neg (by omega)]
    exact ⟨dvd_zero _, dvd_zero _⟩
  | succ n ih =>
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [P_succ, Q_succ]
    by_cases hk : k = 1
    · subst hk
      exact ⟨Dvd.dvd.mul_right (by norm_num) _,
        dvd_sub (Dvd.dvd.mul_right (by norm_num) _)
          (Dvd.dvd.mul_left (ih (1 + 2) (by omega)).1 _)⟩
    · have hk2 : 2 ≤ k := by omega
      exact ⟨Dvd.dvd.mul_left (ih k hk2).2 _,
        dvd_sub (Dvd.dvd.mul_left (ih k hk2).1 _)
          (Dvd.dvd.mul_left (ih (k + 2) (by omega)).1 _)⟩

lemma inv1 : ∀ n : ℕ,
    (PQ n).1 1 % 2 = (n : ℤ) % 2 ∧ (PQ n).2 0 % 2 = ((n : ℤ) + 1) % 2 := by
  intro n
  induction n with
  | zero =>
    rw [P_zero, Q_zero]
    simp
  | succ n ih =>
    rw [P_succ, Q_succ_zero]
    push_cast
    omega

lemma seq_mod (n : ℕ) (hn : 1 ≤ n) : seq n % 2 = (n : ℤ) % 2 := by
  have h := Finset.add_sum_erase (Finset.range (n + 1)) (fun m => (m : ℤ) ^ n * (PQ n).1 m)
    (Finset.mem_range.mpr (show 1 < n + 1 by omega))
  have hd : (2 : ℤ) ∣ ∑ m ∈ (Finset.range (n + 1)).erase 1, (m : ℤ) ^ n * (PQ n).1 m := by
    refine Finset.dvd_sum fun m hm => ?_
    rw [Finset.mem_erase] at hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [Nat.cast_zero, zero_pow (by omega), zero_mul]
      exact dvd_zero _
    · exact Dvd.dvd.mul_left (inv2 n m (by omega)).1 _
  have h1 := (inv1 n).1
  obtain ⟨c, hc⟩ := hd
  simp only [Nat.cast_one, one_pow, one_mul] at h
  unfold seq
  omega

end A245322Parity

theorem OMA.solution : type_of% @OMA.S_oeis_a245322.main := by
  refine ⟨⟨A245322Parity.seq, A245322Parity.isA⟩, ?_⟩
  intro a ha
  have hseq : ∀ n, a n = A245322Parity.seq n := A245322Parity.eq_seq a ha
  refine ⟨?_, ?_, 2, ?_⟩
  · simp only [hseq]
    decide
  · intro n hn
    have h1 := A245322Parity.seq_mod (2 * n) (by omega)
    have h2 := A245322Parity.seq_mod (2 * n - 1) (by omega)
    rw [hseq, hseq, Int.even_iff, Int.odd_iff]
    constructor <;> omega
  · unfold IsPeriodMod
    refine ⟨by norm_num, ?_⟩
    intro n hn
    have h1 := A245322Parity.seq_mod (n + 2) (by omega)
    have h2 := A245322Parity.seq_mod n hn
    rw [hseq, hseq]
    show A245322Parity.seq (n + 2) % ((2 : ℕ) : ℤ) = A245322Parity.seq n % ((2 : ℕ) : ℤ)
    push_cast at h1 ⊢
    omega
