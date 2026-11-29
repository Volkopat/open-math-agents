import OMAStatements.S_oeis_a007549
import Mathlib

namespace OMA.P_oeis_a007549

open OMA.S_oeis_a007549

private lemma constantCoeff_expSeries : PowerSeries.constantCoeff expSeries = 1 := by
  simp [expSeries]

private lemma deriv_expSeries : PowerSeries.derivative ℚ expSeries = expSeries := by
  ext k
  rw [PowerSeries.coeff_derivative]
  simp only [expSeries, PowerSeries.coeff_mk, Nat.factorial_succ]
  have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- The bivariate polynomial sequence `P k ∈ ℚ[Y, E]` capturing `D^k (exp(y))`
where `Y = MvPolynomial.X 0` and `E = MvPolynomial.X 1`. -/
private noncomputable def balaPoly : ℕ → MvPolynomial (Fin 2) ℚ
  | 0 => MvPolynomial.X 1
  | k + 1 =>
    MvPolynomial.X 1 * (1 + MvPolynomial.X 0) *
      (MvPolynomial.pderiv 0 (balaPoly k) + MvPolynomial.X 1 * MvPolynomial.pderiv 1 (balaPoly k))

/-- Chain rule for `aeval ![Y, E] P` in `PowerSeries ℚ`:
for any `Y, E : PowerSeries ℚ`,
`(aeval ![Y, E] P)' = aeval ![Y, E] (pderiv 0 P) * Y' + aeval ![Y, E] (pderiv 1 P) * E'`. -/
private lemma deriv_aeval_two (Y E : PowerSeries ℚ) (P : MvPolynomial (Fin 2) ℚ) :
    PowerSeries.derivative ℚ (MvPolynomial.aeval ![Y, E] P) =
      MvPolynomial.aeval ![Y, E] (MvPolynomial.pderiv 0 P) * PowerSeries.derivative ℚ Y +
      MvPolynomial.aeval ![Y, E] (MvPolynomial.pderiv 1 P) * PowerSeries.derivative ℚ E := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [PowerSeries.derivative_C]
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq]
    ring
  | mul_X p i ih =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih]
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_add, map_mul, map_one,
        map_zero, MvPolynomial.aeval_X]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        map_add, map_mul, map_one, map_zero, MvPolynomial.aeval_X]
      ring

/-- Specializing `Y = X`, `E = expSeries` reproduces `balaD^[k] expSeries`. -/
private lemma aeval_expSeries_eq_balaD (k : ℕ) :
    MvPolynomial.aeval ![PowerSeries.X, expSeries] (balaPoly k) = balaD^[k] expSeries := by
  induction k with
  | zero =>
    simp [balaPoly]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, balaD, deriv_aeval_two,
      PowerSeries.derivative_X, deriv_expSeries]
    simp only [balaPoly, map_mul, map_add, map_one, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Specializing `Y = E1 - 1`, `E = E2` reproduces `(derivative)^[k] E2`. -/
private lemma aeval_E_eq_iter_deriv (E1 E2 : PowerSeries ℚ)
    (hE1 : PowerSeries.derivative ℚ E1 = E2 * E1)
    (hE2 : PowerSeries.derivative ℚ E2 = (E2 * E1) * E2) (k : ℕ) :
    MvPolynomial.aeval ![E1 - 1, E2] (balaPoly k) = (PowerSeries.derivative ℚ)^[k] E2 := by
  induction k with
  | zero =>
    simp [balaPoly]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, deriv_aeval_two]
    have hY' : PowerSeries.derivative ℚ (E1 - 1) = E2 * (1 + (E1 - 1)) := by
      rw [map_sub, PowerSeries.derivative_one, sub_zero, hE1]
      ring
    have hE' : PowerSeries.derivative ℚ E2 = E2 * (1 + (E1 - 1)) * E2 := by
      rw [hE2]; ring
    rw [hY', hE']
    simp only [balaPoly, map_mul, map_add, map_one, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Constant coefficient of `aeval ![Y, E] P` depends only on `constantCoeff Y` and `constantCoeff E`. -/
private lemma constantCoeff_aeval_two (Y E : PowerSeries ℚ) (P : MvPolynomial (Fin 2) ℚ) :
    PowerSeries.constantCoeff (MvPolynomial.aeval ![Y, E] P) =
      MvPolynomial.eval ![PowerSeries.constantCoeff Y, PowerSeries.constantCoeff E] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q ihp ihq =>
    simp [map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

/-- `constantCoeff ((derivative)^[k] F) = k! * coeff k F`. -/
private lemma constantCoeff_iter_deriv (F : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.constantCoeff ((PowerSeries.derivative ℚ)^[k] F) =
      (k.factorial : ℚ) * PowerSeries.coeff k F := by
  have h : ∀ m : ℕ, PowerSeries.coeff m ((PowerSeries.derivative ℚ)^[k] F) =
      ((m + k).factorial / m.factorial : ℕ) * PowerSeries.coeff (m + k) F := by
    induction k with
    | zero =>
      intro m
      simp [Nat.div_self (Nat.factorial_pos m)]
    | succ k ih =>
      intro m
      rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih (m + 1)]
      have hsub : m + 1 + k = m + (k + 1) := by omega
      rw [hsub]
      have hdvd1 : (m + 1).factorial ∣ (m + (k + 1)).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hdvd2 : m.factorial ∣ (m + (k + 1)).factorial :=
        Nat.factorial_dvd_factorial (by omega)
      have hcast : ((m + 1 : ℕ) : ℚ) * (((m + (k + 1)).factorial / (m + 1).factorial : ℕ) : ℚ) =
          (((m + (k + 1)).factorial / m.factorial : ℕ) : ℚ) := by
        have hnat : (m + 1) * ((m + (k + 1)).factorial / (m + 1).factorial) =
            (m + (k + 1)).factorial / m.factorial := by
          have h1 : (m + 1).factorial * ((m + (k + 1)).factorial / (m + 1).factorial) =
              (m + (k + 1)).factorial := Nat.mul_div_cancel' hdvd1
          have h1' : (m + 1) * m.factorial * ((m + (k + 1)).factorial / (m + 1).factorial) =
              (m + (k + 1)).factorial := by
            rwa [← Nat.factorial_succ]
          have h2 : m.factorial * ((m + (k + 1)).factorial / m.factorial) =
              (m + (k + 1)).factorial := Nat.mul_div_cancel' hdvd2
          have hpos : 0 < m.factorial := Nat.factorial_pos m
          nlinarith
        exact_mod_cast hnat
      calc
        (((m + (k + 1)).factorial / (m + 1).factorial : ℕ) : ℚ) *
            PowerSeries.coeff (m + (k + 1)) F * ((m : ℚ) + 1)
          = (((m + 1 : ℕ) : ℚ) * (((m + (k + 1)).factorial / (m + 1).factorial : ℕ) : ℚ)) *
            PowerSeries.coeff (m + (k + 1)) F := by push_cast; ring
        _ = (((m + (k + 1)).factorial / m.factorial : ℕ) : ℚ) *
            PowerSeries.coeff (m + (k + 1)) F := by rw [hcast]
  have h0 := h 0
  simpa using h0

lemma solve_a007549 :
    ∀ A E1 E2 : PowerSeries ℚ,
      PowerSeries.constantCoeff A = 0 →
      PowerSeries.constantCoeff E1 = 1 →
      PowerSeries.derivative ℚ E1 = PowerSeries.derivative ℚ A * E1 →
      PowerSeries.constantCoeff E2 = 1 →
      PowerSeries.derivative ℚ E2 = PowerSeries.derivative ℚ E1 * E2 →
      PowerSeries.derivative ℚ A = E2 →
      ∀ n : ℕ, 1 ≤ n →
        (n.factorial : ℚ) * PowerSeries.coeff n A =
        PowerSeries.constantCoeff (balaD^[n - 1] expSeries) := by
  intro A E1 E2 _ hE10 hE1d hE20 hE2d hAd n hn
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  simp only [Nat.succ_sub_one]
  have hE1' : PowerSeries.derivative ℚ E1 = E2 * E1 := by rw [hE1d, hAd]
  have hE2' : PowerSeries.derivative ℚ E2 = (E2 * E1) * E2 := by rw [hE2d, hE1']
  have h1 := congr_arg PowerSeries.constantCoeff (aeval_expSeries_eq_balaD k)
  have h2 := congr_arg PowerSeries.constantCoeff (aeval_E_eq_iter_deriv E1 E2 hE1' hE2' k)
  rw [constantCoeff_aeval_two] at h1 h2
  have hY0 : PowerSeries.constantCoeff (E1 - 1) = 0 := by simp [hE10]
  have hX0 : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries ℚ) = 0 := by simp
  rw [hX0, constantCoeff_expSeries] at h1
  rw [hY0, hE20] at h2
  rw [← h1, h2, constantCoeff_iter_deriv E2 k]
  have hAk : PowerSeries.coeff k E2 = ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) A := by
    rw [← hAd, PowerSeries.coeff_derivative]
    push_cast
    ring
  calc
    ((k + 1).factorial : ℚ) * PowerSeries.coeff (k + 1) A
      = (k.factorial : ℚ) * (((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) A) := by
          rw [Nat.factorial_succ]; push_cast; ring
    _ = (k.factorial : ℚ) * PowerSeries.coeff k E2 := by rw [hAk]

end OMA.P_oeis_a007549

theorem OMA.solution : type_of% @OMA.S_oeis_a007549.main :=
  OMA.P_oeis_a007549.solve_a007549
