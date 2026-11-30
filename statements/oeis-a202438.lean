import Mathlib

namespace OMA.S_oeis_a202438

/-- OEIS A202438 (https://oeis.org/A202438), offset 0:
G.f.: `A(x) = ( Sum_{n>=0} 9^n*(2*n+1) * (-x)^(n*(n+1)/2) )^(-1/3)`, so `a(n)` is the coefficient of `x^n` in `A(x)`.

Conjectures (Peter Bala, Feb 26 2021):
`a(25*n+24) == 0 (mod 25)` and `a(7*n+5) == 0 (mod 7)`, for every `n >= 0`.

Encoding. `B` is the series `Sum_{n>=0} 9^n*(2*n+1) * (-x)^(n*(n+1)/2)`: its coefficient of `x^m` is
`9^n*(2*n+1)*(-1)^m` if `m = n*(n+1)/2` for some `n` (such an `n` is unique and is at most `m`), and `0` otherwise.
`A = B^(-1/3)` is expressed by `A^3 * B = 1` with `A` an integer power series: an integer power series whose cube
is `1/B` is unique (its constant term is the integer cube root of `1`, namely `1`), and it exists because
`B == 1 (mod 9)`; it is the sequence `1, 9, 162, 3537, 81405, ...` of the OEIS entry.
Both congruences of the entry are asserted. -/
theorem main :
    ∀ a : ℕ → ℤ,
      (let A : PowerSeries ℤ := PowerSeries.mk a
       let B : PowerSeries ℤ :=
         PowerSeries.mk (fun m =>
           ∑ n ∈ Finset.range (m + 1),
             if n * (n + 1) / 2 = m then
               (9 : ℤ) ^ n * (2 * (n : ℤ) + 1) * (-1 : ℤ) ^ m
             else 0)
       A ^ 3 * B = 1) →
      (∀ n : ℕ, (25 : ℤ) ∣ a (25 * n + 24)) ∧ (∀ n : ℕ, (7 : ℤ) ∣ a (7 * n + 5)) := by sorry

end OMA.S_oeis_a202438
