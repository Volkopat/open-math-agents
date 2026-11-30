import OMAStatements.S_oeis_a157308
import Mathlib

/-!
Proof of the parity conjecture of OEIS A157308 for the pair `(A, F)` of the entry:
`a(0) = a(1) = f(0) = f(1) = 1`, `a(2k+1) = 0` and `f(2k) = 0` for `k ≥ 1`, `F(x) = A(x*F(x))`.

Parity (`parity`).  Reduce modulo 2.  In `F = A(x*F)`, the coefficient of `x^(2k+1)` on the right is
`∑_j a(j) [x^(2k+1)] (x*F)^j`; for even `j` the power is a square, which in characteristic 2 has no
odd exponents; for odd `j ≥ 3`, `a(j) = 0`; the term `j = 1` is `f(2k)`.  So `f(2k+1) ≡ f(2k) = 0`
for `k ≥ 1`, that is `F ≡ 1 + x (mod 2)`, and `A(x + x^2) ≡ 1 + x (mod 2)`.  The series
`T = 1 + ∑_k x^(2^k)` also satisfies `T(x + x^2) = 1 + x` in characteristic 2 (the sum telescopes),
and substitution of `x + x^2` is injective, so `A ≡ T (mod 2)`.
This is the argument of the proof accepted for the earlier statement of this problem; that
statement assumed `f(2k+1) = 0` instead of `f(2k) = 0`, and only the step `F ≡ 1 + x` had to change.

Existence (`exists_pair`).  The coefficients are built by recursion: comparing coefficients of `x^n`
in `F = A(x*F)` gives `f(n) = a(n) + c(n)` with `c(n) = ∑_{j<n} a(j) [x^n] (x*F)^j` depending only on
earlier coefficients; for even `n ≥ 2` put `f(n) = 0`, `a(n) = -c(n)`, for odd `n ≥ 3` put
`a(n) = 0`, `f(n) = c(n)`.
-/

namespace OMA.P_oeis_a157308

open PowerSeries Finset OMA.S_oeis_a157308

private lemma hasSubst_of_const_zero {R : Type*} [CommRing R]
    {g : PowerSeries R} (hg : g.constantCoeff = 0) : HasSubst g :=
  HasSubst.of_constantCoeff_zero hg

private lemma coeff_sq_odd_zmod2 (f : PowerSeries (ZMod 2)) (k : ℕ) :
    coeff (2 * k + 1) (f * f) = 0 := by
  rw [coeff_mul]
  have hsplit : Finset.HasAntidiagonal.antidiagonal (2 * k + 1) =
      (Finset.HasAntidiagonal.antidiagonal (2 * k + 1)).filter (fun p => p.1 ≤ k) ∪
      (Finset.HasAntidiagonal.antidiagonal (2 * k + 1)).filter (fun p => k < p.1) := by
    ext p; simp only [mem_union, mem_filter]
    constructor
    · intro hp; by_cases h : p.1 ≤ k
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint
      ((Finset.HasAntidiagonal.antidiagonal (2 * k + 1)).filter (fun p => p.1 ≤ k))
      ((Finset.HasAntidiagonal.antidiagonal (2 * k + 1)).filter (fun p => k < p.1)) := by
    rw [disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter] at hp1 hp2; omega
  have hbij :
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (2 * k + 1)).filter (fun p => k < p.1),
        coeff p.1 f * coeff p.2 f =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (2 * k + 1)).filter (fun p => p.1 ≤ k),
        coeff p.1 f * coeff p.2 f := by
    refine sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢; omega
    · intro p1 _ p2 _ h
      rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢; omega
    · intro p _; exact mul_comm _ _
  rw [hsplit, sum_union hdisj, hbij]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

private lemma coeff_even_pow_odd_zmod2 (g : PowerSeries (ZMod 2)) (m k : ℕ) :
    coeff (2 * k + 1) (g ^ (2 * m)) = 0 := by
  have h : g ^ (2 * m) = (g ^ m) * (g ^ m) := by rw [← pow_add, two_mul]
  rw [h]
  exact coeff_sq_odd_zmod2 (g ^ m) k

private lemma coeff_pow_lt_zero {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg : g.constantCoeff = 0) : ∀ k n : ℕ, n < k → coeff n (g ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, coeff_mul]
    apply sum_eq_zero
    intro p hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, coeff_zero_eq_constantCoeff, hg, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_subst_range {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hg : g.constantCoeff = 0) (n : ℕ) :
    coeff n (f.subst g) =
      ∑ k ∈ range (n + 1), coeff k f * coeff n (g ^ k) := by
  rw [coeff_subst' (hasSubst_of_const_zero hg)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  rw [Function.mem_support] at hk
  rw [coe_range, Set.mem_Iio]
  by_contra hge
  exact hk (by rw [coeff_pow_lt_zero hg k n (by omega), mul_zero])

private lemma pow_two_pow_zmod2 (a b : PowerSeries (ZMod 2)) (k : ℕ) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, pow_two]
    have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
      have hc : (2 : ZMod 2) = 0 := rfl
      rw [show (2 : PowerSeries (ZMod 2)) = C (2 : ZMod 2) from rfl, hc, map_zero]
    have hexp : (a ^ (2 ^ k) + b ^ (2 ^ k)) * (a ^ (2 ^ k) + b ^ (2 ^ k)) =
        (a ^ (2 ^ k)) ^ 2 + (b ^ (2 ^ k)) ^ 2 + 2 * (a ^ (2 ^ k) * b ^ (2 ^ k)) := by ring
    rw [hexp, h2, zero_mul, add_zero, ← pow_mul, ← pow_mul]

private noncomputable def T2 : PowerSeries (ZMod 2) :=
  mk fun m =>
    open Classical in
    if m = 0 ∨ ∃ k : ℕ, m = 2 ^ k then 1 else 0

private lemma T2_subst_X_add_X_sq :
    T2.subst (X + X ^ 2) = (1 + X : PowerSeries (ZMod 2)) := by
  have hg : (X + X ^ 2 : PowerSeries (ZMod 2)).constantCoeff = 0 := by simp
  ext n
  rw [coeff_subst_range hg n]
  have hT_coeff : ∀ k : ℕ, coeff k T2 =
      open Classical in if k = 0 ∨ ∃ j : ℕ, k = 2 ^ j then (1 : ZMod 2) else 0 := by
    intro k; simp [T2]
  cases n with
  | zero =>
    simp [T2]
  | succ n =>
    classical
    have hterm : ∀ k ∈ range (n + 2),
        coeff k T2 * coeff (n + 1) ((X + X ^ 2) ^ k) =
        if k = 0 then 0
        else if ∃ j : ℕ, k = 2 ^ j then
          (if n + 1 = k then (1 : ZMod 2) else 0) + (if n + 1 = 2 * k then 1 else 0)
        else 0 := by
      intro k _
      rw [hT_coeff k]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [if_neg hk0]
        by_cases hpow : ∃ j : ℕ, k = 2 ^ j
        · rw [if_pos (Or.inr hpow), if_pos hpow, one_mul]
          rcases hpow with ⟨j, rfl⟩
          rw [pow_two_pow_zmod2, ← pow_mul, mul_comm 2 (2 ^ j), map_add,
              coeff_X_pow, coeff_X_pow, mul_comm (2 ^ j) 2]
        · rw [if_neg (by tauto), if_neg hpow, zero_mul]
    rw [sum_congr rfl hterm]
    by_cases hn1 : n + 1 = 1
    · have hn0 : n = 0 := by omega
      subst hn0
      have h1_pow : ∃ j : ℕ, (1 : ℕ) = 2 ^ j := ⟨0, rfl⟩
      simp [sum_range_succ, h1_pow]
    · have hrhs : coeff (n + 1) (1 + X : PowerSeries (ZMod 2)) = 0 := by
        have hn0 : n ≠ 0 := by omega
        simp [coeff_one, coeff_X, hn0]
      rw [hrhs]
      by_cases hex : ∃ j : ℕ, n + 1 = 2 ^ j
      · rcases hex with ⟨j, hj⟩
        cases j with
        | zero => simp at hj; omega
        | succ j =>
          have hpow_pos : 0 < 2 ^ j := by positivity
          have hj_lt : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ]; omega
          have hj1_mem : 2 ^ (j + 1) ∈ range (n + 2) := by rw [mem_range]; omega
          have hj0_mem : 2 ^ j ∈ range (n + 2) := by rw [mem_range]; omega
          have hne : 2 ^ j ≠ 2 ^ (j + 1) := by omega
          have hzero : ∀ k ∈ range (n + 2), k ≠ 2 ^ j → k ≠ 2 ^ (j + 1) →
              (if k = 0 then (0 : ZMod 2)
               else if ∃ m : ℕ, k = 2 ^ m then
                 (if n + 1 = k then (1 : ZMod 2) else 0) + (if n + 1 = 2 * k then 1 else 0)
               else 0) = 0 := by
            intro k _ hk1 hk2
            by_cases h0 : k = 0
            · rw [if_pos h0]
            · rw [if_neg h0]
              by_cases hpow : ∃ m : ℕ, k = 2 ^ m
              · rw [if_pos hpow, if_neg (by omega), if_neg (by rw [hj, pow_succ]; omega), add_zero]
              · rw [if_neg hpow]
          let f : ℕ → ZMod 2 := fun k =>
            if k = 0 then (0 : ZMod 2)
            else if ∃ m : ℕ, k = 2 ^ m then
              (if n + 1 = k then (1 : ZMod 2) else 0) + (if n + 1 = 2 * k then 1 else 0)
            else 0
          change ∑ k ∈ range (n + 2), f k = 0
          rw [← add_sum_erase _ _ hj1_mem]
          have hj0_er : 2 ^ j ∈ (range (n + 2)).erase (2 ^ (j + 1)) :=
            mem_erase.mpr ⟨hne, hj0_mem⟩
          rw [← add_sum_erase _ _ hj0_er]
          have hrest : ∑ k ∈ ((range (n + 2)).erase (2 ^ (j + 1))).erase (2 ^ j), f k = 0 := by
            apply sum_eq_zero
            intro k hk
            simp only [mem_erase] at hk
            exact hzero k hk.2.2 hk.1 hk.2.1
          rw [hrest, add_zero]
          have hv1 : f (2 ^ j) = 1 := by
            simp only [f]
            have hnz : 2 ^ j ≠ 0 := by positivity
            rw [if_neg hnz, if_pos ⟨j, rfl⟩, if_neg (by omega), if_pos (by rw [hj, pow_succ]; ring), zero_add]
          have hv2 : f (2 ^ (j + 1)) = 1 := by
            simp only [f]
            have hnz : 2 ^ (j + 1) ≠ 0 := by positivity
            rw [if_neg hnz, if_pos ⟨j + 1, rfl⟩, if_pos hj, if_neg (by omega), add_zero]
          rw [hv2, hv1]; decide
      · apply sum_eq_zero
        intro k _
        by_cases h0 : k = 0
        · rw [if_pos h0]
        · rw [if_neg h0]
          by_cases hpow : ∃ j : ℕ, k = 2 ^ j
          · rw [if_pos hpow]
            rcases hpow with ⟨j, rfl⟩
            have h1 : n + 1 ≠ 2 ^ j := fun h => hex ⟨j, h⟩
            have h2 : n + 1 ≠ 2 * 2 ^ j := fun h => hex ⟨j + 1, by rw [pow_succ]; linarith⟩
            rw [if_neg h1, if_neg h2, add_zero]
          · rw [if_neg hpow]

private lemma subst_X_add_X_sq_inj {f₁ f₂ : PowerSeries (ZMod 2)}
    (h : f₁.subst (X + X ^ 2 : PowerSeries (ZMod 2)) =
         f₂.subst (X + X ^ 2 : PowerSeries (ZMod 2))) : f₁ = f₂ := by
  have hg : (X + X ^ 2 : PowerSeries (ZMod 2)).constantCoeff = 0 := by simp
  have hg1 : ∀ n : ℕ, coeff n ((X + X ^ 2 : PowerSeries (ZMod 2)) ^ n) = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, coeff_mul]
      rw [sum_eq_single (n, 1)]
      · rw [ih, one_mul]; simp [coeff_X, coeff_X_pow]
      · intro p hp hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 < n
        · rw [coeff_pow_lt_zero hg n p.1 hp1, zero_mul]
        · have hp2 : p.2 = 0 := by
            rcases p with ⟨a, b⟩
            simp only at hp1 hne ⊢
            by_contra hne0
            have ha : a = n := by omega
            have hb : b = 1 := by omega
            exact hne (Prod.ext ha hb)
          rw [hp2, coeff_zero_eq_constantCoeff, hg, mul_zero]
      · intro hnot
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl :
          (n, 1) ∈ Finset.HasAntidiagonal.antidiagonal (n + 1)) hnot
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hcoeff := congrArg (coeff n) h
    rw [coeff_subst_range hg n, coeff_subst_range hg n,
        sum_range_succ, sum_range_succ] at hcoeff
    have hlow : ∑ k ∈ range n, coeff k f₁ *
          coeff n ((X + X ^ 2) ^ k) =
        ∑ k ∈ range n, coeff k f₂ *
          coeff n ((X + X ^ 2) ^ k) := by
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [ih k hk]
    rw [hlow, hg1 n, mul_one, mul_one] at hcoeff
    exact add_left_cancel hcoeff

/-- The parity pattern, for every pair satisfying the conditions of the entry
(`A` vanishing at the odd exponents `≥ 3`, `F` at the even exponents `≥ 2`). -/
private lemma parity :
    ∀ A F : PowerSeries ℤ,
      coeff 0 A = 1 →
      coeff 1 A = 1 →
      coeff 0 F = 1 →
      coeff 1 F = 1 →
      (∀ k : ℕ, 1 ≤ k → coeff (2 * k + 1) A = 0) →
      (∀ k : ℕ, 1 ≤ k → coeff (2 * k) F = 0) →
      F = A.subst (X * F) →
      ∀ m : ℕ, coeff m A % 2 = 1 ↔ (m = 0 ∨ ∃ k : ℕ, m = 2 ^ k) := by
  intro A F _ hA1 hF0 hF1 hAodd hFeven hEq
  let φ := Int.castRingHom (ZMod 2)
  let A2 : PowerSeries (ZMod 2) := map φ A
  let F2 : PowerSeries (ZMod 2) := map φ F
  have hXF0 : (X * F).constantCoeff = 0 := by simp
  have hXF2_0 : (X * F2).constantCoeff = 0 := by simp
  have hEq2 : F2 = A2.subst (X * F2) := by
    have h := congrArg (map φ) hEq
    have hmap : map φ (A.subst (X * F)) = A2.subst (X * F2) := by
      ext n
      rw [coeff_map, coeff_subst_range hXF0 n, coeff_subst_range hXF2_0 n, map_sum]
      refine sum_congr rfl fun k _ => ?_
      have hpow : (X * F2) ^ k = map φ ((X * F) ^ k) := by
        simp [F2, map_pow, map_mul, map_X]
      rw [hpow, map_mul, coeff_map, coeff_map]
    simpa [F2, hmap] using h
  have hA2_1 : coeff 1 A2 = 1 := by simp [A2, φ, hA1]
  have hA2_odd : ∀ k : ℕ, 1 ≤ k → coeff (2 * k + 1) A2 = 0 := by
    intro k hk; simp [A2, φ, hAodd k hk]
  have hF2_0 : coeff 0 F2 = 1 := by simp [F2, φ, hF0]
  have hF2_1 : coeff 1 F2 = 1 := by simp [F2, φ, hF1]
  have hF2_even_zero : ∀ k : ℕ, 1 ≤ k → coeff (2 * k) F2 = 0 := by
    intro k hk
    have h0 : coeff (2 * k) F2 = φ (coeff (2 * k) F) := coeff_map φ (2 * k) F
    rw [h0, hFeven k hk, map_zero]
  -- Step 1: F2 = 1 + X.  The odd coefficients of F2 from x^3 on vanish:
  -- [x^(2k+1)] F2 = [x^(2k+1)] A2(x*F2) = [x^(2k+1)] (x*F2) = [x^(2k)] F2 = 0.
  have hF2_odd : ∀ k : ℕ, 1 ≤ k → coeff (2 * k + 1) F2 = 0 := by
    intro k hk
    have hcoeff := congrArg (coeff (2 * k + 1)) hEq2
    rw [coeff_subst_range hXF2_0 (2 * k + 1)] at hcoeff
    rw [sum_eq_single 1] at hcoeff
    · rw [hA2_1, one_mul, pow_one, coeff_succ_X_mul, hF2_even_zero k hk] at hcoeff
      exact hcoeff
    · intro j _ hj1
      by_cases hj_ev : j % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
        rw [coeff_even_pow_odd_zmod2 (X * F2) m k, mul_zero]
      · obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
        have hm1 : 1 ≤ m := by omega
        rw [hA2_odd m hm1, zero_mul]
    · intro hnot
      exact absurd (mem_range.mpr (by omega)) hnot
  have hF2_eq : F2 = (1 + X : PowerSeries (ZMod 2)) := by
    ext n
    match n with
    | 0 => simp [hF2_0]
    | 1 => simp [hF2_1]
    | m + 2 =>
      rw [map_add, coeff_one, coeff_X,
          if_neg (by omega), if_neg (by omega), add_zero]
      by_cases hev : (m + 2) % 2 = 0
      · rw [show m + 2 = 2 * ((m + 2) / 2) by omega]
        exact hF2_even_zero ((m + 2) / 2) (by omega)
      · rw [show m + 2 = 2 * ((m + 2) / 2) + 1 by omega]
        exact hF2_odd ((m + 2) / 2) (by omega)
  -- Step 2: A2.subst (X + X^2) = 1 + X = T2.subst (X + X^2), hence A2 = T2!
  have hA2_subst : A2.subst (X + X ^ 2) =
      (1 + X : PowerSeries (ZMod 2)) := by
    have hmul : X * (1 + X : PowerSeries (ZMod 2)) =
        X + X ^ 2 := by ring
    rw [hF2_eq, hmul] at hEq2
    exact hEq2.symm
  have hA2_eq_T2 : A2 = T2 := subst_X_add_X_sq_inj (hA2_subst.trans T2_subst_X_add_X_sq.symm)
  -- Step 3: Conclude coeff m A % 2 = 1 ↔ m = 0 ∨ ∃ k, m = 2^k
  intro m
  have hcoeff := congrArg (coeff m) hA2_eq_T2
  simp only [A2, T2, coeff_map, coeff_mk, φ, Int.coe_castRingHom] at hcoeff
  have hmod2 : ∀ z : ℤ, ((z : ZMod 2) = 1 ↔ z % 2 = 1) := by
    intro z
    constructor
    · intro hz
      have h0 : ((z - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [hz]; decide
      have hdvd : (2 : ℤ) ∣ z - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
      omega
    · intro hz
      have hdvd : (2 : ℤ) ∣ z - 1 := by omega
      have h0 : ((z - 1 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdvd
      push_cast at h0
      exact sub_eq_zero.mp h0
  rw [← hmod2, hcoeff]
  by_cases h : m = 0 ∨ ∃ k : ℕ, m = 2 ^ k
  · simp [h]
  · simp [h]

/-! ### Existence of the pair `(A, F)` -/

private lemma coeff_mul_eq_of_prefix {R : Type*} [CommRing R] {F₁ F₂ G₁ G₂ : PowerSeries R} {n : ℕ}
    (hF : ∀ j ≤ n, F₁.coeff j = F₂.coeff j) (hG : ∀ j ≤ n, G₁.coeff j = G₂.coeff j) :
    ∀ k ≤ n, (F₁ * G₁).coeff k = (F₂ * G₂).coeff k := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [hF p.1 (by omega), hG p.2 (by omega)]

private lemma coeff_pow_eq_of_prefix {R : Type*} [CommRing R] {F₁ F₂ : PowerSeries R} {n : ℕ}
    (hF : ∀ j ≤ n, F₁.coeff j = F₂.coeff j) :
    ∀ e k : ℕ, k ≤ n → (F₁ ^ e).coeff k = (F₂ ^ e).coeff k := by
  intro e
  induction e with
  | zero => intro k _; rfl
  | succ e ih =>
    intro k hk
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_prefix (fun j hj => ih j hj) hF k hk

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {G : PowerSeries R}
    (hG0 : G.coeff 0 = 0) :
    ∀ e k : ℕ, k < e → (G ^ e).coeff k = 0 := by
  intro e
  induction e with
  | zero => intro k hk; omega
  | succ e ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hp2 : p.2 = 0
    · rw [hp2, hG0, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma coeff_pow_self {R : Type*} [CommRing R] {G : PowerSeries R}
    (hG0 : G.coeff 0 = 0) :
    ∀ e : ℕ, (G ^ e).coeff e = (G.coeff 1) ^ e := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (e, 1)]
    · rw [ih]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, hG0, mul_zero]
      · have hp1 : p.1 < e := by
          by_contra hge
          have h1 : p.1 = e := by omega
          have h2 : p.2 = 1 := by omega
          exact hne (Prod.ext h1 h2)
        rw [coeff_pow_eq_zero_of_lt hG0 e p.1 hp1, zero_mul]
    · intro hnot
      exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim

/-- The series of first components of a list of pairs. -/
private noncomputable def prefA (L : List (ℤ × ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk fun j => (L.getD j (0, 0)).1

/-- The series of second components of a list of pairs. -/
private noncomputable def prefF (L : List (ℤ × ℤ)) : PowerSeries ℤ :=
  PowerSeries.mk fun j => (L.getD j (0, 0)).2

/-- `c(n) = ∑_{j<n} a(j) [x^n] (x*F)^j`: the part of `[x^n] A(x*F(x))` that involves only earlier
coefficients. -/
private noncomputable def cOf (n : ℕ) (A F : PowerSeries ℤ) : ℤ :=
  ∑ j ∈ Finset.range n, PowerSeries.coeff j A * PowerSeries.coeff n ((PowerSeries.X * F) ^ j)

/-- The pair `(a(n), f(n))` for `n ≥ 2`, from the list of the earlier pairs. -/
private noncomputable def stepVal (n : ℕ) (L : List (ℤ × ℤ)) : ℤ × ℤ :=
  if n % 2 = 0 then (-(cOf n (prefA L) (prefF L)), 0) else (0, cOf n (prefA L) (prefF L))

/-- The list of the pairs `(a(i), f(i))`, `i < n`. -/
private noncomputable def buildList : ℕ → List (ℤ × ℤ)
  | 0 => []
  | n + 1 =>
    let L := buildList n
    let val : ℤ × ℤ :=
      if n = 0 then (1, 1)
      else if n = 1 then (1, 1)
      else stepVal n L
    L ++ [val]

private lemma buildList_length (n : ℕ) : (buildList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buildList, ih]

private lemma buildList_getD_of_lt : ∀ (n j : ℕ), j < n →
    (buildList n).getD j (0, 0) = (buildList (j + 1)).getD j (0, 0) := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
    · rfl
    · simp only [buildList, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [buildList_length]; exact hlt)]
      exact ih j hlt

/-- The pair `(a(n), f(n))`. -/
private noncomputable def buildSeq (n : ℕ) : ℤ × ℤ :=
  (buildList (n + 1)).getD n (0, 0)

private lemma buildSeq_zero : buildSeq 0 = (1, 1) := by
  unfold buildSeq
  simp [buildList]

private lemma buildSeq_one : buildSeq 1 = (1, 1) := by
  unfold buildSeq
  simp [buildList]

private lemma buildSeq_eq (n : ℕ) (hn : 2 ≤ n) :
    buildSeq n = stepVal n (buildList n) := by
  have hlen : (buildList n).length = n := buildList_length n
  unfold buildSeq
  conv_lhs => unfold buildList
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]), hlen,
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
    show n ≠ 0 by omega, show n ≠ 1 by omega, ↓reduceIte]

/-- The series `A` of the entry. -/
private noncomputable def Aser : PowerSeries ℤ := PowerSeries.mk fun n => (buildSeq n).1

/-- The series `F` of the entry. -/
private noncomputable def Fser : PowerSeries ℤ := PowerSeries.mk fun n => (buildSeq n).2

private lemma coeff_Aser (n : ℕ) : coeff n Aser = (buildSeq n).1 := by
  unfold Aser
  exact PowerSeries.coeff_mk n _

private lemma coeff_Fser (n : ℕ) : coeff n Fser = (buildSeq n).2 := by
  unfold Fser
  exact PowerSeries.coeff_mk n _

private lemma prefA_coeff (n j : ℕ) (hj : j < n) :
    coeff j (prefA (buildList n)) = coeff j Aser := by
  have h1 : coeff j (prefA (buildList n)) = ((buildList n).getD j (0, 0)).1 := by
    unfold prefA
    exact PowerSeries.coeff_mk j _
  have h2 : (buildList n).getD j (0, 0) = buildSeq j := buildList_getD_of_lt n j hj
  rw [h1, h2, coeff_Aser]

private lemma prefF_coeff (n j : ℕ) (hj : j < n) :
    coeff j (prefF (buildList n)) = coeff j Fser := by
  have h1 : coeff j (prefF (buildList n)) = ((buildList n).getD j (0, 0)).2 := by
    unfold prefF
    exact PowerSeries.coeff_mk j _
  have h2 : (buildList n).getD j (0, 0) = buildSeq j := buildList_getD_of_lt n j hj
  rw [h1, h2, coeff_Fser]

private lemma cOf_prefix (n : ℕ) :
    cOf n (prefA (buildList n)) (prefF (buildList n)) = cOf n Aser Fser := by
  unfold cOf
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hX : ∀ i ≤ n, coeff i (X * prefF (buildList n)) = coeff i (X * Fser) := by
    intro i hi
    cases i with
    | zero => rw [coeff_zero_X_mul, coeff_zero_X_mul]
    | succ i =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul]
      exact prefF_coeff n i (by omega)
  rw [prefA_coeff n j hj, coeff_pow_eq_of_prefix hX j n le_rfl]

private lemma buildSeq_even (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) :
    buildSeq n = (-(cOf n Aser Fser), 0) := by
  rw [buildSeq_eq n hn]
  unfold stepVal
  rw [if_pos he, cOf_prefix n]

private lemma buildSeq_odd (n : ℕ) (hn : 2 ≤ n) (ho : n % 2 = 1) :
    buildSeq n = (0, cOf n Aser Fser) := by
  have hne : ¬ n % 2 = 0 := by omega
  rw [buildSeq_eq n hn]
  unfold stepVal
  rw [if_neg hne, cOf_prefix n]

private lemma coeff_zero_XF : coeff 0 (X * Fser) = 0 := coeff_zero_X_mul Fser

private lemma coeff_one_XF : coeff 1 (X * Fser) = 1 := by
  have h : coeff (0 + 1) (X * Fser) = coeff 0 Fser := coeff_succ_X_mul 0 Fser
  have h0 : coeff 0 Fser = 1 := (coeff_Fser 0).trans (congrArg Prod.snd buildSeq_zero)
  exact h.trans h0

/-- The coefficient of `x^n` in `F(x) = A(x*F(x))`, for the series just built. -/
private lemma eqn_coeff : ∀ n : ℕ,
    coeff n Fser = ∑ j ∈ range (n + 1), coeff j Aser * coeff n ((X * Fser) ^ j)
  | 0 => by
    have hA : coeff 0 Aser = 1 := (coeff_Aser 0).trans (congrArg Prod.fst buildSeq_zero)
    have hF : coeff 0 Fser = 1 := (coeff_Fser 0).trans (congrArg Prod.snd buildSeq_zero)
    rw [zero_add, sum_range_one, pow_zero, hA, hF, coeff_zero_one, mul_one]
  | 1 => by
    have hA1 : coeff 1 Aser = 1 := (coeff_Aser 1).trans (congrArg Prod.fst buildSeq_one)
    have hF1 : coeff 1 Fser = 1 := (coeff_Fser 1).trans (congrArg Prod.snd buildSeq_one)
    have h10 : coeff 1 (1 : PowerSeries ℤ) = 0 := by
      rw [coeff_one, if_neg (by omega)]
    rw [sum_range_succ, sum_range_one, pow_zero, pow_one, h10, mul_zero, zero_add,
      coeff_one_XF, hA1, hF1, mul_one]
  | n + 2 => by
    have hc : (∑ j ∈ range (n + 2), coeff j Aser * coeff (n + 2) ((X * Fser) ^ j)) =
        cOf (n + 2) Aser Fser := rfl
    rw [sum_range_succ, coeff_pow_self coeff_zero_XF (n + 2), coeff_one_XF, one_pow, mul_one,
      hc, coeff_Fser (n + 2), coeff_Aser (n + 2)]
    rcases Nat.mod_two_eq_zero_or_one (n + 2) with he | ho
    · rw [buildSeq_even (n + 2) (by omega) he]
      show (0 : ℤ) = cOf (n + 2) Aser Fser + -(cOf (n + 2) Aser Fser)
      ring
    · rw [buildSeq_odd (n + 2) (by omega) ho]
      show cOf (n + 2) Aser Fser = cOf (n + 2) Aser Fser + 0
      ring

/-- A pair of integer power series with the defining conditions of the entry exists. -/
private lemma exists_pair : ∃ A F : PowerSeries ℤ, IsA157308Pair A F := by
  refine ⟨Aser, Fser, ?_⟩
  unfold IsA157308Pair
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (coeff_Aser 0).trans (congrArg Prod.fst buildSeq_zero)
  · exact (coeff_Aser 1).trans (congrArg Prod.fst buildSeq_one)
  · exact (coeff_Fser 0).trans (congrArg Prod.snd buildSeq_zero)
  · exact (coeff_Fser 1).trans (congrArg Prod.snd buildSeq_one)
  · intro k hk
    exact (coeff_Aser (2 * k + 1)).trans
      (congrArg Prod.fst (buildSeq_odd (2 * k + 1) (by omega) (by omega)))
  · intro k hk
    exact (coeff_Fser (2 * k)).trans
      (congrArg Prod.snd (buildSeq_even (2 * k) (by omega) (by omega)))
  · have hXFc : (X * Fser).constantCoeff = 0 := by simp
    refine PowerSeries.ext fun n => ?_
    rw [coeff_subst_range hXFc n]
    exact eqn_coeff n

end OMA.P_oeis_a157308

theorem OMA.solution : type_of% @OMA.S_oeis_a157308.main := by
  refine ⟨OMA.P_oeis_a157308.exists_pair, ?_⟩
  intro A F h
  obtain ⟨hA0, hA1, hF0, hF1, hAodd, hFeven, hEq⟩ := h
  exact OMA.P_oeis_a157308.parity A F hA0 hA1 hF0 hF1 hAodd hFeven hEq
