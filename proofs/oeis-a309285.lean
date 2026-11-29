import OMAStatements.S_oeis_a309285

/-!
Proof of the OEIS A309285 theorem (exact resolution for all `n ≥ 1`).

1. For `n ≥ 2`, `prime(n) ≥ 3 > 2`, so `2` satisfies `2^((k - 1) / 2) ≡ -1 (mod k)`.
   By the 2-adic valuation argument on prime divisors `q ∣ k`:
   - Every prime `q < prime(n)` has `q^((k - 1) / 2) ≡ -1 (mod k)`, hence is a quadratic
     non-residue modulo `k`.
   - Using `c = 2` as the witness with `c^((k - 1) / 2) ≡ -1 (mod k)`, `prime(n)` has
     `prime(n)^((k - 1) / 2) ≡ 1 (mod k)`, hence is a square modulo every prime `q ∣ k`,
     lifts via Hensel's lemma to `ZMod (q ^ (k.factorization q))`, and combines via CRT to
     a square in `ZMod k`.
2. For `n = 1`, `prime(1) = 2`, `341 = 11 * 31` satisfies `2 ^ 170 ≡ 1 (mod 341)`, no smaller
   odd composite `k < 341` satisfies `2 ^ ((k - 1) / 2) ≡ 1 (mod k)` (verified via fast binary
   modular exponentiation), and `2` is not a square modulo `11`, hence not modulo `341`.
-/

namespace A309285Proof

open Finset

private lemma factorization_two_le_of_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) :
    a.factorization 2 ≤ b.factorization 2 :=
  (Nat.factorization_le_iff_dvd ha hb).mpr h 2

private lemma factorization_two_eq_add_one_of_dvd_two_mul {d m : ℕ} (hd : d ≠ 0) (hm : m ≠ 0)
    (hdvd : d ∣ 2 * m) (hndvd : ¬ d ∣ m) :
    d.factorization 2 = m.factorization 2 + 1 := by
  have h2m : 2 * m ≠ 0 := by omega
  have hle_all := (Nat.factorization_le_iff_dvd hd h2m).mpr hdvd
  have h2_le : d.factorization 2 ≤ m.factorization 2 + 1 := by
    have := hle_all 2
    rw [Nat.factorization_mul (by decide) hm, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two] at this
    omega
  have h2_gt : m.factorization 2 < d.factorization 2 := by
    by_contra! hle2
    apply hndvd
    rw [← Nat.factorization_le_iff_dvd hd hm]
    intro ℓ
    by_cases hℓ : ℓ = 2
    · subst hℓ; exact hle2
    · have := hle_all ℓ
      have h2ℓ : (2 : ℕ).factorization ℓ = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hℓ]
      rw [Nat.factorization_mul (by decide) hm, Finsupp.add_apply, h2ℓ, zero_add] at this
      exact this
  omega

private lemma exists_prime_factor_not_dvd_pred {k r : ℕ} (hk : 1 < k)
    (hndvd : ¬ 2 ^ (r + 1) ∣ k - 1) :
    ∃ q ∈ k.primeFactors, ¬ 2 ^ (r + 1) ∣ q - 1 := by
  by_contra! hall
  apply hndvd
  have hk0 : k ≠ 0 := by omega
  have hmod : (k : ZMod (2 ^ (r + 1))) = 1 := by
    have hprod : ∏ q ∈ k.primeFactors, q ^ (k.factorization q) = k :=
      Nat.prod_factorization_pow_eq_self hk0
    rw [← hprod, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro q hq
    rw [Nat.cast_pow]
    have hq_ge : 1 ≤ q := (Nat.prime_of_mem_primeFactors hq).one_lt.le
    have hq1 : (q : ZMod (2 ^ (r + 1))) = 1 := by
      obtain ⟨t, ht⟩ := hall q hq
      have hqeq : q = 1 + 2 ^ (r + 1) * t := by omega
      have h0 : ((2 ^ (r + 1) : ℕ) : ZMod (2 ^ (r + 1))) = 0 := ZMod.natCast_self _
      rw [hqeq, Nat.cast_add, Nat.cast_one, Nat.cast_mul, h0, zero_mul, add_zero]
    rw [hq1, one_pow]
  have hsub : ((k - 1 : ℕ) : ZMod (2 ^ (r + 1))) = 0 := by
    have hk1 : k = (k - 1) + 1 := by omega
    have h1 : ((k - 1 : ℕ) : ZMod (2 ^ (r + 1))) + 1 = 1 := by
      have := hmod
      rw [hk1, Nat.cast_add, Nat.cast_one] at this
      exact this
    exact add_right_cancel (h1.trans (zero_add 1).symm)
  exact (ZMod.natCast_eq_zero_iff (k - 1) (2 ^ (r + 1))).mp hsub

private lemma not_isSquare_of_pow_eq_neg_one {k a : ℕ} (hk : 1 < k) (hodd : Odd k)
    (hneg : (a : ZMod k) ^ ((k - 1) / 2) = -1) : ¬ IsSquare (a : ZMod k) := by
  have hk0 : k ≠ 0 := by omega
  have hkm1_ne : k - 1 ≠ 0 := by omega
  have h2m : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨m, rfl⟩ := hodd; omega
  set r := (k - 1).factorization 2
  have hndvd : ¬ 2 ^ (r + 1) ∣ k - 1 := by
    intro hd
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hkm1_ne).mp hd
    omega
  obtain ⟨q, hq_mem, hq_ndvd⟩ := exists_prime_factor_not_dvd_pred hk hndvd
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd : q ∣ k := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_odd : q ≠ 2 := by
    intro h2; rw [h2] at hq_dvd; obtain ⟨m, rfl⟩ := hodd; omega
  have : Fact q.Prime := ⟨hq⟩
  rintro ⟨x, hx⟩
  let f : ZMod k →+* ZMod q := ZMod.castHom hq_dvd (ZMod q)
  have hfx_sq : (a : ZMod q) = f x * f x := by
    have h := congrArg f hx
    simpa [f, map_mul, map_ofNat] using h
  have hfx_pow : (f x) ^ (k - 1) = -1 := by
    have h := congrArg f hneg
    simp only [f, map_pow, map_natCast, map_neg, map_one] at h
    rw [← h2m, pow_mul, sq, ← hfx_sq]
    exact h
  have hneg_ne_zero : (-1 : ZMod q) ≠ 0 := by simp
  have hneg_ne_one : (-1 : ZMod q) ≠ 1 := by
    intro h1
    have h2z : (2 : ZMod q) = 0 := by linear_combination -h1
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
    have hle := Nat.le_of_dvd (by decide) hq2
    have hge := hq.two_le
    omega
  have hfx_ne0 : f x ≠ 0 := by
    intro h0
    rw [h0, zero_pow hkm1_ne] at hfx_pow
    exact hneg_ne_zero hfx_pow.symm
  let u : (ZMod q)ˣ := Units.mk0 (f x) hfx_ne0
  have hu_km1 : (u ^ (k - 1) : (ZMod q)ˣ) ≠ 1 := by
    intro h1
    have hv := congrArg Units.val h1
    simp only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, u] at hv
    exact hneg_ne_one (hfx_pow.symm.trans hv)
  have hu_2km1 : u ^ (2 * (k - 1)) = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, u]
    rw [mul_comm, pow_mul, hfx_pow]
    ring
  have hd_dvd : orderOf u ∣ 2 * (k - 1) := orderOf_dvd_of_pow_eq_one hu_2km1
  have hd_ndvd : ¬ orderOf u ∣ (k - 1) := fun hd => hu_km1 (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hd_ne : orderOf u ≠ 0 := (orderOf_pos u).ne'
  have hd_fac : (orderOf u).factorization 2 = r + 1 :=
    factorization_two_eq_add_one_of_dvd_two_mul hd_ne hkm1_ne hd_dvd hd_ndvd
  have hfermat : u ^ (q - 1) = 1 := by
    rw [← Nat.totient_prime hq, ← ZMod.card_units_eq_totient]
    exact pow_card_eq_one
  have hd_qm1 : orderOf u ∣ q - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hqm1_ne : q - 1 ≠ 0 := by have := hq.two_le; omega
  have hle : r + 1 ≤ (q - 1).factorization 2 := by
    rw [← hd_fac]
    exact factorization_two_le_of_dvd hd_ne hqm1_ne hd_qm1
  exact hq_ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hqm1_ne).mpr hle)

private lemma hensel_lift_square {q b : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2)
    (hb_ndvd : ¬ q ∣ b) (hsq : IsSquare (b : ZMod q)) :
    ∀ e : ℕ, 1 ≤ e → IsSquare (b : ZMod (q ^ e)) := by
  have : Fact q.Prime := ⟨hq⟩
  suffices hZ : ∀ e : ℕ, 1 ≤ e → ∃ x : ℤ, (q : ℤ) ^ e ∣ (x ^ 2 - (b : ℤ)) by
    intro e he
    obtain ⟨x, hx⟩ := hZ e he
    refine ⟨(x : ZMod (q ^ e)), ?_⟩
    have h0 : ((x ^ 2 - (b : ℤ) : ℤ) : ZMod (q ^ e)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hx
    push_cast at h0
    linear_combination -h0
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    obtain ⟨y, hy⟩ := hsq
    refine ⟨(y.val : ℤ), ?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hy, sub_self]
  | succ e he ih =>
    obtain ⟨x, c, hxc⟩ := ih
    have hq_ndvd_2x : ¬ (q : ℤ) ∣ 2 * x := by
      intro hd
      have hq_prime_Z : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      rcases hq_prime_Z.dvd_or_dvd hd with h2 | hx_dvd
      · have hq2 : q ∣ 2 := Int.ofNat_dvd.mp h2
        have hle := Nat.le_of_dvd (by decide) hq2
        have hge := hq.two_le
        omega
      · have hq_dvd_qe : (q : ℤ) ∣ (q : ℤ) ^ e := dvd_pow_self (q : ℤ) (by omega)
        have hq_dvd_sub : (q : ℤ) ∣ x ^ 2 - (b : ℤ) := dvd_trans hq_dvd_qe ⟨c, hxc⟩
        have hq_dvd_x2 : (q : ℤ) ∣ x ^ 2 := dvd_trans hx_dvd (by rw [sq]; exact dvd_mul_right x x)
        have hq_dvd_bZ : (q : ℤ) ∣ (b : ℤ) := by
          have : (b : ℤ) = x ^ 2 - (x ^ 2 - (b : ℤ)) := by ring
          rw [this]
          exact dvd_sub hq_dvd_x2 hq_dvd_sub
        exact hb_ndvd (Int.ofNat_dvd.mp hq_dvd_bZ)
    have h2x_ne0 : ((2 * x : ℤ) : ZMod q) ≠ 0 := by
      intro h0
      exact hq_ndvd_2x ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    let tMod : ZMod q := -(c : ZMod q) * ((2 * x : ℤ) : ZMod q)⁻¹
    let t : ℤ := (tMod.val : ℤ)
    have ht_dvd : (q : ℤ) ∣ (c + 2 * x * t) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have ht_cast : (t : ZMod q) = tMod := by
        dsimp [t]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [ht_cast]
      have hmul : ((2 * x : ℤ) : ZMod q) * tMod = -(c : ZMod q) := by
        dsimp [tMod]
        rw [mul_comm (-(c : ZMod q)), ← mul_assoc, mul_inv_cancel₀ h2x_ne0, one_mul]
      have h2x_eq : (2 : ZMod q) * (x : ZMod q) = ((2 * x : ℤ) : ZMod q) := by push_cast; rfl
      calc (c : ZMod q) + (2 : ZMod q) * (x : ZMod q) * tMod
          = (c : ZMod q) + ((2 * x : ℤ) : ZMod q) * tMod := by rw [h2x_eq]
        _ = (c : ZMod q) + -(c : ZMod q) := by rw [hmul]
        _ = 0 := add_neg_cancel _
    obtain ⟨d, hd⟩ := ht_dvd
    refine ⟨x + t * (q : ℤ) ^ e, d + t ^ 2 * (q : ℤ) ^ (e - 1), ?_⟩
    have hqe2 : (q : ℤ) ^ e * (q : ℤ) ^ e = (q : ℤ) ^ (e + 1) * (q : ℤ) ^ (e - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    calc (x + t * (q : ℤ) ^ e) ^ 2 - (b : ℤ)
        = (x ^ 2 - (b : ℤ)) + 2 * x * t * (q : ℤ) ^ e + t ^ 2 * ((q : ℤ) ^ e * (q : ℤ) ^ e) := by ring
      _ = (q : ℤ) ^ e * (c + 2 * x * t) + t ^ 2 * ((q : ℤ) ^ (e + 1) * (q : ℤ) ^ (e - 1)) := by
            rw [hxc, hqe2]; ring
      _ = (q : ℤ) ^ e * ((q : ℤ) * d) + (q : ℤ) ^ (e + 1) * (t ^ 2 * (q : ℤ) ^ (e - 1)) := by
            rw [hd]; ring
      _ = (q : ℤ) ^ (e + 1) * (d + t ^ 2 * (q : ℤ) ^ (e - 1)) := by
            rw [pow_succ]; ring

private lemma isSquare_crt_prod {b : ℕ} : ∀ (S : Finset ℕ) (f : ℕ → ℕ),
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Nat.Coprime (f p) (f q)) →
    (∀ q ∈ S, IsSquare (b : ZMod (f q))) →
    IsSquare (b : ZMod (∏ q ∈ S, f q)) := by
  intro S f
  induction S using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.prod_empty]
    exact ⟨0, Subsingleton.elim _ _⟩
  | @insert q S hqS ih =>
    intro hcop hsq
    have hcopS : ∀ p ∈ S, ∀ r ∈ S, p ≠ r → Nat.Coprime (f p) (f r) :=
      fun p hp r hr hne => hcop p (Finset.mem_insert_of_mem hp) r (Finset.mem_insert_of_mem hr) hne
    have hsqS : IsSquare (b : ZMod (∏ r ∈ S, f r)) :=
      ih hcopS (fun r hr => hsq r (Finset.mem_insert_of_mem hr))
    have hsqq : IsSquare (b : ZMod (f q)) := hsq q (Finset.mem_insert_self _ _)
    have hcop_q : Nat.Coprime (f q) (∏ r ∈ S, f r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact hcop q (Finset.mem_insert_self _ _) r (Finset.mem_insert_of_mem hr) (fun heq => hqS (heq ▸ hr))
    obtain ⟨x1, hx1⟩ := hsqq
    obtain ⟨x2, hx2⟩ := hsqS
    let e := ZMod.chineseRemainder hcop_q
    let x : ZMod (f q * ∏ r ∈ S, f r) := e.symm (x1, x2)
    have hxx : (b : ZMod (f q * ∏ r ∈ S, f r)) = x * x := by
      apply e.injective
      rw [map_mul, map_natCast]
      dsimp [x]
      rw [e.apply_symm_apply]
      ext
      · simpa using hx1
      · simpa using hx2
    rw [Finset.prod_insert hqS]
    exact ⟨x, hxx⟩

private lemma isSquare_of_pow_eq_one_and_exists_neg_one {k b c : ℕ} (hk : 1 < k) (hodd : Odd k)
    (hneg : (c : ZMod k) ^ ((k - 1) / 2) = -1)
    (hone : (b : ZMod k) ^ ((k - 1) / 2) = 1) : IsSquare (b : ZMod k) := by
  have hk0 : k ≠ 0 := by omega
  have hhalf_ne : (k - 1) / 2 ≠ 0 := by obtain ⟨m, rfl⟩ := hodd; omega
  have h2m : 2 * ((k - 1) / 2) = k - 1 := by obtain ⟨m, rfl⟩ := hodd; omega
  set r := (k - 1).factorization 2
  have hr_eq : r = ((k - 1) / 2).factorization 2 + 1 := by
    dsimp [r]
    conv_lhs => rw [← h2m]
    rw [Nat.factorization_mul (by decide) hhalf_ne, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two]
    omega
  have hsq_pp : ∀ q ∈ k.primeFactors, IsSquare (b : ZMod (q ^ (k.factorization q))) := by
    intro q hq_mem
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ k := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_odd : q ≠ 2 := by
      intro h2; rw [h2] at hq_dvd; obtain ⟨m, rfl⟩ := hodd; omega
    have : Fact q.Prime := ⟨hq⟩
    let f : ZMod k →+* ZMod q := ZMod.castHom hq_dvd (ZMod q)
    have hc_q : (c : ZMod q) ^ ((k - 1) / 2) = -1 := by
      have h := congrArg f hneg
      simpa [f, map_pow, map_natCast, map_neg, map_one] using h
    have hb_q : (b : ZMod q) ^ ((k - 1) / 2) = 1 := by
      have h := congrArg f hone
      simpa [f, map_pow, map_natCast, map_one] using h
    have hneg_ne_zero : (-1 : ZMod q) ≠ 0 := by simp
    have hneg_ne_one : (-1 : ZMod q) ≠ 1 := by
      intro h1
      have h2z : (2 : ZMod q) = 0 := by linear_combination -h1
      have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2z)
      have hle := Nat.le_of_dvd (by decide) hq2
      have hge := hq.two_le
      omega
    have hc_ne0 : (c : ZMod q) ≠ 0 := by
      intro h0; rw [h0, zero_pow hhalf_ne] at hc_q; exact hneg_ne_zero hc_q.symm
    have hb_ne0 : (b : ZMod q) ≠ 0 := by
      intro h0; rw [h0, zero_pow hhalf_ne] at hb_q; exact zero_ne_one hb_q
    have hb_ndvd : ¬ q ∣ b := fun hd => hb_ne0 ((ZMod.natCast_eq_zero_iff b q).mpr hd)
    let uc : (ZMod q)ˣ := Units.mk0 (c : ZMod q) hc_ne0
    let ub : (ZMod q)ˣ := Units.mk0 (b : ZMod q) hb_ne0
    have huc_half_ne : uc ^ ((k - 1) / 2) ≠ 1 := by
      intro h1
      have hv := congrArg Units.val h1
      simp only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, uc] at hv
      exact hneg_ne_one (hc_q.symm.trans hv)
    have huc_full : uc ^ (2 * ((k - 1) / 2)) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, uc]
      rw [mul_comm, pow_mul, hc_q]; ring
    have huc_fac : (orderOf uc).factorization 2 = r := by
      rw [hr_eq]
      exact factorization_two_eq_add_one_of_dvd_two_mul (orderOf_pos uc).ne' hhalf_ne
        (orderOf_dvd_of_pow_eq_one huc_full)
        (fun hd => huc_half_ne (orderOf_dvd_iff_pow_eq_one.mp hd))
    have huc_fermat : uc ^ (q - 1) = 1 := by
      rw [← Nat.totient_prime hq, ← ZMod.card_units_eq_totient]; exact pow_card_eq_one
    have hqm1_ne : q - 1 ≠ 0 := by have := hq.two_le; omega
    have hr_le_q : r ≤ (q - 1).factorization 2 := by
      rw [← huc_fac]
      exact factorization_two_le_of_dvd (orderOf_pos uc).ne' hqm1_ne
        (orderOf_dvd_of_pow_eq_one huc_fermat)
    have hub_pow : ub ^ ((k - 1) / 2) = 1 := by
      ext; simp only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, ub]; exact hb_q
    have hub_dvd_half : orderOf ub ∣ (k - 1) / 2 := orderOf_dvd_of_pow_eq_one hub_pow
    have hub_fermat : ub ^ (q - 1) = 1 := by
      rw [← Nat.totient_prime hq, ← ZMod.card_units_eq_totient]; exact pow_card_eq_one
    have hub_dvd_qm1 : orderOf ub ∣ q - 1 := orderOf_dvd_of_pow_eq_one hub_fermat
    have hub_fac_lt : (orderOf ub).factorization 2 < (q - 1).factorization 2 := by
      have h1 := factorization_two_le_of_dvd (orderOf_pos ub).ne' hhalf_ne hub_dvd_half
      omega
    have hq_even : 2 * ((q - 1) / 2) = q - 1 := by
      have := hq.eq_two_or_odd
      omega
    have hqm1_half_ne : (q - 1) / 2 ≠ 0 := by
      have := hq.two_le; omega
    have hub_dvd_qm1_half : orderOf ub ∣ (q - 1) / 2 := by
      rw [← Nat.factorization_le_iff_dvd (orderOf_pos ub).ne' hqm1_half_ne]
      intro ℓ
      by_cases hℓ : ℓ = 2
      · subst hℓ
        have hq2 : (q - 1).factorization 2 = ((q - 1) / 2).factorization 2 + 1 := by
          conv_lhs => rw [← hq_even]
          rw [Nat.factorization_mul (by decide) hqm1_half_ne, Finsupp.add_apply,
              Nat.Prime.factorization_self Nat.prime_two]
          omega
        omega
      · have hle_all := (Nat.factorization_le_iff_dvd (orderOf_pos ub).ne' hqm1_ne).mpr hub_dvd_qm1 ℓ
        have h2ℓ : (2 : ℕ).factorization ℓ = 0 := by
          rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hℓ]
        rw [← hq_even, Nat.factorization_mul (by decide) hqm1_half_ne, Finsupp.add_apply, h2ℓ, zero_add] at hle_all
        exact hle_all
    have hub_sq : IsSquare (b : ZMod q) := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
      have hg_ord : orderOf g = q - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hq]
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg ub)
      have hord_pos : (0 : ℤ) < (orderOf g : ℤ) := by exact_mod_cast orderOf_pos g
      set t : ℕ := (m % (orderOf g : ℤ)).toNat
      have ht : g ^ t = ub := by
        have hnonneg : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m hord_pos.ne'
        have htm : (t : ℤ) = m % (orderOf g : ℤ) := Int.toNat_of_nonneg hnonneg
        rw [← zpow_natCast, htm, zpow_mod_orderOf, hm]
      have hub_half_one : ub ^ ((q - 1) / 2) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hub_dvd_qm1_half
      have hgt : g ^ (t * ((q - 1) / 2)) = 1 := by
        rw [pow_mul, ht]; exact hub_half_one
      have hdvd_mul : q - 1 ∣ t * ((q - 1) / 2) := by
        have h1 : orderOf g ∣ t * ((q - 1) / 2) := orderOf_dvd_of_pow_eq_one hgt
        rwa [hg_ord] at h1
      have h2t : 2 ∣ t := by
        rw [← hq_even] at hdvd_mul
        have hpos : 0 < (q - 1) / 2 := Nat.pos_of_ne_zero hqm1_half_ne
        exact (Nat.mul_dvd_mul_iff_right hpos).mp (by simpa [mul_comm] using hdvd_mul)
      obtain ⟨s, hs⟩ := h2t
      refine ⟨((g ^ s : (ZMod q)ˣ) : ZMod q), ?_⟩
      have heq : ub = (g ^ s) * (g ^ s) := by rw [← ht, hs, two_mul, pow_add]
      simpa [ub] using congrArg Units.val heq
    have he1 : 1 ≤ k.factorization q :=
      (hq.dvd_iff_one_le_factorization hk0).mp hq_dvd
    exact hensel_lift_square hq hq_odd hb_ndvd hub_sq (k.factorization q) he1
  have hprod : ∏ q ∈ k.primeFactors, q ^ (k.factorization q) = k :=
    Nat.prod_factorization_pow_eq_self hk0
  have hsq_prod : IsSquare (b : ZMod (∏ q ∈ k.primeFactors, q ^ (k.factorization q))) := by
    apply isSquare_crt_prod
    · intro p hp q hq hne
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _
    · exact hsq_pp
  exact hprod ▸ hsq_prod

private def modPowAux (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | fuel + 1 =>
    if e = 0 then 1 % m
    else
      let half := modPowAux b (e / 2) m fuel
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * b) % m

private def modPow (b e m : ℕ) : ℕ := modPowAux b e m 10

private lemma modPowAux_eq (b m : ℕ) : ∀ fuel e : ℕ, e < 2 ^ fuel → modPowAux b e m fuel = b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0; simp [modPowAux]
  | succ fuel ih =>
    intro e he
    simp only [modPowAux]
    split_ifs with h0 heven
    · simp [h0]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih (e / 2) hlt]
      have he2 : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [he2, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      rw [ih (e / 2) hlt]
      have he2 : e = e / 2 + e / 2 + 1 := by omega
      conv_rhs => rw [he2, pow_succ, pow_add]
      simp only [Nat.mul_mod, Nat.mod_mod]

private lemma modPow_eq (b e m : ℕ) (he : e < 1024) : modPow b e m = b ^ e % m :=
  modPowAux_eq b m 10 e he

private def hasSmallFactor (k : ℕ) : Bool :=
  (List.range 20).any fun d => 2 ≤ d && d < k && k % d == 0

private lemma not_prime_of_hasSmallFactor {k : ℕ} (h : hasSmallFactor k = true) : ¬ k.Prime := by
  unfold hasSmallFactor at h
  rw [List.any_eq_true] at h
  obtain ⟨d, _, hd⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  intro hp
  have hdvd : d ∣ k := Nat.dvd_of_mod_eq_zero hd.2
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

private lemma prime_of_not_hasSmallFactor {k : ℕ} (hk2 : 2 ≤ k) (hk341 : k < 341)
    (h : hasSmallFactor k = false) : k.Prime := by
  rw [Nat.prime_def_lt']
  refine ⟨hk2, fun m hm2 hmlt hdvd => ?_⟩
  by_cases hm20 : m < 20
  · unfold hasSmallFactor at h
    rw [List.any_eq_false] at h
    have hmem : m ∈ List.range 20 := List.mem_range.mpr hm20
    have := h m hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and] at this
    exact this ⟨hm2, hmlt⟩ (Nat.mod_eq_zero_of_dvd hdvd)
  · obtain ⟨q, hq⟩ := hdvd
    have hq20 : q < 20 := by nlinarith
    have hq2 : 2 ≤ q := by nlinarith
    have hqlt : q < k := by nlinarith
    unfold hasSmallFactor at h
    rw [List.any_eq_false] at h
    have hmem : q ∈ List.range 20 := List.mem_range.mpr hq20
    have := h q hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and] at this
    exact this ⟨hq2, hqlt⟩ (Nat.mod_eq_zero_of_dvd ⟨m, by rw [mul_comm]; exact hq⟩)

private def checkCand (k : ℕ) : Bool :=
  !(decide (1 < k) && decide (k % 2 = 1) && hasSmallFactor k &&
    decide (modPow 2 ((k - 1) / 2) k = 1))

private lemma checkCand_chunk0 : (List.range 90).all (fun i => checkCand i) = true := by decide
private lemma checkCand_chunk1 : (List.range 90).all (fun i => checkCand (i + 90)) = true := by decide
private lemma checkCand_chunk2 : (List.range 90).all (fun i => checkCand (i + 180)) = true := by decide
private lemma checkCand_chunk3 : (List.range 71).all (fun i => checkCand (i + 270)) = true := by decide

private lemma checkCand_lt_341 {k : ℕ} (hk : k < 341) : checkCand k = true := by
  by_cases h0 : k < 90
  · exact List.all_eq_true.mp checkCand_chunk0 k (List.mem_range.mpr h0)
  · by_cases h1 : k < 180
    · have := List.all_eq_true.mp checkCand_chunk1 (k - 90) (List.mem_range.mpr (by omega))
      rwa [show k - 90 + 90 = k by omega] at this
    · by_cases h2 : k < 270
      · have := List.all_eq_true.mp checkCand_chunk2 (k - 180) (List.mem_range.mpr (by omega))
        rwa [show k - 180 + 180 = k by omega] at this
      · have := List.all_eq_true.mp checkCand_chunk3 (k - 270) (List.mem_range.mpr (by omega))
        rwa [show k - 270 + 270 = k by omega] at this

private lemma two_lt_nth_prime {n : ℕ} (hn : 2 ≤ n) : 2 < Nat.nth Nat.Prime (n - 1) := by
  have h0 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
  rw [← h0]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)

theorem solve :
    (∀ n k : ℕ, 2 ≤ n → OMA.S_oeis_a309285.IsCandidate n k →
      let p := Nat.nth Nat.Prime (n - 1)
      IsSquare (p : ZMod k) ∧ ∀ q : ℕ, q.Prime → q < p → ¬ IsSquare (q : ZMod k)) ∧
    (OMA.S_oeis_a309285.IsCandidate 1 341 ∧
      (∀ k : ℕ, k < 341 → ¬ OMA.S_oeis_a309285.IsCandidate 1 k) ∧
      ¬ IsSquare (2 : ZMod 341)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n k hn hcand
    rcases hcand with ⟨hk1, hodd, _, hone, hnegs⟩
    dsimp only
    have h2lt : 2 < Nat.nth Nat.Prime (n - 1) := two_lt_nth_prime hn
    have h2neg : (2 : ZMod k) ^ ((k - 1) / 2) = -1 := hnegs 2 Nat.prime_two h2lt
    refine ⟨isSquare_of_pow_eq_one_and_exists_neg_one hk1 hodd h2neg hone, ?_⟩
    intro q hq hqlt
    exact not_isSquare_of_pow_eq_neg_one hk1 hodd (hnegs q hq hqlt)
  · unfold OMA.S_oeis_a309285.IsCandidate
    dsimp only
    rw [Nat.sub_self, Nat.nth_prime_zero_eq_two]
    refine ⟨by decide, ⟨170, by norm_num⟩, ?_, ?_, ?_⟩
    · intro hp
      have h11 : 11 ∣ 341 := by decide
      rcases hp.eq_one_or_self_of_dvd 11 h11 with h | h <;> omega
    · have hpow : (2 : ZMod 341) ^ 170 = 1 := by
        have h10 : (2 : ZMod 341) ^ 10 = 1 := by decide
        calc (2 : ZMod 341) ^ 170 = ((2 : ZMod 341) ^ 10) ^ 17 := by ring
          _ = 1 ^ 17 := by rw [h10]
          _ = 1 := one_pow 17
      exact hpow
    · intro q hq hqlt
      have := hq.two_le
      omega
  · intro k hklt hcand
    unfold OMA.S_oeis_a309285.IsCandidate at hcand
    dsimp only at hcand
    rw [Nat.sub_self, Nat.nth_prime_zero_eq_two] at hcand
    rcases hcand with ⟨hk1, hodd, hnotp, hpow, _⟩
    have hodd_mod : k % 2 = 1 := by obtain ⟨m, rfl⟩ := hodd; omega
    have hsf : hasSmallFactor k = true := by
      cases h : hasSmallFactor k
      · exact (hnotp (prime_of_not_hasSmallFactor (by omega) hklt h)).elim
      · rfl
    have hmp : modPow 2 ((k - 1) / 2) k = 1 := by
      rw [modPow_eq 2 ((k - 1) / 2) k (by omega)]
      have : Fact (1 < k) := ⟨hk1⟩
      have hval := congrArg ZMod.val hpow
      rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    have hall := checkCand_lt_341 hklt
    unfold checkCand at hall
    simp [hk1, hodd_mod, hsf, hmp] at hall
  · rintro ⟨x, hx⟩
    let f : ZMod 341 →+* ZMod 11 := ZMod.castHom (by decide : 11 ∣ 341) (ZMod 11)
    have h11 : (2 : ZMod 11) = f x * f x := by
      have h := congrArg f hx
      simpa [f, map_mul, map_ofNat] using h
    have hno : ¬ ∃ y : ZMod 11, (2 : ZMod 11) = y * y := by decide
    exact hno ⟨f x, h11⟩

end A309285Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a309285.main :=
  A309285Proof.solve
