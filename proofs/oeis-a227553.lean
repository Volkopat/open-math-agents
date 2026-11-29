import OMAStatements.S_oeis_a227553
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a227553

open OMA.S_oeis_a227553

/-! ### Part 1: Small powers of 2 (`s = 1`, `s = 2`) -/

private lemma a227553_two : a227553 2 = 4 := by
  unfold a227553
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

private lemma a227553_four : a227553 4 = 8 := by
  unfold a227553
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-! ### Part 2: Powers of 2 (`s ≥ 3`) -/

/-- For `e ≥ 3`, the square roots of `1` in `(ZMod (2^e))ˣ` have cardinality 4. -/
private lemma card_ker_sq_two_pow (e : ℕ) (he : 3 ≤ e) :
    Nat.card (powMonoidHom (α := (ZMod (2 ^ e))ˣ) 2).ker = 4 := by
  have : NeZero (2 ^ e) := ⟨pow_ne_zero e (by decide)⟩
  set M := 2 ^ e
  have hM_gt1 : 1 < M := one_lt_pow₀ (by decide) (by omega)
  have : Fact (1 < M) := ⟨hM_gt1⟩
  set H := 2 ^ (e - 1)
  have hM : M = 2 * H := by
    change 2 ^ e = 2 * 2 ^ (e - 1)
    rw [← pow_succ', show e - 1 + 1 = e by omega]
  have hH_ge4 : 4 ≤ H := by
    change 4 ≤ 2 ^ (e - 1)
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  set S : Finset ℕ := {1, H - 1, H + 1, M - 1}
  have hScard : S.card = 4 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> omega
  have heq : (powMonoidHom (α := (ZMod (2 ^ e))ˣ) 2).ker ≃ {x : ℕ // x ∈ S} := by
    refine Equiv.ofBijective
      (fun u => ⟨((u.1 : (ZMod M)ˣ) : ZMod M).val, ?_⟩) ⟨?_, ?_⟩
    · have hsq : ((u.1 : (ZMod M)ˣ) : ZMod M) ^ 2 = 1 := by
        have hmem := u.2
        rw [MonoidHom.mem_ker, powMonoidHom_apply] at hmem
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hmem
      set x := ((u.1 : (ZMod M)ˣ) : ZMod M).val
      have hxlt : x < M := ZMod.val_lt _
      have hx_zmod : (x : ZMod M) ^ 2 = 1 := by simpa [x] using hsq
      have hx_pos : 1 ≤ x := by
        by_contra h0
        have hx0 : x = 0 := by omega
        rw [hx0] at hx_zmod; simp at hx_zmod
      have hpos_sq : 1 ≤ x ^ 2 := by nlinarith
      have hdvd : M ∣ x ^ 2 - 1 := by
        have h0 : ((x ^ 2 : ℕ) : ZMod M) = (1 : ZMod M) := by simpa [Nat.cast_pow] using hx_zmod
        have hsub0 : ((x ^ 2 - 1 : ℕ) : ZMod M) = 0 := by
          rw [Nat.cast_sub hpos_sq, h0, Nat.cast_one, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ M).mp hsub0
      have hfac : x ^ 2 - 1 = (x - 1) * (x + 1) := by zify [hpos_sq, hx_pos]; ring
      rw [hfac] at hdvd
      have hx_odd : x % 2 = 1 := by
        have h2dvd : 2 ∣ (x - 1) * (x + 1) := dvd_trans ⟨H, hM⟩ hdvd
        rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2dvd with h1 | h1 <;> omega
      have hdiv_or : H ∣ (x - 1) ∨ H ∣ (x + 1) := by
        by_cases h4 : 4 ∣ (x - 1)
        · left
          have h2dvd_p : 2 ∣ (x + 1) := by omega
          rcases h2dvd_p with ⟨q, hq⟩
          have hq_odd : Odd q := by rw [Nat.odd_iff]; omega
          have hcopq : Nat.Coprime H q := (Nat.coprime_two_left.mpr hq_odd).pow_left (e - 1)
          have hH_dvd : H ∣ (x - 1) * q := by
            rw [hM, hq, show (x - 1) * (2 * q) = 2 * ((x - 1) * q) by ring] at hdvd
            exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd
          exact hcopq.dvd_of_dvd_mul_right hH_dvd
        · right
          have h2dvd_m : 2 ∣ (x - 1) := by omega
          rcases h2dvd_m with ⟨q, hq⟩
          have hq_odd : Odd q := by rw [Nat.odd_iff]; omega
          have hcopq : Nat.Coprime H q := (Nat.coprime_two_left.mpr hq_odd).pow_left (e - 1)
          have hH_dvd : H ∣ q * (x + 1) := by
            rw [hM, hq, show 2 * q * (x + 1) = 2 * (q * (x + 1)) by ring] at hdvd
            exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp hdvd
          exact hcopq.dvd_of_dvd_mul_left hH_dvd
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases hdiv_or with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hxm1 : x - 1 < 2 * H := by omega
        have ht_lt : t < 2 := by nlinarith
        have hcases : t = 0 ∨ t = 1 := by omega
        rcases hcases with rfl | rfl <;> omega
      · have hxp1 : x + 1 ≤ 2 * H := by omega
        have ht_le : t ≤ 2 := by nlinarith
        have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> omega
    · intro u1 u2 hval
      ext1; apply Units.ext; apply ZMod.val_injective M
      exact congrArg Subtype.val hval
    · rintro ⟨x, hx⟩
      have hxlt : x < M := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx; omega
      have hxsq : (x : ZMod M) ^ 2 = 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        have hM_z : (M : ZMod M) = 0 := ZMod.natCast_self M
        have h2H_z : (2 : ZMod M) * (H : ZMod M) = 0 := by
          change ((2 : ℕ) : ZMod M) * (H : ZMod M) = 0
          rw [← Nat.cast_mul, ← hM, hM_z]
        have hH2_z : (H : ZMod M) ^ 2 = 0 := by
          have hdvd : M ∣ H ^ 2 := by
            rw [hM]
            refine ⟨2 ^ (e - 2), ?_⟩
            change (2 ^ (e - 1)) ^ 2 = 2 * 2 ^ (e - 1) * 2 ^ (e - 2)
            rw [sq, show 2 * 2 ^ (e - 1) * 2 ^ (e - 2) = 2 ^ (e - 1) * (2 * 2 ^ (e - 2)) by ring]
            congr 1; rw [← pow_succ', show e - 2 + 1 = e - 1 by omega]
          simpa [Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (H ^ 2) M).mpr hdvd
        rcases hx with rfl | rfl | rfl | rfl
        · simp
        · rw [Nat.cast_sub (by omega : 1 ≤ H), Nat.cast_one]
          calc ((H : ZMod M) - 1) ^ 2 = (H : ZMod M) ^ 2 - (2 * (H : ZMod M)) + 1 := by ring
            _ = 1 := by rw [hH2_z, h2H_z]; ring
        · rw [Nat.cast_add, Nat.cast_one]
          calc ((H : ZMod M) + 1) ^ 2 = (H : ZMod M) ^ 2 + (2 * (H : ZMod M)) + 1 := by ring
            _ = 1 := by rw [hH2_z, h2H_z]; ring
        · rw [Nat.cast_sub (by omega : 1 ≤ M), hM_z, Nat.cast_one]; ring
      let u : (ZMod M)ˣ := ⟨(x : ZMod M), (x : ZMod M), by simpa [sq] using hxsq, by simpa [sq] using hxsq⟩
      have hu_mem : u ∈ (powMonoidHom (α := (ZMod M)ˣ) 2).ker := by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]; apply Units.ext; simpa [u] using hxsq
      refine ⟨⟨u, hu_mem⟩, ?_⟩
      ext1; change (x : ZMod M).val = x
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]

/-- Hensel lifting for `x^2 ≡ c (mod 2^s)` when `c ≡ 1 (mod 8)` and `s ≥ 3`. -/
private lemma exists_sq_mod_two_pow (c : ℕ) (hc : c % 8 = 1) :
    ∀ s : ℕ, 3 ≤ s → ∃ x : ℕ, x % 2 = 1 ∧ (x : ZMod (2 ^ s)) ^ 2 = (c : ZMod (2 ^ s)) := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs3 : s = 2
    · subst hs3
      refine ⟨1, by decide, ?_⟩
      rw [Nat.cast_one, one_pow]
      change ((1 : ℕ) : ZMod 8) = (c : ZMod 8)
      rw [ZMod.natCast_eq_natCast_iff']
      omega
    · rcases ih (by omega) with ⟨x, hxodd, hxeq⟩
      have hdiff : ((2 ^ s : ℕ) : ℤ) ∣ (x : ℤ) ^ 2 - (c : ℤ) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((x : ℤ) ^ 2 - (c : ℤ)) (2 ^ s)).mp
        push_cast; rw [hxeq, sub_self]
      rcases hdiff with ⟨q, hq⟩
      by_cases hqev : 2 ∣ q
      · rcases hqev with ⟨q', rfl⟩
        refine ⟨x, hxodd, ?_⟩
        have hdiv : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ (x : ℤ) ^ 2 - (c : ℤ) := by
          refine ⟨q', ?_⟩
          rw [hq, pow_succ]; push_cast; ring
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x : ℤ) ^ 2 - (c : ℤ)) (2 ^ (s + 1))).mpr hdiv
        push_cast at h0
        exact sub_eq_zero.mp h0
      · refine ⟨x + 2 ^ (s - 1), ?_, ?_⟩
        · have h2dvd : 2 ∣ 2 ^ (s - 1) := dvd_pow_self 2 (by omega)
          omega
        · have hdiv : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ ((x + 2 ^ (s - 1) : ℕ) : ℤ) ^ 2 - (c : ℤ) := by
            have hpow1 : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
              rw [← pow_succ', show s - 1 + 1 = s by omega]
            have hpow2 : ((2 : ℤ) ^ (s - 1)) ^ 2 = (2 : ℤ) ^ s * (2 : ℤ) ^ (s - 2) := by
              rw [sq, ← pow_add, ← pow_add]; congr 1; omega
            have hqz : (x : ℤ) ^ 2 - (c : ℤ) = (2 : ℤ) ^ s * q := by push_cast at hq; exact hq
            have hsum : ((x + 2 ^ (s - 1) : ℕ) : ℤ) ^ 2 - (c : ℤ) =
                (2 : ℤ) ^ s * (q + (x : ℤ) + (2 : ℤ) ^ (s - 2)) := by
              push_cast
              calc ((x : ℤ) + 2 ^ (s - 1)) ^ 2 - c
                  = ((x : ℤ) ^ 2 - c) + 2 * (2 : ℤ) ^ (s - 1) * x + ((2 : ℤ) ^ (s - 1)) ^ 2 := by ring
                _ = (2 : ℤ) ^ s * q + (2 : ℤ) ^ s * x + (2 : ℤ) ^ s * (2 : ℤ) ^ (s - 2) := by
                    rw [hqz, hpow2, ← hpow1]
                _ = (2 : ℤ) ^ s * (q + x + (2 : ℤ) ^ (s - 2)) := by ring
            have h2s2 : (2 : ℤ) ∣ (2 : ℤ) ^ (s - 2) := dvd_pow_self 2 (by omega)
            have heven : (2 : ℤ) ∣ q + (x : ℤ) + (2 : ℤ) ^ (s - 2) := by
              rcases h2s2 with ⟨u, hu⟩
              rw [hu]; omega
            rcases heven with ⟨t, ht⟩
            refine ⟨t, ?_⟩
            rw [hsum, ht, pow_succ]; push_cast; ring
          have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd
            (((x + 2 ^ (s - 1) : ℕ) : ℤ) ^ 2 - (c : ℤ)) (2 ^ (s + 1))).mpr hdiv
          push_cast at h0
          have h1 := sub_eq_zero.mp h0
          push_cast
          exact h1

/-- For `s ≥ 3` and `c : ZMod (2^s)` with `c.val % 8 = 1`, there are exactly 4 square roots of `c`. -/
private lemma card_sq_roots_two_pow (s : ℕ) (hs : 3 ≤ s) (c : ZMod (2 ^ s)) (hc : c.val % 8 = 1) :
    Nat.card {x : ZMod (2 ^ s) // x ^ 2 = c} = 4 := by
  have : NeZero (2 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  rcases exists_sq_mod_two_pow c.val hc s hs with ⟨x0, hx0_odd, hx0_sq⟩
  have hc_cast : (c.val : ZMod (2 ^ s)) = c := ZMod.natCast_zmod_val c
  rw [hc_cast] at hx0_sq
  have hx0_unit : IsUnit (x0 : ZMod (2 ^ s)) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hx0_odd)).pow_right s)
  rcases hx0_unit with ⟨u0, hu0⟩
  have hu0_sq : (u0 : ZMod (2 ^ s)) ^ 2 = c := by rw [hu0]; exact hx0_sq
  have heq : {x : ZMod (2 ^ s) // x ^ 2 = c} ≃ (powMonoidHom (α := (ZMod (2 ^ s))ˣ) 2).ker := by
    refine Equiv.ofBijective
      (fun x => by
        have hx_unit : IsUnit x.1 := by
          have hc_unit : IsUnit c := hu0_sq ▸ (u0 ^ 2).isUnit
          rw [← x.2, sq] at hc_unit
          exact isUnit_of_mul_isUnit_left hc_unit
        let u := hx_unit.unit
        refine ⟨u * u0⁻¹, ?_⟩
        rw [MonoidHom.mem_ker, powMonoidHom_apply]
        apply Units.ext
        have hu_sq : (u : ZMod (2 ^ s)) ^ 2 = c := by
          have : (u : ZMod (2 ^ s)) = x.1 := IsUnit.unit_spec hx_unit
          rw [this]; exact x.2
        have h1 : ((u * u0⁻¹ : (ZMod (2 ^ s))ˣ) : ZMod (2 ^ s)) ^ 2 =
            (u : ZMod (2 ^ s)) ^ 2 * ((u0⁻¹ : (ZMod (2 ^ s))ˣ) : ZMod (2 ^ s)) ^ 2 := by
          rw [Units.val_mul, mul_pow]
        rw [Units.val_pow_eq_pow_val, Units.val_one, h1, hu_sq, ← hu0_sq, ← mul_pow,
            ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow])
      ⟨?_, ?_⟩
    · intro x1 x2 h
      have h1 : (IsUnit.unit (by
          have hc_unit : IsUnit c := hu0_sq ▸ (u0 ^ 2).isUnit
          rw [← x1.2, sq] at hc_unit; exact isUnit_of_mul_isUnit_left hc_unit)) * u0⁻¹ =
        (IsUnit.unit (by
          have hc_unit : IsUnit c := hu0_sq ▸ (u0 ^ 2).isUnit
          rw [← x2.2, sq] at hc_unit; exact isUnit_of_mul_isUnit_left hc_unit)) * u0⁻¹ :=
        congrArg Subtype.val h
      have h2 := mul_right_cancel h1
      have h3 := congrArg Units.val h2
      simp only [IsUnit.unit_spec] at h3
      exact Subtype.ext h3
    · rintro ⟨w, hw⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply] at hw
      have hsq : ((w * u0 : (ZMod (2 ^ s))ˣ) : ZMod (2 ^ s)) ^ 2 = c := by
        rw [Units.val_mul, mul_pow, ← Units.val_pow_eq_pow_val, hw, Units.val_one, one_mul, hu0_sq]
      refine ⟨⟨((w * u0 : (ZMod (2 ^ s))ˣ) : ZMod (2 ^ s)), hsq⟩, ?_⟩
      ext1
      apply Units.ext
      simp only [Units.val_mul]
      rw [IsUnit.unit_spec, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [Nat.card_congr heq, card_ker_sq_two_pow s hs]

private lemma a227553_two_pow_ge3 (s : ℕ) (hs : 3 ≤ s) :
    a227553 (2 ^ s) = 2 ^ (2 * s - 1) := by
  have : NeZero (2 ^ s) := ⟨pow_ne_zero s (by decide)⟩
  have h8dvd : 8 ∣ 2 ^ s := by
    rw [show (8 : ℕ) = 2 ^ 3 by decide]; exact Nat.pow_dvd_pow 2 hs
  have h4dvd : 4 ∣ 2 ^ s := dvd_trans (by decide) h8dvd
  -- Necessary and sufficient condition on (y, z) for 1 + y^2 + z^2 to be a square mod 2^s:
  -- y.val % 2 = 0 ∧ y.val % 4 = z.val % 4
  have hgood_mod8 : ∀ y z : ZMod (2 ^ s),
      ((1 + y ^ 2 + z ^ 2 : ZMod (2 ^ s)).val % 8 = 1) ↔
        (y.val % 2 = 0 ∧ y.val % 4 = z.val % 4) := by
    intro y z
    have hval : (1 + y ^ 2 + z ^ 2 : ZMod (2 ^ s)).val % 8 = (1 + y.val ^ 2 + z.val ^ 2) % 8 := by
      have hcast : ((1 + y.val ^ 2 + z.val ^ 2 : ℕ) : ZMod (2 ^ s)) = 1 + y ^ 2 + z ^ 2 := by
        simp [Nat.cast_add, Nat.cast_pow]
      rw [← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8dvd]
    rw [hval]
    have hy4 : (y.val % 4) < 4 := Nat.mod_lt _ (by decide)
    have hz4 : (z.val % 4) < 4 := Nat.mod_lt _ (by decide)
    have hsq_mod8 : ∀ a : ℕ, a ^ 2 % 8 = (a % 4) ^ 2 % 8 := fun a => by
      have h1 : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
      conv_lhs => rw [h1]
      have h2 : (4 * (a / 4) + a % 4) ^ 2 = 8 * (2 * (a / 4) ^ 2 + (a / 4) * (a % 4)) + (a % 4) ^ 2 := by ring
      rw [h2, Nat.mul_add_mod]
    have hsum8 : (1 + y.val ^ 2 + z.val ^ 2) % 8 = (1 + (y.val % 4) ^ 2 % 8 + (z.val % 4) ^ 2 % 8) % 8 := by
      rw [← hsq_mod8 y.val, ← hsq_mod8 z.val]
      omega
    rw [hsum8]
    rcases (show y.val % 4 = 0 ∨ y.val % 4 = 1 ∨ y.val % 4 = 2 ∨ y.val % 4 = 3 by omega) with hy | hy | hy | hy <;>
    rcases (show z.val % 4 = 0 ∨ z.val % 4 = 1 ∨ z.val % 4 = 2 ∨ z.val % 4 = 3 by omega) with hz | hz | hz | hz <;>
    simp [hy, hz] <;> omega
  have hsq_mod8_vals : ∀ x : ZMod (2 ^ s), (x ^ 2).val % 8 = 0 ∨ (x ^ 2).val % 8 = 1 ∨ (x ^ 2).val % 8 = 4 := by
    intro x
    have hcast : ((x.val ^ 2 : ℕ) : ZMod (2 ^ s)) = x ^ 2 := by
      simp [Nat.cast_pow]
    rw [← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8dvd]
    have hx4 : x.val = 4 * (x.val / 4) + x.val % 4 := (Nat.div_add_mod x.val 4).symm
    have hsq : x.val ^ 2 % 8 = (x.val % 4) ^ 2 % 8 := by
      conv_lhs => rw [hx4]
      have h2 : (4 * (x.val / 4) + x.val % 4) ^ 2 =
          8 * (2 * (x.val / 4) ^ 2 + (x.val / 4) * (x.val % 4)) + (x.val % 4) ^ 2 := by ring
      rw [h2, Nat.mul_add_mod]
    rw [hsq]
    rcases (show x.val % 4 = 0 ∨ x.val % 4 = 1 ∨ x.val % 4 = 2 ∨ x.val % 4 = 3 by omega) with hx | hx | hx | hx <;>
    simp [hx]
  have hmust_good : ∀ x y z : ZMod (2 ^ s), x ^ 2 = 1 + y ^ 2 + z ^ 2 →
      (1 + y ^ 2 + z ^ 2 : ZMod (2 ^ s)).val % 8 = 1 := by
    intro x y z heq
    have hval : (1 + y ^ 2 + z ^ 2 : ZMod (2 ^ s)).val % 8 = (1 + y.val ^ 2 + z.val ^ 2) % 8 := by
      have hcast : ((1 + y.val ^ 2 + z.val ^ 2 : ℕ) : ZMod (2 ^ s)) = 1 + y ^ 2 + z ^ 2 := by
        simp [Nat.cast_add, Nat.cast_pow]
      rw [← hcast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8dvd]
    have h1 : (x ^ 2).val % 8 = (1 + y ^ 2 + z ^ 2 : ZMod (2 ^ s)).val % 8 := by rw [heq]
    have hy := hsq_mod8_vals y
    have hz := hsq_mod8_vals z
    have hx := hsq_mod8_vals x
    have hyv : (y ^ 2).val % 8 = y.val ^ 2 % 8 := by
      have hc : ((y.val ^ 2 : ℕ) : ZMod (2 ^ s)) = y ^ 2 := by simp [Nat.cast_pow]
      rw [← hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8dvd]
    have hzv : (z ^ 2).val % 8 = z.val ^ 2 % 8 := by
      have hc : ((z.val ^ 2 : ℕ) : ZMod (2 ^ s)) = z ^ 2 := by simp [Nat.cast_pow]
      rw [← hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h8dvd]
    rw [hyv] at hy; rw [hzv] at hz
    omega
  -- Fiberwise count over (y, z)
  unfold a227553
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set Sols := Finset.univ.filter (fun t : ZMod (2 ^ s) × ZMod (2 ^ s) × ZMod (2 ^ s) =>
    t.1 ^ 2 - t.2.1 ^ 2 - t.2.2 ^ 2 = 1)
  set GoodYZ := Finset.univ.filter (fun p : ZMod (2 ^ s) × ZMod (2 ^ s) =>
    p.1.val % 2 = 0 ∧ p.1.val % 4 = p.2.val % 4)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun t : ZMod (2 ^ s) × ZMod (2 ^ s) × ZMod (2 ^ s) => t.2)
    (s := Sols) (t := GoodYZ)
    (fun t ht => by
      simp only [Finset.mem_coe, Sols, GoodYZ, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have heq : t.1 ^ 2 = 1 + t.2.1 ^ 2 + t.2.2 ^ 2 := by linear_combination ht
      exact (hgood_mod8 t.2.1 t.2.2).mp (hmust_good t.1 t.2.1 t.2.2 heq))
  change Sols.card = 2 ^ (2 * s - 1)
  rw [hpart]
  have hfib : ∀ p ∈ GoodYZ, (Sols.filter (fun t => t.2 = p)).card = 4 := by
    intro p hp
    simp only [GoodYZ, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hc : (1 + p.1 ^ 2 + p.2 ^ 2 : ZMod (2 ^ s)).val % 8 = 1 := (hgood_mod8 p.1 p.2).mpr hp
    have h4 := card_sq_roots_two_pow s hs (1 + p.1 ^ 2 + p.2 ^ 2) hc
    have heq : {t : ZMod (2 ^ s) × ZMod (2 ^ s) × ZMod (2 ^ s) // t ∈ Sols.filter (fun t => t.2 = p)} ≃
        {x : ZMod (2 ^ s) // x ^ 2 = 1 + p.1 ^ 2 + p.2 ^ 2} := by
      refine Equiv.ofBijective
        (fun t => ⟨t.1.1, by
          have ht := t.2
          simp only [Sols, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [ht.2] at ht
          linear_combination ht.1⟩)
        ⟨fun a b hab => by
          have ha := a.2; have hb := b.2
          simp only [Finset.mem_filter] at ha hb
          exact Subtype.ext (Prod.ext (congrArg Subtype.val hab) (ha.2.trans hb.2.symm)),
         fun x => ⟨⟨(x.1, p), by
          simp only [Sols, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by linear_combination x.2, trivial⟩⟩, rfl⟩⟩
    rw [← h4, ← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  -- Count GoodYZ = 2^(2s - 3)
  have hGoodCard : GoodYZ.card = 2 ^ (2 * s - 3) := by
    have hres : ∀ r : ℕ, r < 4 →
        (Finset.univ.filter (fun y : ZMod (2 ^ s) => y.val % 4 = r)).card = 2 ^ (s - 2) := by
      intro r hr
      have hM : 2 ^ s = 4 * 2 ^ (s - 2) := by
        calc 2 ^ s = 2 ^ (2 + (s - 2)) := by congr 1; omega
          _ = 4 * 2 ^ (s - 2) := by rw [pow_add]; norm_num
      have heq : {y : ZMod (2 ^ s) // y.val % 4 = r} ≃ Fin (2 ^ (s - 2)) := by
        refine Equiv.ofBijective
          (fun y => ⟨y.1.val / 4, by have := ZMod.val_lt y.1; omega⟩)
          ⟨fun a b hab => by
            have hdiv : a.1.val / 4 = b.1.val / 4 := congrArg Fin.val hab
            have hmod : a.1.val % 4 = b.1.val % 4 := a.2.trans b.2.symm
            exact Subtype.ext (ZMod.val_injective (2 ^ s) (by omega)),
           fun q => by
            have hlt : 4 * q.1 + r < 2 ^ s := by omega
            refine ⟨⟨((4 * q.1 + r : ℕ) : ZMod (2 ^ s)), ?_⟩, ?_⟩
            · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
            · apply Fin.ext; dsimp
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega⟩
      have hc := Nat.card_congr heq
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_fin] at hc
      exact hc
    set S0 := Finset.univ.filter (fun y : ZMod (2 ^ s) => y.val % 4 = 0)
    set S2 := Finset.univ.filter (fun y : ZMod (2 ^ s) => y.val % 4 = 2)
    have hEqSet : GoodYZ = S0 ×ˢ S0 ∪ S2 ×ˢ S2 := by
      ext ⟨y, z⟩
      simp only [GoodYZ, S0, S2, Finset.mem_filter, Finset.mem_univ, true_and,
                 Finset.mem_union, Finset.mem_product]
      omega
    have hDisj : Disjoint (S0 ×ˢ S0) (S2 ×ˢ S2) := by
      rw [Finset.disjoint_left]
      rintro ⟨y, z⟩ h1 h2
      simp only [S0, S2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [hEqSet, Finset.card_union_of_disjoint hDisj, Finset.card_product, Finset.card_product,
        hres 0 (by decide), hres 2 (by decide)]
    calc 2 ^ (s - 2) * 2 ^ (s - 2) + 2 ^ (s - 2) * 2 ^ (s - 2)
        = 2 * (2 ^ (s - 2) * 2 ^ (s - 2)) := by ring
      _ = 2 ^ (1 + ((s - 2) + (s - 2))) := by rw [pow_add, pow_add, pow_one]
      _ = 2 ^ (2 * s - 3) := by congr 1; omega
  rw [hGoodCard]
  calc 2 ^ (2 * s - 3) * 4 = 2 ^ (2 * s - 3) * 2 ^ 2 := by norm_num
    _ = 2 ^ (2 * s - 3 + 2) := (pow_add 2 _ _).symm
    _ = 2 ^ (2 * s - 1) := by congr 1; omega

/-! ### Part 3: Odd prime powers `p^s` (`p` odd prime, `s ≥ 1`) -/

/-- For odd prime `p` and `s ≥ 1`, `(x, y) ↦ (x - y, x + y)` reduces `x^2 - y^2 - z^2 = 1`
to `u * v = 1 + z^2`. -/
private lemma a227553_odd_eq_sum_mul (p s : ℕ) [NeZero (p ^ s)] (hp : p.Prime) (hp2 : p ≠ 2) :
    a227553 (p ^ s) =
      ∑ z : ZMod (p ^ s),
        (Finset.univ.filter (fun uv : ZMod (p ^ s) × ZMod (p ^ s) => uv.1 * uv.2 = 1 + z ^ 2)).card := by
  have h2unit : IsUnit (2 : ZMod (p ^ s)) := by
    have hcop : Nat.Coprime 2 (p ^ s) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)).pow_right s
    exact (ZMod.isUnit_iff_coprime 2 (p ^ s)).mpr hcop
  rcases h2unit with ⟨twoU, htwoU⟩
  have htwo_mul : (2 : ZMod (p ^ s)) * ((twoU⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) = 1 := by
    rw [← htwoU, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  set inv2 : ZMod (p ^ s) := ((twoU⁻¹ : (ZMod (p ^ s))ˣ) : ZMod (p ^ s))
  have h2inv : (2 : ZMod (p ^ s)) * inv2 = 1 := htwo_mul
  have heq : {t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) // t.1 ^ 2 - t.2.1 ^ 2 - t.2.2 ^ 2 = 1} ≃
      {t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) // t.1 * t.2.1 = 1 + t.2.2 ^ 2} :=
    { toFun := fun ⟨⟨x, y, z⟩, h⟩ => ⟨(x - y, x + y, z), by linear_combination h⟩
      invFun := fun ⟨⟨u, v, z⟩, h⟩ => ⟨(inv2 * (u + v), inv2 * (v - u), z), by
        have h1 : (inv2 * (u + v)) ^ 2 - (inv2 * (v - u)) ^ 2 = ((2 * inv2) ^ 2) * (u * v) := by ring
        rw [h1, h2inv, one_pow, one_mul, h]; ring⟩
      left_inv := fun ⟨⟨x, y, z⟩, _⟩ => by
        ext1
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · calc inv2 * ((x - y) + (x + y)) = (2 * inv2) * x := by ring
            _ = x := by rw [h2inv, one_mul]
        · calc inv2 * ((x + y) - (x - y)) = (2 * inv2) * y := by ring
            _ = y := by rw [h2inv, one_mul]
      right_inv := fun ⟨⟨u, v, z⟩, _⟩ => by
        ext1
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · calc inv2 * (u + v) - inv2 * (v - u) = (2 * inv2) * u := by ring
            _ = u := by rw [h2inv, one_mul]
        · calc inv2 * (u + v) + inv2 * (v - u) = (2 * inv2) * v := by ring
            _ = v := by rw [h2inv, one_mul] }
  unfold a227553
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set S := Finset.univ.filter (fun t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) => t.1 * t.2.1 = 1 + t.2.2 ^ 2)
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun t : ZMod (p ^ s) × ZMod (p ^ s) × ZMod (p ^ s) => t.2.2)
    (s := S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  change S.card = _
  rw [hpart]
  apply Finset.sum_congr rfl
  intro z _
  refine Finset.card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
  · intro t ht
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rw [ht.2] at ht; exact ht.1
  · intro t1 ht1 t2 ht2 hEq
    simp only [Finset.mem_filter] at ht1 ht2
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    exact Prod.ext h1 (Prod.ext h2 (ht1.2.trans ht2.2.symm))
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
    exact ⟨(uv.1, uv.2, z), by simp [S, huv], rfl⟩

/-- Exact count of solutions `(u, v) ∈ (ZMod (p^s))^2` to `u * v = c`. -/
private lemma card_mul_eq_zmod_prime_pow (p s : ℕ) [NeZero (p ^ s)] (hp : p.Prime) (hs : 1 ≤ s) (c : ZMod (p ^ s)) :
    (Finset.univ.filter (fun uv : ZMod (p ^ s) × ZMod (p ^ s) => uv.1 * uv.2 = c)).card =
      (∑ j ∈ Finset.range s, if p ^ j ∣ c.val then (p - 1) * p ^ (s - 1) else 0) +
        (if c = 0 then p ^ s else 0) := by
  set All := Finset.univ.filter (fun uv : ZMod (p ^ s) × ZMod (p ^ s) => uv.1 * uv.2 = c)
  -- Partition All into u = 0 and u ≠ 0
  set A0 := All.filter (fun uv => uv.1 = 0)
  set Anz := All.filter (fun uv => uv.1 ≠ 0)
  have hsplit : All.card = Anz.card + A0.card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := All) (p := fun uv => uv.1 = 0)).symm
  have hA0 : A0.card = if c = 0 then p ^ s else 0 := by
    by_cases hc : c = 0
    · rw [if_pos hc]
      have hbij : A0.card = (Finset.univ : Finset (ZMod (p ^ s))).card := by
        refine Finset.card_bij (fun uv _ => uv.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a ha b hb h2
          simp only [A0, All, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Prod.ext (ha.2.trans hb.2.symm) h2
        · intro v _
          exact ⟨(0, v), by simp [A0, All, hc], rfl⟩
      rw [hbij, Finset.card_univ, ZMod.card]
    · rw [if_neg hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro uv huv
      simp only [A0, All, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      rw [huv.2, zero_mul] at huv
      exact hc huv.1.symm
  -- Partition Anz by j = padicValNat p uv.1.val ∈ Finset.range s
  have hpad_lt : ∀ u : ZMod (p ^ s), u ≠ 0 → padicValNat p u.val < s := by
    intro u hu
    have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h0 => hu ((ZMod.val_eq_zero u).mp h0))
    have hu_lt : u.val < p ^ s := ZMod.val_lt u
    by_contra hge
    have hdvd : p ^ s ∣ u.val :=
      dvd_trans (Nat.pow_dvd_pow p (by omega)) (pow_padicValNat_dvd (p := p) (n := u.val))
    have hle := Nat.le_of_dvd hu_pos hdvd
    omega
  have hAnz_part := Finset.card_eq_sum_card_fiberwise
    (f := fun uv : ZMod (p ^ s) × ZMod (p ^ s) => padicValNat p uv.1.val)
    (s := Anz) (t := Finset.range s)
    (fun uv huv => by
      simp only [Finset.mem_coe, Anz, Finset.mem_filter, Finset.mem_range] at huv ⊢
      exact hpad_lt uv.1 huv.2)
  have hfib : ∀ j ∈ Finset.range s,
      (Anz.filter (fun uv => padicValNat p uv.1.val = j)).card =
        if p ^ j ∣ c.val then (p - 1) * p ^ (s - 1) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have : Fact p.Prime := ⟨hp⟩
    set Fj := Anz.filter (fun uv => padicValNat p uv.1.val = j)
    -- Every uv ∈ Fj forces p^j ∣ c.val
    by_cases hdivc : p ^ j ∣ c.val
    · rw [if_pos hdivc]
      -- Further fiber Fj by u = uv.1 over Uj = {u : ZMod (p^s) | u ≠ 0 ∧ padicValNat p u.val = j}
      set Uj := Finset.univ.filter (fun u : ZMod (p ^ s) => u ≠ 0 ∧ padicValNat p u.val = j)
      have hFj_part := Finset.card_eq_sum_card_fiberwise
        (f := fun uv : ZMod (p ^ s) × ZMod (p ^ s) => uv.1)
        (s := Fj) (t := Uj)
        (fun uv huv => by
          simp only [Finset.mem_coe, Fj, Anz, Uj, Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
          exact ⟨huv.1.2, huv.2⟩)
      rw [hFj_part]
      -- For each u ∈ Uj, exactly p^j solutions v to u * v = c
      have hv_card : ∀ u ∈ Uj, (Fj.filter (fun uv => uv.1 = u)).card = p ^ j := by
        intro u hu
        simp only [Uj, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hu with ⟨hu_ne, hu_val⟩
        have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (fun h0 => hu_ne ((ZMod.val_eq_zero u).mp h0))
        have hpj_u : p ^ j ∣ u.val := hu_val ▸ pow_padicValNat_dvd
        rcases hpj_u with ⟨r, hr⟩
        have hndiv_r : ¬ p ∣ r := by
          intro hpr
          rcases hpr with ⟨r', rfl⟩
          have hdvd_succ : p ^ (j + 1) ∣ u.val := ⟨r', by rw [hr, pow_succ]; ring⟩
          have hle : j + 1 ≤ padicValNat p u.val :=
            (padicValNat_dvd_iff_le (Nat.ne_of_gt hu_pos)).mp hdvd_succ
          omega
        rcases hdivc with ⟨c', hc'⟩
        have : NeZero (p ^ (s - j)) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have hrunit : IsUnit (r : ZMod (p ^ (s - j))) := by
          rw [ZMod.isUnit_iff_coprime]
          exact (hp.coprime_iff_not_dvd.mpr hndiv_r).symm.pow_right (s - j)
        rcases hrunit with ⟨ru, hru⟩
        set v0 : ℕ := (((ru⁻¹ : (ZMod (p ^ (s - j)))ˣ) : ZMod (p ^ (s - j))) * (c' : ZMod (p ^ (s - j)))).val
        have hv0_lt : v0 < p ^ (s - j) := ZMod.val_lt _
        have hv0_cong : (r : ZMod (p ^ (s - j))) * (v0 : ZMod (p ^ (s - j))) = (c' : ZMod (p ^ (s - j))) := by
          have hv0_z : (v0 : ZMod (p ^ (s - j))) =
              ((ru⁻¹ : (ZMod (p ^ (s - j)))ˣ) : ZMod (p ^ (s - j))) * (c' : ZMod (p ^ (s - j))) :=
            ZMod.natCast_zmod_val _
          rw [hv0_z, ← hru, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        -- u * v = c ↔ v.val % p^(s - j) = v0
        have hps : p ^ s = p ^ j * p ^ (s - j) := by rw [← pow_add]; congr 1; omega
        have hiff_v : ∀ v : ZMod (p ^ s), u * v = c ↔ v.val % p ^ (s - j) = v0 := by
          intro v
          have huv_cast : u * v = ((u.val * v.val : ℕ) : ZMod (p ^ s)) := by
            simp [Nat.cast_mul]
          have hc_cast : c = (c.val : ZMod (p ^ s)) := (ZMod.natCast_zmod_val c).symm
          rw [huv_cast, hc_cast, ZMod.natCast_eq_natCast_iff', hr, hc']
          set vn := v.val
          rw [hps, mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
          have hcancel : (p ^ j * (r * vn % p ^ (s - j)) = p ^ j * (c' % p ^ (s - j))) ↔
              (r * vn % p ^ (s - j) = c' % p ^ (s - j)) :=
            ⟨Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos j), fun h => by rw [h]⟩
          rw [hcancel, ← ZMod.natCast_eq_natCast_iff', ← hv0_cong, Nat.cast_mul]
          constructor
          · intro h
            have h1 := congrArg (fun x => ((ru⁻¹ : (ZMod (p ^ (s - j)))ˣ) : ZMod (p ^ (s - j))) * x) h
            rw [← hru, ← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
                Units.val_one, one_mul, one_mul] at h1
            have h2 := congrArg ZMod.val h1
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv0_lt] at h2
            exact h2
          · intro h
            have hvz : (vn : ZMod (p ^ (s - j))) = (v0 : ZMod (p ^ (s - j))) := by
              rw [ZMod.natCast_eq_natCast_iff', h, Nat.mod_eq_of_lt hv0_lt]
            rw [hvz]
        -- Bijection {uv ∈ Fj | uv.1 = u} ≃ Fin (p^j) via uv ↦ uv.2.val / p^(s - j)
        have hbij : (Fj.filter (fun uv => uv.1 = u)).card = (Finset.univ : Finset (Fin (p ^ j))).card := by
          refine Finset.card_bij
            (fun uv huv => ⟨uv.2.val / p ^ (s - j), by
              have hlt : uv.2.val < p ^ j * p ^ (s - j) := hps ▸ ZMod.val_lt uv.2
              rw [mul_comm] at hlt
              exact Nat.div_lt_of_lt_mul hlt⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro a ha b hb hEq
            simp only [Fj, Anz, All, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have ha_mod : a.2.val % p ^ (s - j) = v0 := (hiff_v a.2).mp (ha.2 ▸ ha.1.1.1)
            have hb_mod : b.2.val % p ^ (s - j) = v0 := (hiff_v b.2).mp (hb.2 ▸ hb.1.1.1)
            have hdiv : a.2.val / p ^ (s - j) = b.2.val / p ^ (s - j) := congrArg Fin.val hEq
            have hv_eq : a.2.val = b.2.val := by
              rw [← Nat.div_add_mod a.2.val (p ^ (s - j)), ← Nat.div_add_mod b.2.val (p ^ (s - j)),
                  hdiv, ha_mod, hb_mod]
            exact Prod.ext (ha.2.trans hb.2.symm) (ZMod.val_injective (p ^ s) hv_eq)
          · intro q _
            have hlt : q.1 * p ^ (s - j) + v0 < p ^ s := by
              have h1 : (q.1 + 1) * p ^ (s - j) ≤ p ^ j * p ^ (s - j) :=
                Nat.mul_le_mul_right _ q.2
              nlinarith
            set v : ZMod (p ^ s) := ((q.1 * p ^ (s - j) + v0 : ℕ) : ZMod (p ^ s))
            have hv_val : v.val = q.1 * p ^ (s - j) + v0 := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            have hv_mod : v.val % p ^ (s - j) = v0 := by
              rw [hv_val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv0_lt]
            have huv : u * v = c := (hiff_v v).mpr hv_mod
            refine ⟨(u, v), by simp [Fj, Anz, All, huv, hu_ne, hu_val], ?_⟩
            apply Fin.ext; dsimp
            rw [hv_val, mul_comm q.1, Nat.mul_add_div (pow_pos hp.pos _), Nat.div_eq_of_lt hv0_lt, add_zero]
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl hv_card, Finset.sum_const, smul_eq_mul]
      -- Count Uj = (p - 1) * p^(s - j - 1)
      have hUj_card : Uj.card = (p - 1) * p ^ (s - j - 1) := by
        have : NeZero (p ^ (s - j)) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have hps : p ^ s = p ^ j * p ^ (s - j) := by rw [← pow_add]; congr 1; omega
        have heq : {u : ZMod (p ^ s) // u ∈ Uj} ≃ (ZMod (p ^ (s - j)))ˣ := by
          refine Equiv.ofBijective
            (fun u => by
              have hu := u.2
              simp only [Uj, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              have hu_pos : 0 < u.1.val := Nat.pos_of_ne_zero (fun h0 => hu.1 ((ZMod.val_eq_zero u.1).mp h0))
              have hpj : p ^ j ∣ u.1.val := hu.2 ▸ pow_padicValNat_dvd
              have hndiv : ¬ p ∣ u.1.val / p ^ j := by
                intro hd
                rcases hpj with ⟨r, hr⟩
                rw [hr, Nat.mul_div_cancel_left _ (pow_pos hp.pos j)] at hd
                rcases hd with ⟨r', rfl⟩
                have hdvd_succ : p ^ (j + 1) ∣ u.1.val := ⟨r', by rw [hr, pow_succ]; ring⟩
                have hle := (padicValNat_dvd_iff_le (Nat.ne_of_gt hu_pos)).mp hdvd_succ
                omega
              have hunit : IsUnit ((u.1.val / p ^ j : ℕ) : ZMod (p ^ (s - j))) := by
                rw [ZMod.isUnit_iff_coprime]
                exact (hp.coprime_iff_not_dvd.mpr hndiv).symm.pow_right (s - j)
              exact hunit.unit)
            ⟨?_, ?_⟩
          · intro a b hEq
            have ha := a.2; have hb := b.2
            simp only [Uj, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have h1 := congrArg Units.val hEq
            simp only [IsUnit.unit_spec] at h1
            have ha_lt : a.1.val / p ^ j < p ^ (s - j) :=
              Nat.div_lt_of_lt_mul (hps ▸ ZMod.val_lt a.1)
            have hb_lt : b.1.val / p ^ j < p ^ (s - j) :=
              Nat.div_lt_of_lt_mul (hps ▸ ZMod.val_lt b.1)
            have h2 := congrArg ZMod.val h1
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at h2
            have hpa : p ^ j ∣ a.1.val := ha.2 ▸ pow_padicValNat_dvd
            have hpb : p ^ j ∣ b.1.val := hb.2 ▸ pow_padicValNat_dvd
            have hval : a.1.val = b.1.val := by
              rw [← Nat.mul_div_cancel' hpa, ← Nat.mul_div_cancel' hpb, h2]
            exact Subtype.ext (ZMod.val_injective (p ^ s) hval)
          · intro w
            set r := (w : ZMod (p ^ (s - j))).val
            have hr_lt : r < p ^ (s - j) := ZMod.val_lt _
            have hcop_r : Nat.Coprime r (p ^ (s - j)) := by
              have hu : IsUnit (r : ZMod (p ^ (s - j))) := by
                rw [ZMod.natCast_zmod_val]; exact w.isUnit
              exact (ZMod.isUnit_iff_coprime r (p ^ (s - j))).mp hu
            have hndiv_r : ¬ p ∣ r := by
              intro hpr
              have hd : p ∣ Nat.gcd r (p ^ (s - j)) := Nat.dvd_gcd hpr (dvd_pow_self p (by omega))
              rw [hcop_r.gcd_eq_one] at hd
              exact hp.not_dvd_one hd
            have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h0 => hndiv_r (h0 ▸ dvd_zero p))
            have hlt : p ^ j * r < p ^ s := by rw [hps]; exact Nat.mul_lt_mul_of_pos_left hr_lt (pow_pos hp.pos j)
            set u : ZMod (p ^ s) := ((p ^ j * r : ℕ) : ZMod (p ^ s))
            have hu_val : u.val = p ^ j * r := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            have hu_ne : u ≠ 0 := by
              intro h0; have := (ZMod.val_eq_zero u).mpr h0; rw [hu_val] at this
              have := mul_pos (pow_pos hp.pos j) hr_pos; omega
            have hu_pad : padicValNat p u.val = j := by
              rw [hu_val, padicValNat.mul (pow_ne_zero j hp.ne_zero) (Nat.ne_of_gt hr_pos),
                  padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hndiv_r, add_zero]
            refine ⟨⟨u, by simp [Uj, hu_ne, hu_pad]⟩, ?_⟩
            apply Units.ext
            simp only [IsUnit.unit_spec, hu_val, Nat.mul_div_cancel_left _ (pow_pos hp.pos j)]
            exact ZMod.natCast_zmod_val (w : ZMod (p ^ (s - j)))
        have hc := Nat.card_congr heq
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
            ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega), mul_comm] at hc
        exact hc
      rw [hUj_card]
      calc (p - 1) * p ^ (s - j - 1) * p ^ j
          = (p - 1) * (p ^ (s - j - 1) * p ^ j) := by ring
        _ = (p - 1) * p ^ (s - j - 1 + j) := by rw [← pow_add]
        _ = (p - 1) * p ^ (s - 1) := by congr 2; omega
    · rw [if_neg hdivc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro uv huv
      simp only [Fj, Anz, All, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      have hpj_u : p ^ j ∣ uv.1.val := huv.2 ▸ pow_padicValNat_dvd
      have hcast : ((uv.1.val * uv.2.val : ℕ) : ZMod (p ^ s)) = c := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using huv.1.1
      have hmod : uv.1.val * uv.2.val % p ^ s = c.val := by
        rw [← ZMod.val_natCast, hcast]
      have hpj_s : p ^ j ∣ p ^ s := Nat.pow_dvd_pow p (by omega)
      have hpj_c : p ^ j ∣ c.val := by
        rw [← hmod]
        exact (Nat.dvd_mod_iff hpj_s).mpr (dvd_mul_of_dvd_left hpj_u _)
      exact hdivc hpj_c
  change All.card = _
  rw [hsplit, hAnz_part, hA0, Finset.sum_congr rfl hfib]

/-- For prime `p ≡ 1 (mod 4)` and `j ≥ 1`, there are exactly 2 solutions to `w^2 = -1` in `ZMod (p^j)`. -/
private lemma card_sq_eq_neg_one_prime_pow (p j : ℕ) [NeZero (p ^ j)] (hp : p.Prime) (hp1 : p % 4 = 1) (hj : 1 ≤ j) :
    (Finset.univ.filter (fun w : ZMod (p ^ j) => w ^ 2 = -1)).card = 2 := by
  have hp2 : p ≠ 2 := by omega
  -- Step 1: existence of a solution r mod p^j by Hensel lifting
  have hex : ∀ k : ℕ, 1 ≤ k → ∃ r : ZMod (p ^ k), r ^ 2 = -1 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        rw [zero_add, pow_one]
        have : Fact p.Prime := ⟨hp⟩
        have hsq := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
        rcases hsq with ⟨r, hr⟩
        exact ⟨r, by simpa [sq] using hr.symm⟩
      · rcases ih (by omega) with ⟨r0, hr0⟩
        have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
        have hdiv : p ^ k ∣ r0.val ^ 2 + 1 := by
          have h0 : ((r0.val ^ 2 + 1 : ℕ) : ZMod (p ^ k)) = 0 := by
            simp [Nat.cast_add, Nat.cast_pow, hr0]
          exact (ZMod.natCast_eq_zero_iff _ _).mp h0
        rcases hdiv with ⟨q, hq⟩
        have : Fact p.Prime := ⟨hp⟩
        have hndiv_2r : ¬ p ∣ 2 * r0.val := by
          intro hd
          rcases hp.dvd_mul.mp hd with h2 | hr
          · have := hp.two_le; have := Nat.le_of_dvd (by decide) h2; omega
          · have h1 : p ∣ r0.val ^ 2 := dvd_trans hr (dvd_pow_self _ (by decide))
            have h2 : p ∣ r0.val ^ 2 + 1 := dvd_trans (dvd_pow_self p hk0) ⟨q, hq⟩
            have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
            exact hp.not_dvd_one h3
        have h2r_ne : ((2 * r0.val : ℕ) : ZMod p) ≠ 0 := by
          intro h0; exact hndiv_2r ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        set t : ℕ := (-((q : ZMod p) * ((2 * r0.val : ℕ) : ZMod p)⁻¹)).val
        have ht_cong : ((q + 2 * r0.val * t : ℕ) : ZMod p) = 0 := by
          have htz : (t : ZMod p) = -((q : ZMod p) * ((2 * r0.val : ℕ) : ZMod p)⁻¹) :=
            ZMod.natCast_zmod_val _
          push_cast
          rw [htz]
          have hinv : ((2 : ZMod p) * (r0.val : ZMod p)) * ((2 * r0.val : ℕ) : ZMod p)⁻¹ = 1 := by
            push_cast at h2r_ne ⊢
            exact mul_inv_cancel₀ h2r_ne
          calc (q : ZMod p) + 2 * (r0.val : ZMod p) * -((q : ZMod p) * ((2 * r0.val : ℕ) : ZMod p)⁻¹)
              = (q : ZMod p) - (q : ZMod p) * ((2 * (r0.val : ZMod p)) * ((2 * r0.val : ℕ) : ZMod p)⁻¹) := by ring
            _ = (q : ZMod p) - (q : ZMod p) * 1 := by rw [hinv]
            _ = 0 := by ring
        have hp_dvd : p ∣ q + 2 * r0.val * t := (ZMod.natCast_eq_zero_iff _ p).mp ht_cong
        rcases hp_dvd with ⟨u, hu⟩
        refine ⟨((r0.val + t * p ^ k : ℕ) : ZMod (p ^ (k + 1))), ?_⟩
        have hdvd_next : p ^ (k + 1) ∣ (r0.val + t * p ^ k) ^ 2 + 1 := by
          refine ⟨u + t ^ 2 * p ^ (k - 1), ?_⟩
          have hpk2 : (p ^ k) ^ 2 = p ^ (k + 1) * p ^ (k - 1) := by
            rw [sq, ← pow_add, ← pow_add]; congr 1; omega
          calc (r0.val + t * p ^ k) ^ 2 + 1
              = (r0.val ^ 2 + 1) + 2 * r0.val * t * p ^ k + t ^ 2 * (p ^ k) ^ 2 := by ring
            _ = p ^ k * (q + 2 * r0.val * t) + t ^ 2 * (p ^ (k + 1) * p ^ (k - 1)) := by
                rw [hq, hpk2]; ring
            _ = p ^ k * (p * u) + p ^ (k + 1) * (t ^ 2 * p ^ (k - 1)) := by rw [hu]; ring
            _ = p ^ (k + 1) * (u + t ^ 2 * p ^ (k - 1)) := by rw [pow_succ]; ring
        have h0 : (((r0.val + t * p ^ k) ^ 2 + 1 : ℕ) : ZMod (p ^ (k + 1))) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_next
        have h0' : ((r0.val + t * p ^ k : ℕ) : ZMod (p ^ (k + 1))) ^ 2 + 1 = 0 := by
          simpa [Nat.cast_add, Nat.cast_pow] using h0
        exact eq_neg_of_add_eq_zero_left h0'
  -- Step 2: any solution w satisfies w = r ∨ w = -r, and r ≠ -r
  rcases hex j hj with ⟨r, hr⟩
  have h2r_unit : IsUnit (2 * r) := by
    have h2u : IsUnit (2 : ZMod (p ^ j)) :=
      (ZMod.isUnit_iff_coprime 2 (p ^ j)).mpr
        ((Nat.prime_two.coprime_iff_not_dvd.mpr
          (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)).pow_right j)
    have hru : IsUnit r := by
      have hneg1 : IsUnit (-1 : ZMod (p ^ j)) := isUnit_one.neg
      rw [← hr, sq] at hneg1
      exact isUnit_of_mul_isUnit_left hneg1
    exact h2u.mul hru
  have hr_ne : r ≠ -r := by
    intro h
    have h2r0 : 2 * r = 0 := by linear_combination h
    rw [h2r0] at h2r_unit
    have h01 : (0 : ZMod (p ^ j)) = 1 := by
      rcases h2r_unit with ⟨u, hu⟩
      have := u.mul_inv; rw [hu, zero_mul] at this; exact this
    have : Fact (1 < p ^ j) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
    have := congrArg ZMod.val h01
    rw [ZMod.val_zero, ZMod.val_one] at this; omega
  have hset : Finset.univ.filter (fun w : ZMod (p ^ j) => w ^ 2 = -1) = {r, -r} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hw
      have hprod : (w - r) * (w + r) = 0 := by linear_combination hw - hr
      have hsum : (w + r) - (w - r) = 2 * r := by ring
      have hnotboth : ¬ (p ∣ (w - r).val ∧ p ∣ (w + r).val) := by
        rintro ⟨h1, h2⟩
        have hd : p ∣ (2 * r).val := by
          have hc : ((w + r).val : ZMod (p ^ j)) - ((w - r).val : ZMod (p ^ j)) = 2 * r := by
            rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsum]
          have hcast : (2 * r : ZMod (p ^ j)).val = ((w + r).val + p ^ j - (w - r).val) % p ^ j := by
            have hle : (w - r).val ≤ (w + r).val + p ^ j := by have := ZMod.val_lt (w - r); omega
            have heq : (((w + r).val + p ^ j - (w - r).val : ℕ) : ZMod (p ^ j)) = 2 * r := by
              rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]; exact hc
            rw [← heq, ZMod.val_natCast]
          rw [hcast]
          have hps : p ∣ p ^ j := dvd_pow_self p (by omega)
          rw [Nat.dvd_mod_iff hps]
          exact Nat.dvd_sub (dvd_add h2 hps) h1
        have hcop : Nat.Coprime (2 * r).val (p ^ j) := by
          have : IsUnit ((2 * r).val : ZMod (p ^ j)) := by rw [ZMod.natCast_zmod_val]; exact h2r_unit
          exact (ZMod.isUnit_iff_coprime _ _).mp this
        have hg : p ∣ Nat.gcd (2 * r).val (p ^ j) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
        rw [hcop.gcd_eq_one] at hg
        exact hp.not_dvd_one hg
      by_cases h1 : p ∣ (w - r).val
      · have h2 : ¬ p ∣ (w + r).val := fun h2 => hnotboth ⟨h1, h2⟩
        have hu : IsUnit (w + r) := by
          have h1' := ZMod.isUnit_iff_coprime (w + r).val (p ^ j)
          rw [ZMod.natCast_zmod_val] at h1'
          exact h1'.mpr ((hp.coprime_iff_not_dvd.mpr h2).symm.pow_right j)
        rcases hu with ⟨u, hu⟩
        have h0 : w - r = 0 := by
          have := congrArg (fun x : ZMod (p ^ j) => x * ((u⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j))) hprod
          rw [zero_mul, mul_assoc, ← hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at this
          exact this
        left; exact sub_eq_zero.mp h0
      · have hu : IsUnit (w - r) := by
          have h1' := ZMod.isUnit_iff_coprime (w - r).val (p ^ j)
          rw [ZMod.natCast_zmod_val] at h1'
          exact h1'.mpr ((hp.coprime_iff_not_dvd.mpr h1).symm.pow_right j)
        rcases hu with ⟨u, hu⟩
        have h0 : w + r = 0 := by
          have := congrArg (fun x : ZMod (p ^ j) => ((u⁻¹ : (ZMod (p ^ j))ˣ) : ZMod (p ^ j)) * x) hprod
          rw [mul_zero, ← mul_assoc, ← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at this
          exact this
        right; exact eq_neg_of_add_eq_zero_left h0
    · rintro (rfl | rfl)
      · exact hr
      · rw [neg_sq]; exact hr
  rw [hset, Finset.card_insert_of_notMem (by simp [hr_ne]), Finset.card_singleton]

/-- Lifting count: for `1 ≤ j ≤ s` and `p ≡ 1 (mod 4)`,
`#{z ∈ ZMod (p^s) | p^j ∣ (1 + z^2).val} = 2 * p^(s - j)`. -/
private lemma card_dvd_one_add_sq_mod1 (p s j : ℕ) [NeZero (p ^ s)] (hp : p.Prime) (hp1 : p % 4 = 1)
    (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    (Finset.univ.filter (fun z : ZMod (p ^ s) => p ^ j ∣ (1 + z ^ 2).val)).card = 2 * p ^ (s - j) := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero j hp.ne_zero⟩
  have hps : p ^ s = p ^ j * p ^ (s - j) := by rw [← pow_add]; congr 1; omega
  have hpj_dvd_ps : p ^ j ∣ p ^ s := Nat.pow_dvd_pow p hjs
  set S := Finset.univ.filter (fun z : ZMod (p ^ s) => p ^ j ∣ (1 + z ^ 2).val)
  set T := Finset.univ.filter (fun w : ZMod (p ^ j) => w ^ 2 = -1)
  have hiff : ∀ z : ZMod (p ^ s), p ^ j ∣ (1 + z ^ 2).val ↔ (z.val : ZMod (p ^ j)) ^ 2 = -1 := by
    intro z
    have hval : (1 + z ^ 2).val = (1 + z.val ^ 2) % p ^ s := by
      have hc : ((1 + z.val ^ 2 : ℕ) : ZMod (p ^ s)) = 1 + z ^ 2 := by
        simp [Nat.cast_add, Nat.cast_pow]
      rw [← hc, ZMod.val_natCast]
    rw [hval, Nat.dvd_mod_iff hpj_dvd_ps, ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := fun z : ZMod (p ^ s) => (z.val : ZMod (p ^ j)))
    (s := S) (t := T)
    (fun z hz => by
      simp only [Finset.mem_coe, S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact (hiff z).mp hz)
  change S.card = 2 * p ^ (s - j)
  rw [hpart]
  have hfib : ∀ w ∈ T, (S.filter (fun z => (z.val : ZMod (p ^ j)) = w)).card = p ^ (s - j) := by
    intro w hw
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hbij : (S.filter (fun z => (z.val : ZMod (p ^ j)) = w)).card =
        (Finset.univ : Finset (Fin (p ^ (s - j)))).card := by
      refine Finset.card_bij
        (fun z _ => ⟨z.val / p ^ j, Nat.div_lt_of_lt_mul (hps ▸ ZMod.val_lt z)⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hEq
        simp only [Finset.mem_filter] at ha hb
        have hdiv : a.val / p ^ j = b.val / p ^ j := congrArg Fin.val hEq
        have hmod : a.val % p ^ j = b.val % p ^ j := by
          have h1 := congrArg ZMod.val (ha.2.trans hb.2.symm)
          rw [ZMod.val_natCast, ZMod.val_natCast] at h1
          exact h1
        exact ZMod.val_injective (p ^ s) (by
          rw [← Nat.div_add_mod a.val (p ^ j), ← Nat.div_add_mod b.val (p ^ j), hdiv, hmod])
      · intro q _
        have hlt : q.1 * p ^ j + w.val < p ^ s := by
          have hw_lt : w.val < p ^ j := ZMod.val_lt w
          have h1 : (q.1 + 1) * p ^ j ≤ p ^ (s - j) * p ^ j := Nat.mul_le_mul_right _ q.2
          rw [hps, mul_comm (p ^ j)]
          nlinarith
        set z : ZMod (p ^ s) := ((q.1 * p ^ j + w.val : ℕ) : ZMod (p ^ s))
        have hz_val : z.val = q.1 * p ^ j + w.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hz_proj : (z.val : ZMod (p ^ j)) = w := by
          rw [hz_val, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
        refine ⟨z, ?_, ?_⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨(hiff z).mpr (hz_proj.symm ▸ hw), hz_proj⟩
        · apply Fin.ext; dsimp
          rw [hz_val, mul_comm q.1, Nat.mul_add_div (pow_pos hp.pos j), Nat.div_eq_of_lt (ZMod.val_lt w), add_zero]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      card_sq_eq_neg_one_prime_pow p j hp hp1 hj1]

private lemma a227553_prime_mod3 (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) (hp3 : p % 4 = 3) :
    a227553 (p ^ s) = (p - 1) * p ^ (2 * s - 1) := by
  have hp2 : p ≠ 2 := by omega
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hndiv : ∀ z : ZMod (p ^ s), ¬ p ∣ (1 + z ^ 2).val := by
    intro z hd
    have : Fact p.Prime := ⟨hp⟩
    have hval : (1 + z ^ 2).val = (1 + z.val ^ 2) % p ^ s := by
      have hc : ((1 + z.val ^ 2 : ℕ) : ZMod (p ^ s)) = 1 + z ^ 2 := by
        simp [Nat.cast_add, Nat.cast_pow]
      rw [← hc, ZMod.val_natCast]
    rw [hval, Nat.dvd_mod_iff (dvd_pow_self p (by omega)), ← ZMod.natCast_eq_zero_iff] at hd
    push_cast at hd
    have hex : ∃ a : ZMod p, a ^ 2 = -1 := ⟨(z.val : ZMod p), by linear_combination hd⟩
    rcases hex with ⟨a, ha⟩
    have hne := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨a, by simpa [sq] using ha.symm⟩
    omega
  rw [a227553_odd_eq_sum_mul p s hp hp2]
  have hterm : ∀ z : ZMod (p ^ s),
      (Finset.univ.filter (fun uv : ZMod (p ^ s) × ZMod (p ^ s) => uv.1 * uv.2 = 1 + z ^ 2)).card =
        (p - 1) * p ^ (s - 1) := by
    intro z
    rw [card_mul_eq_zmod_prime_pow p s hp hs (1 + z ^ 2)]
    have hne0 : (1 + z ^ 2 : ZMod (p ^ s)) ≠ 0 := by
      intro h0
      apply hndiv z
      rw [h0, ZMod.val_zero]
      exact dvd_zero p
    rw [if_neg hne0, add_zero, Finset.sum_eq_single 0]
    · simp
    · intro j hj hne
      have hd : ¬ p ^ j ∣ (1 + z ^ 2).val := fun h => hndiv z (dvd_trans (dvd_pow_self p hne) h)
      rw [if_neg hd]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  simp only [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  calc p ^ s * ((p - 1) * p ^ (s - 1)) = (p - 1) * (p ^ s * p ^ (s - 1)) := by ring
    _ = (p - 1) * p ^ (s + (s - 1)) := by rw [← pow_add]
    _ = (p - 1) * p ^ (2 * s - 1) := by congr 2; omega

private lemma a227553_prime_mod1 (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s) (hp1 : p % 4 = 1) :
    a227553 (p ^ s) = (p + 1) * p ^ (2 * s - 1) := by
  have hp2 : p ≠ 2 := by omega
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  rw [a227553_odd_eq_sum_mul p s hp hp2]
  have hrew : ∀ z : ZMod (p ^ s),
      (Finset.univ.filter (fun uv : ZMod (p ^ s) × ZMod (p ^ s) => uv.1 * uv.2 = 1 + z ^ 2)).card =
        (∑ j ∈ Finset.range s, if p ^ j ∣ (1 + z ^ 2).val then (p - 1) * p ^ (s - 1) else 0) +
          (if (1 + z ^ 2 : ZMod (p ^ s)) = 0 then p ^ s else 0) :=
    fun z => card_mul_eq_zmod_prime_pow p s hp hs (1 + z ^ 2)
  simp only [hrew, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  -- Evaluate the j = s term (1 + z^2 = 0)
  have hzero_term : (∑ z : ZMod (p ^ s), if (1 + z ^ 2 : ZMod (p ^ s)) = 0 then p ^ s else 0) = 2 * p ^ s := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have hfilt : Finset.univ.filter (fun z : ZMod (p ^ s) => (1 + z ^ 2 : ZMod (p ^ s)) = 0) =
        Finset.univ.filter (fun z : ZMod (p ^ s) => z ^ 2 = -1) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro h <;> linear_combination h
    rw [hfilt, card_sq_eq_neg_one_prime_pow p s hp hp1 hs]
  -- Evaluate each j ∈ range s term
  have hj_term : ∀ j ∈ Finset.range s,
      (∑ z : ZMod (p ^ s), if p ^ j ∣ (1 + z ^ 2).val then (p - 1) * p ^ (s - 1) else 0) =
        if j = 0 then (p - 1) * p ^ (2 * s - 1)
        else 2 * p ^ (s - 1) * (p ^ (s - j + 1) - p ^ (s - j)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos rfl]
      have hall : Finset.univ.filter (fun z : ZMod (p ^ s) => p ^ 0 ∣ (1 + z ^ 2).val) = Finset.univ := by
        ext z; simp
      rw [hall, Finset.card_univ, ZMod.card]
      calc p ^ s * ((p - 1) * p ^ (s - 1)) = (p - 1) * (p ^ s * p ^ (s - 1)) := by ring
        _ = (p - 1) * p ^ (s + (s - 1)) := by rw [← pow_add]
        _ = (p - 1) * p ^ (2 * s - 1) := by congr 2; omega
    · rw [if_neg hj0, card_dvd_one_add_sq_mod1 p s j hp hp1 (by omega) (by omega)]
      have hsub : (p - 1) * p ^ (s - j) = p ^ (s - j + 1) - p ^ (s - j) := by
        have hp1' : 1 ≤ p := hp.one_le
        have hle : p ^ (s - j) ≤ p ^ (s - j + 1) := Nat.pow_le_pow_right hp.pos (by omega)
        zify [hp1', hle]; rw [pow_succ]; ring
      calc 2 * p ^ (s - j) * ((p - 1) * p ^ (s - 1))
          = 2 * p ^ (s - 1) * ((p - 1) * p ^ (s - j)) := by ring
        _ = 2 * p ^ (s - 1) * (p ^ (s - j + 1) - p ^ (s - j)) := by rw [hsub]
  rw [Finset.sum_congr rfl hj_term, hzero_term]
  -- Split j = 0 from 1 ≤ j < s and telescope
  have hsum_split : (∑ j ∈ Finset.range s,
      if j = 0 then (p - 1) * p ^ (2 * s - 1)
      else 2 * p ^ (s - 1) * (p ^ (s - j + 1) - p ^ (s - j))) =
      (p - 1) * p ^ (2 * s - 1) +
        2 * p ^ (s - 1) * (∑ j ∈ Finset.Ico 1 s, (p ^ (s - j + 1) - p ^ (s - j))) := by
    have hmem0 : (0 : ℕ) ∈ Finset.range s := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem0, if_pos rfl]
    congr 1
    have herase : (Finset.range s).erase 0 = Finset.Ico 1 s := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [herase, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [if_neg (by omega)]
  -- Telescoping sum: ∑_{j=1}^{s-1} (p^(s - j + 1) - p^(s - j)) = p^s - p
  have htel : ∀ k : ℕ, 1 ≤ k →
      (∑ j ∈ Finset.Ico 1 k, (p ^ (k - j + 1) - p ^ (k - j))) + p = p ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hIco : Finset.Ico 1 (k + 1) = insert 1 (Finset.Ico 2 (k + 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have hshift : ∑ j ∈ Finset.Ico 2 (k + 1), (p ^ (k + 1 - j + 1) - p ^ (k + 1 - j)) =
            ∑ j ∈ Finset.Ico 1 k, (p ^ (k - j + 1) - p ^ (k - j)) := by
          apply Finset.sum_bij (fun j _ => j - 1)
          · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
          · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj
            exact ⟨j + 1, Finset.mem_Ico.mpr (by omega), by omega⟩
          · intro j hj; simp only [Finset.mem_Ico] at hj
            congr 1 <;> congr 1 <;> omega
        rw [hshift, add_assoc, ih (by omega)]
        have h1 : k + 1 - 1 + 1 = k + 1 := by omega
        have h2 : k + 1 - 1 = k := by omega
        rw [h1, h2]
        exact Nat.sub_add_cancel (Nat.pow_le_pow_right hp.pos (by omega))
  rw [hsum_split]
  have ht := htel s hs
  set Tsum := ∑ j ∈ Finset.Ico 1 s, (p ^ (s - j + 1) - p ^ (s - j))
  have hp_pow : p ^ (s - 1) * p = p ^ s := by rw [← pow_succ, show s - 1 + 1 = s by omega]
  have hp_pow2 : p ^ (s - 1) * p ^ s = p ^ (2 * s - 1) := by rw [← pow_add]; congr 1; omega
  have hp1' : 1 ≤ p := hp.one_le
  zify [hp1'] at ht ⊢
  have h1 : (2 : ℤ) * (p : ℤ) ^ (s - 1) * (Tsum : ℤ) + 2 * (p : ℤ) ^ s = 2 * (p : ℤ) ^ (2 * s - 1) := by
    have hpz1 : ((p : ℤ) ^ (s - 1)) * (p : ℤ) = (p : ℤ) ^ s := by exact_mod_cast hp_pow
    have hpz2 : ((p : ℤ) ^ (s - 1)) * (p : ℤ) ^ s = (p : ℤ) ^ (2 * s - 1) := by exact_mod_cast hp_pow2
    calc (2 : ℤ) * (p : ℤ) ^ (s - 1) * (Tsum : ℤ) + 2 * (p : ℤ) ^ s
        = 2 * (p : ℤ) ^ (s - 1) * ((Tsum : ℤ) + (p : ℤ)) := by rw [← hpz1]; ring
      _ = 2 * (p : ℤ) ^ (s - 1) * (p : ℤ) ^ s := by rw [ht]
      _ = 2 * (p : ℤ) ^ (2 * s - 1) := by rw [mul_assoc, hpz2]
  linarith

private lemma prove_main :
    a227553 2 = 4 ∧
    (∀ s : ℕ, 1 < s → a227553 (2 ^ s) = 2 ^ (2 * s - 1)) ∧
    (∀ p s : ℕ, p.Prime → 1 ≤ s → p % 4 = 1 → a227553 (p ^ s) = (p + 1) * p ^ (2 * s - 1)) ∧
    (∀ p s : ℕ, p.Prime → 1 ≤ s → p % 4 = 3 → a227553 (p ^ s) = (p - 1) * p ^ (2 * s - 1)) := by
  refine ⟨a227553_two, ?_, a227553_prime_mod1, a227553_prime_mod3⟩
  intro s hs
  by_cases hs2 : s = 2
  · subst hs2; exact a227553_four
  · exact a227553_two_pow_ge3 s (by omega)

end OMA.P_oeis_a227553

theorem OMA.solution : type_of% @OMA.S_oeis_a227553.main :=
  OMA.P_oeis_a227553.prove_main
