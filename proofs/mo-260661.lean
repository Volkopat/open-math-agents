import OMAStatements.S_mo_260661

open OMA.S_mo_260661

namespace MO260661

lemma no_sqrt : ¬ ∃ r : K, r ^ 2 = (RatFunc.X : K) := by
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using hr.symm)
  have h1 := congrArg RatFunc.intDegree hr
  rw [pow_two, RatFunc.intDegree_mul hr0 hr0, RatFunc.intDegree_X] at h1
  omega

lemma fixed_of_pow (x : L) (n : ℕ) (h : x ^ (2 ^ n) = algebraMap K L RatFunc.X)
    (σ : L ≃ₐ[K] L) : σ x = x := by
  have : CharP K 2 := inferInstance
  have : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  have h2 : (σ x - x) ^ (2 ^ n) = 0 := by
    rw [sub_pow_char_pow, ← map_pow, h, σ.commutes, sub_self]
  have := pow_eq_zero_iff (n := 2 ^ n) (by positivity) |>.mp h2
  exact sub_eq_zero.mp this

end MO260661

open MO260661 in
theorem OMA.solution : type_of% @OMA.S_mo_260661.main := by
  by_contra hcon
  rw [not_infinite_iff_finite] at hcon
  have hN : Nat.card (fixedUnits ⧸ restriction.range) ≠ 0 := Nat.card_pos.ne'
  obtain ⟨a, m, hm, hNm⟩ := Nat.exists_eq_two_pow_mul_odd hN
  have hX : (algebraMap K L (RatFunc.X : K)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap K L).injective]
    exact RatFunc.X_ne_zero
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L (RatFunc.X : K))
    (Nat.pos_of_ne_zero (by positivity : 2 ^ (a + 1) ≠ 0))
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity)] at hx
    exact hX hx.symm
  let u : fixedUnits :=
    ⟨Units.mk0 x hx0, fun σ => by simpa using fixed_of_pow x (a + 1) hx σ⟩
  have hu : (QuotientGroup.mk u : fixedUnits ⧸ restriction.range) ^
      Nat.card (fixedUnits ⧸ restriction.range) = 1 := pow_card_eq_one'
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hu
  obtain ⟨c, hc⟩ := hu
  have hc' := congrArg (fun g : fixedUnits => ((g : Lˣ) : L)) hc
  simp only [restriction, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map,
    Subgroup.coe_pow, Units.val_pow_eq_pow_val, u, Units.val_mk0] at hc'
  have hc'' : algebraMap K L (c : K) = x ^ Nat.card (fixedUnits ⧸ restriction.range) := hc'
  set w : L := x ^ (2 ^ a) with hw
  have hw2 : w ^ 2 = algebraMap K L RatFunc.X := by
    rw [hw, ← pow_mul, ← pow_succ, hx]
  obtain ⟨k, rfl⟩ := hm
  have hxN : x ^ Nat.card (fixedUnits ⧸ restriction.range) =
      w * (algebraMap K L RatFunc.X) ^ k := by
    have e : w ^ (2 * k + 1) = w * (w ^ 2) ^ k := by
      rw [pow_succ, pow_mul, mul_comm]
    rw [hNm, pow_mul, ← hw, e, hw2]
  have hXk : (RatFunc.X : K) ^ k ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hwr : w = algebraMap K L ((c : K) / RatFunc.X ^ k) := by
    rw [map_div₀, map_pow, eq_div_iff (by rw [← map_pow]; exact (map_ne_zero _).mpr hXk), hc'', hxN]
  refine no_sqrt ⟨(c : K) / RatFunc.X ^ k, ?_⟩
  apply (algebraMap K L).injective
  rw [map_pow, ← hwr, hw2]
