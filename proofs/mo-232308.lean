import OMAStatements.S_mo_232308

open OMA.S_mo_232308

namespace OMA.S_mo_232308.Aux

variable {p : ℕ} [Fact p.Prime]

lemma phi_sq_ne {a : ZMod p} (ha : a ≠ 0) :
    quadraticChar (ZMod p) a * quadraticChar (ZMod p) a = 1 := by
  rw [← pow_two]; exact quadraticChar_sq_one ha

/-- inversion substitution: a quartic character sum becomes a cubic one -/
lemma quartic_to_cubic (a b c : ZMod p) :
    ∑ t : ZMod p, quadraticChar (ZMod p) (t * (t - a) * (t - b) * (t - c)) =
      ∑ u : ZMod p, quadraticChar (ZMod p) ((1 - a * u) * (1 - b * u) * (1 - c * u)) - 1 := by
  have h1 : ∑ t : ZMod p, quadraticChar (ZMod p) (t * (t - a) * (t - b) * (t - c)) =
      ∑ u : ZMod p, quadraticChar (ZMod p) (u⁻¹ * (u⁻¹ - a) * (u⁻¹ - b) * (u⁻¹ - c)) :=
    (Equiv.sum_comp (Function.Involutive.toPerm _ (inv_involutive (G := ZMod p)))
      (fun t => quadraticChar (ZMod p) (t * (t - a) * (t - b) * (t - c)))).symm
  rw [h1]
  have h2 : ∀ u : ZMod p, quadraticChar (ZMod p) (u⁻¹ * (u⁻¹ - a) * (u⁻¹ - b) * (u⁻¹ - c)) =
      quadraticChar (ZMod p) ((1 - a * u) * (1 - b * u) * (1 - c * u)) - (if u = 0 then 1 else 0) := by
    intro u
    by_cases hu : u = 0
    · subst hu
      simp
    · have hmul : u⁻¹ * (u⁻¹ - a) * (u⁻¹ - b) * (u⁻¹ - c) =
          (u⁻¹ ^ 2) ^ 2 * ((1 - a * u) * (1 - b * u) * (1 - c * u)) := by
        field_simp
      rw [hmul, map_mul, quadraticChar_sq_one' (pow_ne_zero 2 (inv_ne_zero hu)), if_neg hu]
      simp
  simp only [h2]
  rw [Finset.sum_sub_distrib]
  simp

/-- affine substitution turning the cubic into Legendre form -/
lemma cubic_to_legendre (a b c : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hac : a ≠ c)
    (hab : a ≠ b) :
    ∑ u : ZMod p, quadraticChar (ZMod p) ((1 - a * u) * (1 - b * u) * (1 - c * u)) =
      quadraticChar (ZMod p) (-b * (a - c)) *
        ∑ y : ZMod p, quadraticChar (ZMod p) y * quadraticChar (ZMod p) (1 - y) *
          quadraticChar (ZMod p) (1 - ((b⁻¹ - a⁻¹) * a * c / (a - c)) * y) := by
  have hd : b⁻¹ - a⁻¹ ≠ 0 := by
    intro h
    apply hab
    have : a⁻¹ = b⁻¹ := (sub_eq_zero.mp h).symm
    exact inv_injective this
  have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp ((Equiv.mulLeft₀ (b⁻¹ - a⁻¹) hd).trans (Equiv.addLeft a⁻¹))]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have key : (1 - a * (a⁻¹ + (b⁻¹ - a⁻¹) * y)) * (1 - b * (a⁻¹ + (b⁻¹ - a⁻¹) * y)) *
      (1 - c * (a⁻¹ + (b⁻¹ - a⁻¹) * y)) =
      (b⁻¹ - a⁻¹) ^ 2 * (-b * (a - c)) *
        (y * (1 - y) * (1 - ((b⁻¹ - a⁻¹) * a * c / (a - c)) * y)) := by
    field_simp
    ring
  change quadraticChar (ZMod p) ((1 - a * (a⁻¹ + (b⁻¹ - a⁻¹) * y)) * (1 - b * (a⁻¹ + (b⁻¹ - a⁻¹) * y)) *
      (1 - c * (a⁻¹ + (b⁻¹ - a⁻¹) * y))) = _
  rw [key]
  simp only [map_mul]
  rw [quadraticChar_sq_one' hd]
  ring

end OMA.S_mo_232308.Aux

open OMA.S_mo_232308.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_232308.main := by
  intro p _ hp2 A B C r s hA hrs hr0 hr4 hs0 hs4 hB hC
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have hp := (Fact.out : p.Prime)
    have : p ∣ 2 ^ 2 := by simpa using h'
    have := (Nat.Prime.dvd_of_dvd_pow hp this)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  have hr4' : (4 : ZMod p) ≠ r := fun h => hr4 h.symm
  have hs4' : (4 : ZMod p) ≠ s := fun h => hs4 h.symm
  have hp0 : (p : ℚ) ≠ 0 := by
    have := (Fact.out : p.Prime).pos
    exact_mod_cast this.ne'
  have hm1 : ((quadraticChar (ZMod p) (-1) : ℤ) : ℚ) * ((quadraticChar (ZMod p) (-1) : ℤ) : ℚ) = 1 := by
    have := phi_sq_ne (p := p) (a := -1) (by simp)
    exact_mod_cast this
  have hpt : ∀ t : ZMod p, quadraticChar (ZMod p) t * quadraticChar (ZMod p) (t - 4) *
      quadraticChar (ZMod p) (A * t ^ 2 + B * t + C) =
      quadraticChar (ZMod p) A * quadraticChar (ZMod p) (t * (t - 4) * (t - r) * (t - s)) := by
    intro t
    have hq : A * t ^ 2 + B * t + C = A * ((t - r) * (t - s)) := by
      rw [hB, hC]; ring
    rw [hq]
    simp only [map_mul]
    ring
  have hI : ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        quadraticChar (ZMod p) t * quadraticChar (ZMod p) (t - 4) *
          quadraticChar (ZMod p) (A * t ^ 2 + B * t + C) =
      quadraticChar (ZMod p) A * (quadraticChar (ZMod p) (r * (s - 4)) *
        ∑ y : ZMod p, quadraticChar (ZMod p) y * quadraticChar (ZMod p) (1 - y) *
          quadraticChar (ZMod p) (1 - (s * (4 - r) / (r * (4 - s))) * y) - 1) := by
    rw [Finset.sum_erase _ (by simp)]
    simp only [hpt]
    rw [← Finset.mul_sum, quartic_to_cubic 4 r s,
      cubic_to_legendre 4 r s h4 hr0 hs4' hr4']
    have hx : (r⁻¹ - 4⁻¹) * 4 * s / (4 - s) = s * (4 - r) / (r * (4 - s)) := by
      have h4s : (4 : ZMod p) - s ≠ 0 := sub_ne_zero.mpr hs4'
      field_simp
    have hk : -r * (4 - s) = r * (s - 4) := by ring
    rw [hx, hk]
  rw [hI]
  have hG : gaussF p (s * (4 - r) / (r * (4 - s))) =
      (1 / (p : ℚ)) * (quadraticChar (ZMod p) (-1) : ℚ) *
        ∑ y : ZMod p, (quadraticChar (ZMod p) y : ℚ) * (quadraticChar (ZMod p) (1 - y) : ℚ) *
          (quadraticChar (ZMod p) (1 - (s * (4 - r) / (r * (4 - s))) * y) : ℚ) := by
    unfold gaussF
    rw [Finset.sum_erase _ (by simp)]
  rw [hG]
  push_cast
  generalize (∑ y : ZMod p, (quadraticChar (ZMod p) y : ℚ) * (quadraticChar (ZMod p) (1 - y) : ℚ) *
      (quadraticChar (ZMod p) (1 - (s * (4 - r) / (r * (4 - s))) * y) : ℚ)) = S
  have e : (quadraticChar (ZMod p) (r * (s - 4)) : ℚ) * (quadraticChar (ZMod p) (-1) : ℚ) * p *
      ((1 / (p : ℚ)) * (quadraticChar (ZMod p) (-1) : ℚ) * S) =
      (quadraticChar (ZMod p) (r * (s - 4)) : ℚ) * S := by
    calc _ = (quadraticChar (ZMod p) (r * (s - 4)) : ℚ) *
          ((quadraticChar (ZMod p) (-1) : ℚ) * (quadraticChar (ZMod p) (-1) : ℚ)) * S *
          ((p : ℚ) * (1 / (p : ℚ))) := by ring
      _ = _ := by rw [hm1, mul_one_div_cancel hp0]; ring
  rw [e]
