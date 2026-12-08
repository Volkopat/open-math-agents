import OMAStatements.S_mo_331734

open OMA.S_mo_331734

open PowerSeries in
/-- Power series `(X + d)^(-(e+1))`. -/
noncomputable def mo331734T {k : Type} [Field k] (d : k) (e : ℕ) : PowerSeries k :=
  PowerSeries.mk fun m => (-1 : k) ^ m * ((e + m).choose m : k) * (d⁻¹) ^ (e + 1 + m)

open PowerSeries in
lemma mo331734_step {k : Type} [Field k] (d : k) (hd : d ≠ 0) (e : ℕ) :
    (X + C d) * mo331734T d (e + 1) = mo331734T d e := by
  have hdu : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
  ext m
  rw [add_mul, map_add]
  cases m with
  | zero =>
    simp only [mo331734T, coeff_zero_X_mul, coeff_C_mul, coeff_mk, zero_add, pow_zero, one_mul,
      Nat.choose_zero_right, Nat.cast_one, add_zero, mul_one]
    linear_combination (d⁻¹ ^ (e + 1)) * hdu
  | succ m =>
    simp only [mo331734T, coeff_succ_X_mul, coeff_C_mul, coeff_mk]
    have h1 : (e + 1 + (m + 1)).choose (m + 1) = (e + 1 + m).choose m + (e + 1 + m).choose (m + 1) := by
      rw [show e + 1 + (m + 1) = (e + 1 + m) + 1 by ring, Nat.choose_succ_succ]
    have h2 : (e + (m + 1)).choose (m + 1) = (e + 1 + m).choose (m + 1) := by
      rw [show e + (m + 1) = e + 1 + m by ring]
    rw [h1, h2]
    push_cast
    linear_combination ((-1 : k) ^ (m + 1) * (((e + 1 + m).choose m : k) + ((e + 1 + m).choose (m + 1) : k)) * d⁻¹ ^ (e + m + 2)) * hdu

open PowerSeries in
lemma mo331734_mul {k : Type} [Field k] (d : k) (hd : d ≠ 0) (e : ℕ) :
    (X + C d) ^ (e + 1) * mo331734T d e = 1 := by
  have hdu : d * d⁻¹ = 1 := mul_inv_cancel₀ hd
  induction e with
  | zero =>
    rw [pow_one]
    ext m
    cases m with
    | zero =>
      simp [mo331734T, hd]
    | succ m =>
      rw [add_mul]
      simp only [mo331734T, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_mk, coeff_one,
        zero_add, Nat.succ_ne_zero, if_false]
      rw [Nat.choose_self, Nat.choose_self]
      push_cast
      linear_combination (-(-1 : k) ^ m * d⁻¹ ^ (1 + m)) * hdu
  | succ e ih =>
    calc (X + C d) ^ (e + 1 + 1) * mo331734T d (e + 1)
        = (X + C d) ^ (e + 1) * ((X + C d) * mo331734T d (e + 1)) := by ring
      _ = 1 := by rw [mo331734_step d hd e, ih]

open PowerSeries in
lemma mo331734_coeff {k : Type} [Field k] (d : k) (hd : d ≠ 0) (e m : ℕ) :
    coeff m (((X + C d) ^ (e + 1))⁻¹) = (-1 : k) ^ m * ((e + m).choose m : k) * (d⁻¹) ^ (e + 1 + m) := by
  have hc : constantCoeff ((X + C d) ^ (e + 1)) ≠ 0 := by
    simp [hd]
  rw [(PowerSeries.inv_eq_iff_mul_eq_one hc).2 (by rw [mul_comm]; exact mo331734_mul d hd e)]
  simp [mo331734T]

open PowerSeries in
lemma mo331734_c2_0 {k : Type} [Field k] (d : k) :
    coeff 0 (((X + C d) ^ 2)⁻¹) = d⁻¹ ^ 2 := by
  simp

open PowerSeries in
lemma mo331734_c2_1 {k : Type} [Field k] (d : k) (hd : d ≠ 0) :
    coeff 1 (((X + C d) ^ 2)⁻¹) = -2 * d⁻¹ ^ 3 := by
  have := mo331734_coeff d hd 1 1
  norm_num at this
  rw [this]
  ring

open PowerSeries in
lemma mo331734_c4_0 {k : Type} [Field k] (d : k) :
    coeff 0 (((X + C d) ^ 4)⁻¹) = d⁻¹ ^ 4 := by
  simp

open PowerSeries in
lemma mo331734_c4_1 {k : Type} [Field k] (d : k) (hd : d ≠ 0) :
    coeff 1 (((X + C d) ^ 4)⁻¹) = -4 * d⁻¹ ^ 5 := by
  have := mo331734_coeff d hd 3 1
  norm_num at this
  rw [this]
  ring

open PowerSeries in
lemma mo331734_cm0 {k : Type} [Field k] (φ ψ : PowerSeries k) :
    coeff 0 (φ * ψ) = coeff 0 φ * coeff 0 ψ := by
  simp [coeff_mul]

open PowerSeries in
lemma mo331734_cm1 {k : Type} [Field k] (φ ψ : PowerSeries k) :
    coeff 1 (φ * ψ) = coeff 0 φ * coeff 1 ψ + coeff 1 φ * coeff 0 ψ := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ]

open PowerSeries in
lemma mo331734_lin {k : Type} [Field k] (hc : (2 : k) ≠ 0) (d1 d2 d3 : k) (h1 : d1 ≠ 0)
    (h2 : d2 ≠ 0) (h3 : d3 ≠ 0)
    (h : coeff 1 (((X + C d1) ^ 2)⁻¹ * (((X + C d2) ^ 2)⁻¹ * ((X + C d3) ^ 4)⁻¹)) = 0) :
    d1⁻¹ + d2⁻¹ + 2 * d3⁻¹ = 0 := by
  rw [mo331734_cm1, mo331734_cm0, mo331734_cm1, mo331734_c2_0 _, mo331734_c2_1 _ h1,
    mo331734_c2_0 _, mo331734_c2_1 _ h2, mo331734_c4_0 _, mo331734_c4_1 _ h3] at h
  have hne : d1⁻¹ ^ 2 * d2⁻¹ ^ 2 * d3⁻¹ ^ 4 * (-2) ≠ 0 := by
    have := inv_ne_zero h1
    have := inv_ne_zero h2
    have := inv_ne_zero h3
    have : (-2 : k) ≠ 0 := neg_ne_zero.2 hc
    positivity
  have h' : (d1⁻¹ ^ 2 * d2⁻¹ ^ 2 * d3⁻¹ ^ 4 * (-2)) * (d1⁻¹ + d2⁻¹ + 2 * d3⁻¹) = 0 := by
    linear_combination h
  exact (mul_eq_zero.1 h').resolve_left hne

lemma mo331734_res0 {k : Type} [Field k] (hc : (2 : k) ≠ 0) (P : Fin 4 → k)
    (hP : Function.Injective P) (h : res ![2, 2, 2, 4] P 0 = 0) :
    (P 0 - P 1)⁻¹ + (P 0 - P 2)⁻¹ + 2 * (P 0 - P 3)⁻¹ = 0 := by
  unfold res at h
  rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} from by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at h
  refine mo331734_lin hc _ _ _ ?_ ?_ ?_ h
  · exact sub_ne_zero.2 fun h' => absurd (hP h') (by decide)
  · exact sub_ne_zero.2 fun h' => absurd (hP h') (by decide)
  · exact sub_ne_zero.2 fun h' => absurd (hP h') (by decide)

lemma mo331734_res1 {k : Type} [Field k] (hc : (2 : k) ≠ 0) (P : Fin 4 → k)
    (hP : Function.Injective P) (h : res ![2, 2, 2, 4] P 1 = 0) :
    (P 1 - P 0)⁻¹ + (P 1 - P 2)⁻¹ + 2 * (P 1 - P 3)⁻¹ = 0 := by
  unfold res at h
  rw [show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} from by decide,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton] at h
  refine mo331734_lin hc _ _ _ ?_ ?_ ?_ h
  · exact sub_ne_zero.2 fun h' => absurd (hP h') (by decide)
  · exact sub_ne_zero.2 fun h' => absurd (hP h') (by decide)
  · exact sub_ne_zero.2 fun h' => absurd (hP h') (by decide)

lemma mo331734_contra {k : Type} [Field k] (h5 : (5 : k) = 0) (a0 a1 a2 : k)
    (n0 : a0 ≠ 0) (n1 : a1 ≠ 0) (n2 : a2 ≠ 0) (d01 : a0 - a1 ≠ 0) (d02 : a0 - a2 ≠ 0)
    (d12 : a1 - a2 ≠ 0)
    (E0 : (a0 - a1)⁻¹ + (a0 - a2)⁻¹ + 2 * a0⁻¹ = 0)
    (E1 : (a1 - a0)⁻¹ + (a1 - a2)⁻¹ + 2 * a1⁻¹ = 0) : False := by
  have d10 : a1 - a0 ≠ 0 := by
    intro h; exact d01 (by linear_combination -h)
  have hF0 : a0 * (a0 - a2) + a0 * (a0 - a1) + 2 * (a0 - a1) * (a0 - a2) = 0 := by
    have : a0 * (a0 - a2) + a0 * (a0 - a1) + 2 * (a0 - a1) * (a0 - a2) =
        (a0 - a1) * (a0 - a2) * a0 * ((a0 - a1)⁻¹ + (a0 - a2)⁻¹ + 2 * a0⁻¹) := by
      field_simp
    rw [this, E0, mul_zero]
  have hF1 : a1 * (a1 - a2) + a1 * (a1 - a0) + 2 * (a1 - a0) * (a1 - a2) = 0 := by
    have : a1 * (a1 - a2) + a1 * (a1 - a0) + 2 * (a1 - a0) * (a1 - a2) =
        (a1 - a0) * (a1 - a2) * a1 * ((a1 - a0)⁻¹ + (a1 - a2)⁻¹ + 2 * a1⁻¹) := by
      field_simp
    rw [this, E1, mul_zero]
  have hD : a0 * a1 * a2 * (a0 - a1) * (a0 - a2) * (a1 - a2) = 0 := by
    linear_combination
      (4*a0*a1^2*a2 + a0*a1*a2^2 + 2*a1^3*a2 + a1^2*a2^2 + 3*a1*a2^3 + 4*a2^4) * hF0
      + (4*a0*a1^2*a2 + 4*a0*a1*a2^2 + 2*a0*a2^3 + 4*a1^2*a2^2 + a2^4) * hF1
      + (-3*a0^3*a1^2*a2 - a0^3*a1*a2^2 + 3*a0^2*a1^3*a2 + 3*a0^2*a1^2*a2^2 - 2*a0^2*a1*a2^3 - 4*a0^2*a2^4 - 2*a0*a1^4*a2 + 2*a0*a1^3*a2^2 + a0*a1^2*a2^3 + 6*a0*a1*a2^4 + 2*a0*a2^5 - 4*a1^4*a2^2 + 2*a1^3*a2^3 - 2*a1^2*a2^4 - a1*a2^5) * h5
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero n0 n1) n2) d01) d02) d12 hD

lemma mo331734_dvd {p : ℕ} (hp : p.Prime) (a b : ℕ) (ha : a < p) (hb : b < p) :
    p ∣ (b + a).choose a ↔ p ≤ a + b := by
  have hf : (b + a).choose a * (Nat.factorial b) * (Nat.factorial a) = (Nat.factorial (b + a)) := Nat.add_choose_mul_factorial_mul_factorial b a
  constructor
  · intro h
    have : p ∣ (Nat.factorial (b + a)) := by
      rw [← hf]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
    have := (Nat.Prime.dvd_factorial hp).1 this
    omega
  · intro h
    have h1 : p ∣ (Nat.factorial (b + a)) := (Nat.Prime.dvd_factorial hp).2 (by omega)
    rw [← hf] at h1
    rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
    · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
      · exact h3
      · exact absurd ((Nat.Prime.dvd_factorial hp).1 h3) (by omega)
    · exact absurd ((Nat.Prime.dvd_factorial hp).1 h2) (by omega)

lemma mo331734_res2_0 {k : Type} [Field k] (P : Fin 2 → k) (hP : P 0 ≠ P 1) (e : Fin 2 → ℕ)
    (a b : ℕ) (ha : e 0 = a + 1) (hb : e 1 = b + 1) :
    res e P 0 = (-1 : k) ^ a * ((b + a).choose a : k) * ((P 0 - P 1)⁻¹) ^ (b + 1 + a) := by
  unfold res
  rw [show (Finset.univ.erase (0 : Fin 2)) = {1} from by decide, Finset.prod_singleton, ha, hb,
    Nat.add_sub_cancel]
  exact mo331734_coeff _ (sub_ne_zero.2 hP) b a

lemma mo331734_res2_1 {k : Type} [Field k] (P : Fin 2 → k) (hP : P 0 ≠ P 1) (e : Fin 2 → ℕ)
    (a b : ℕ) (ha : e 0 = a + 1) (hb : e 1 = b + 1) :
    res e P 1 = (-1 : k) ^ b * ((a + b).choose b : k) * ((P 1 - P 0)⁻¹) ^ (a + 1 + b) := by
  unfold res
  rw [show (Finset.univ.erase (1 : Fin 2)) = {0} from by decide, Finset.prod_singleton, ha, hb,
    Nat.add_sub_cancel]
  exact mo331734_coeff _ (sub_ne_zero.2 (Ne.symm hP)) a b

lemma mo331734_zero_iff {k : Type} [Field k] {p : ℕ} [CharP k p] (c : ℕ) (s : ℕ) (d : k)
    (hd : d ≠ 0) (a : ℕ) :
    (-1 : k) ^ a * (c : k) * d ^ s = 0 ↔ p ∣ c := by
  rw [← CharP.cast_eq_zero_iff k p c]
  have h1 : (-1 : k) ^ a ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  have h2 : d ^ s ≠ 0 := pow_ne_zero _ hd
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h h1
      · exact h
    · exact absurd h h2
  · intro h
    rw [h]
    simp

lemma mo331734_two {k : Type} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p]
    (e : Fin 2 → ℕ) (he : ∀ i, 1 < e i ∧ e i < p) :
    (∃ P : Fin 2 → k, Function.Injective P ∧ ∀ j, res e P j = 0) ↔ p + 2 ≤ e 0 + e 1 := by
  obtain ⟨h0, h0'⟩ := he 0
  obtain ⟨h1, h1'⟩ := he 1
  obtain ⟨a, ha⟩ : ∃ a, e 0 = a + 1 := ⟨e 0 - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, e 1 = b + 1 := ⟨e 1 - 1, by omega⟩
  constructor
  · rintro ⟨P, hP, h⟩
    have hne : P 0 ≠ P 1 := fun h' => absurd (hP h') (by decide)
    have := h 0
    rw [mo331734_res2_0 P hne e a b ha hb,
      mo331734_zero_iff (p := p) _ _ _ (sub_ne_zero.2 hne |> inv_ne_zero)] at this
    have := (mo331734_dvd hp a b (by omega) (by omega)).1 this
    omega
  · intro h
    have hne : (![0, 1] : Fin 2 → k) 0 ≠ (![0, 1] : Fin 2 → k) 1 := by simp
    refine ⟨![0, 1], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · intro j
      fin_cases j
      · show res e ![0, 1] 0 = 0
        rw [mo331734_res2_0 _ hne e a b ha hb,
          mo331734_zero_iff (p := p) _ _ _ (sub_ne_zero.2 hne |> inv_ne_zero)]
        exact (mo331734_dvd hp a b (by omega) (by omega)).2 (by omega)
      · show res e ![0, 1] 1 = 0
        rw [mo331734_res2_1 _ hne e a b ha hb,
          mo331734_zero_iff (p := p) _ _ _ (sub_ne_zero.2 hne.symm |> inv_ne_zero)]
        have := (mo331734_dvd hp b a (by omega) (by omega)).2 (by omega)
        exact this

theorem OMA.solution : type_of% @OMA.S_mo_331734.main := by
  intro p hp k _ _ _
  refine ⟨fun e he => mo331734_two hp e he, ?_⟩
  rintro rfl
  refine ⟨by norm_num, ?_⟩
  rintro ⟨P, hP, h⟩
  have hc : (2 : k) ≠ 0 := by
    intro h2
    have := (CharP.cast_eq_zero_iff k 5 2).1 (by exact_mod_cast h2)
    omega
  have h5 : (5 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 5
  have E0 := mo331734_res0 hc P hP (h 0)
  have E1 := mo331734_res1 hc P hP (h 1)
  have d : ∀ i j : Fin 4, i ≠ j → P i - P j ≠ 0 := fun i j hij =>
    sub_ne_zero.2 fun h' => hij (hP h')
  have e01 : P 0 - P 3 - (P 1 - P 3) = P 0 - P 1 := by ring
  have e02 : P 0 - P 3 - (P 2 - P 3) = P 0 - P 2 := by ring
  have e10 : P 1 - P 3 - (P 0 - P 3) = P 1 - P 0 := by ring
  have e12 : P 1 - P 3 - (P 2 - P 3) = P 1 - P 2 := by ring
  exact mo331734_contra h5 (P 0 - P 3) (P 1 - P 3) (P 2 - P 3) (d 0 3 (by decide))
    (d 1 3 (by decide)) (d 2 3 (by decide)) (by rw [e01]; exact d 0 1 (by decide))
    (by rw [e02]; exact d 0 2 (by decide)) (by rw [e12]; exact d 1 2 (by decide))
    (by rw [e01, e02]; exact E0) (by rw [e10, e12]; exact E1)
