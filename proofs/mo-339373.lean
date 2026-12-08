import OMAStatements.S_mo_339373

open OMA.S_mo_339373

namespace OMA.P339373

noncomputable def tm (i : ℕ) : ℝ := Real.sin (((i - 1).factorial : ℝ) * (Real.pi / 2) / i) ^ 2

noncomputable def ee (i : ℕ) : ℝ := tm i - if i.Prime then 1 else 0

lemma wilson_odd (p : ℕ) (hp : p.Prime) : ∃ m : ℕ, (p - 1).factorial + 1 = (2 * m + 1) * p := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  have h2 : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h1]; ring
  obtain ⟨k, hk⟩ := h2
  rcases hp.eq_two_or_odd' with h | h
  · subst h
    have : k = 1 := by
      simp at hk
      omega
    exact ⟨0, by simp⟩
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      rcases h with ⟨c, hc⟩
      omega
    have hev : 2 ∣ (p - 1).factorial := Nat.dvd_factorial (by norm_num) (by omega)
    have hodd : Odd (p * k) := by
      rw [← hk]
      obtain ⟨c, hc⟩ := hev
      exact ⟨c, by omega⟩
    have hk' : Odd k := (Nat.odd_mul.mp hodd).2
    obtain ⟨m, hm⟩ := hk'
    exact ⟨m, by rw [hk, hm]; ring⟩

lemma tm_prime (p : ℕ) (hp : p.Prime) : tm p = 1 - Real.sin (Real.pi / (2 * p)) ^ 2 := by
  obtain ⟨m, hm⟩ := wilson_odd p hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm' : (((p - 1).factorial : ℕ) : ℝ) = (2 * m + 1) * p - 1 := by
    have : (((p - 1).factorial + 1 : ℕ) : ℝ) = (((2 * m + 1) * p : ℕ) : ℝ) := by rw [hm]
    push_cast at this
    linarith
  have hang : ((((p - 1).factorial : ℕ) : ℝ)) * (Real.pi / 2) / p
      = (Real.pi / 2 - Real.pi / (2 * p)) + (m : ℝ) * Real.pi := by
    rw [hm']
    field_simp
    ring
  unfold tm
  rw [hang, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub]
  have h1 := Real.sin_sq_add_cos_sq (Real.pi / (2 * p))
  have : ((-1 : ℝ) ^ m * Real.cos (Real.pi / (2 * p))) ^ 2 = Real.cos (Real.pi / (2 * p)) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
    simp
  rw [this]
  linarith

lemma dvd2 {x y N : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ N) : x * y ∣ N.factorial := by
  have h1 : x ∣ (y - 1).factorial := Nat.dvd_factorial hx (by omega)
  have h2 : x * y ∣ y.factorial := by
    obtain ⟨c, hc⟩ := h1
    refine ⟨c, ?_⟩
    have : y.factorial = y * (y - 1).factorial := by
      obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      simp [Nat.factorial_succ]
    rw [this, hc]; ring
  exact h2.trans (Nat.factorial_dvd_factorial hy)

lemma dvd3 {x y z N : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hz : z ≤ N) :
    x * y * z ∣ N.factorial := by
  have h1 : x * y ∣ (z - 1).factorial := dvd2 hx hxy (by omega)
  have h2 : x * y * z ∣ z.factorial := by
    obtain ⟨c, hc⟩ := h1
    refine ⟨c, ?_⟩
    have : z.factorial = z * (z - 1).factorial := by
      obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
      simp [Nat.factorial_succ]
    rw [this, hc]; ring
  exact h2.trans (Nat.factorial_dvd_factorial hz)

lemma two_dvd_comp (i : ℕ) (hi : 2 ≤ i) (hnp : ¬ i.Prime) (h4 : i ≠ 4) :
    2 * i ∣ (i - 1).factorial := by
  set a := i.minFac with ha
  have ha2 : 2 ≤ a := (Nat.minFac_prime (by omega)).two_le
  obtain ⟨b, hb⟩ : a ∣ i := Nat.minFac_dvd i
  have hsq0 : a ^ 2 ≤ i := Nat.minFac_sq_le_self (by omega) hnp
  have hsq : a * a ≤ i := by nlinarith [hsq0]
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    nlinarith
  have hbi : b < i := by nlinarith
  have hi' : i = a * b := hb
  rcases Nat.lt_or_ge a b with hlt | hge
  · rcases Nat.lt_or_ge 2 a with h3 | h3
    · have := dvd3 (x := 2) (y := a) (z := b) (N := i - 1) (by norm_num) h3 hlt (by omega)
      have e : 2 * i = 2 * a * b := by rw [hi']; ring
      rw [e]; exact this
    · have ha2' : a = 2 := by omega
      rw [ha2'] at hi'
      by_cases hb3 : b = 3
      · subst hb3
        have : i = 6 := by omega
        subst this
        decide
      by_cases hb4 : b = 4
      · subst hb4
        have : i = 8 := by omega
        subst this
        decide
      have hb5 : 4 < b := by omega
      have := dvd2 (x := 4) (y := b) (N := i - 1) (by norm_num) hb5 (by omega)
      have e : 2 * i = 4 * b := by rw [hi']; ring
      rw [e]; exact this
  · have hab' : a = b := le_antisymm hab hge
    subst hab'
    have ha3 : 3 ≤ a := by
      by_contra hlt
      have h2a : a = 2 := by omega
      rw [h2a] at hi'
      exact h4 (by omega)
    have h3a : 3 * a ≤ a * a := by nlinarith
    have := dvd2 (x := a) (y := 2 * a) (N := i - 1) (by omega) (by omega) (by omega)
    have e : 2 * i = a * (2 * a) := by rw [hi']; ring
    rw [e]; exact this

lemma tm_comp (i : ℕ) (hi : 2 ≤ i) (h : 2 * i ∣ (i - 1).factorial) : tm i = 0 := by
  obtain ⟨m, hm⟩ := h
  have hi0 : (i : ℝ) ≠ 0 := by positivity
  have hm' : (((i - 1).factorial : ℕ) : ℝ) = 2 * i * m := by exact_mod_cast hm
  unfold tm
  rw [hm']
  have : 2 * (i : ℝ) * m * (Real.pi / 2) / i = (m : ℝ) * Real.pi := by
    field_simp
  rw [this, Real.sin_nat_mul_pi]
  simp

lemma ee_one : ee 1 = 1 := by
  unfold ee tm
  simp [Nat.not_prime_one]

lemma ee_four : ee 4 = 1 / 2 := by
  unfold ee tm
  have : ((((4 - 1).factorial : ℕ) : ℝ)) * (Real.pi / 2) / ((4 : ℕ) : ℝ) = Real.pi - Real.pi / 4 := by
    simp [Nat.factorial]
    ring
  rw [this, Real.sin_pi_sub]
  have h4 : ¬ Nat.Prime 4 := by decide
  simp only [h4, if_false]
  have : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  rw [this]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma ee_two : ee 2 = -(1 / 2) := by
  unfold ee tm
  have : ((((2 - 1).factorial : ℕ) : ℝ)) * (Real.pi / 2) / ((2 : ℕ) : ℝ) = Real.pi / 4 := by
    simp [Nat.factorial]
    ring
  rw [this]
  have h4 : Nat.Prime 2 := Nat.prime_two
  simp only [h4, if_true]
  have : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  rw [this]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma ee_upper (i : ℕ) (hi : 1 ≤ i) : ee i ≤ (if i = 1 then 1 else 0) + (if i = 4 then 1 / 2 else 0) := by
  by_cases h1 : i = 1
  · subst h1; simp [ee_one]
  by_cases h4 : i = 4
  · subst h4; simp [ee_four]
  have hi2 : 2 ≤ i := by omega
  simp only [h1, h4, if_false, add_zero]
  by_cases hp : i.Prime
  · unfold ee
    rw [tm_prime i hp]
    simp only [hp, if_true]
    nlinarith [sq_nonneg (Real.sin (Real.pi / (2 * i)))]
  · unfold ee
    rw [tm_comp i hi2 (two_dvd_comp i hi2 hp h4)]
    simp [hp]

lemma ee_lower (i : ℕ) (hi : 3 ≤ i) : -(5 / (2 * ((i : ℝ) * (i - 1)))) ≤ ee i := by
  have hi1 : (1 : ℝ) < i := by exact_mod_cast (by omega : 1 < i)
  have hipos : (0 : ℝ) < (i : ℝ) * (i - 1) := by nlinarith
  by_cases h4 : i = 4
  · subst h4
    rw [ee_four]
    have : 0 < 5 / (2 * (((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 1))) := by norm_num
    linarith
  by_cases hp : i.Prime
  · unfold ee
    rw [tm_prime i hp]
    simp only [hp, if_true]
    have hx0 : 0 ≤ Real.pi / (2 * i) := by positivity
    have hs : Real.sin (Real.pi / (2 * i)) ≤ Real.pi / (2 * i) := Real.sin_le hx0
    have hs0 : 0 ≤ Real.sin (Real.pi / (2 * i)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi hx0
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hsq : Real.sin (Real.pi / (2 * i)) ^ 2 ≤ (Real.pi / (2 * i)) ^ 2 := by
      nlinarith
    have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have hi0 : (0 : ℝ) < i := by linarith
    have h5 : (Real.pi / (2 * i)) ^ 2 ≤ 5 / (2 * ((i : ℝ) * (i - 1))) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · unfold ee
    rw [tm_comp i (by omega) (two_dvd_comp i (by omega) hp h4)]
    simp only [hp, if_false]
    have : 0 < 5 / (2 * ((i : ℝ) * (i - 1))) := by positivity
    linarith

lemma sub_eq (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, tm i - (Nat.primeCounting n : ℝ)
    = ∑ i ∈ Finset.Icc 1 n, ee i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have : (Nat.primeCounting (n + 1) : ℝ) = Nat.primeCounting n + if (n + 1).Prime then 1 else 0 := by
      simp only [Nat.primeCounting, Nat.primeCounting']
      rw [Nat.count_succ]
      by_cases h : (n + 1).Prime <;> simp [h, add_comm]
    rw [this]
    have e : ee (n + 1) = tm (n + 1) - if (n + 1).Prime then 1 else 0 := rfl
    rw [e]
    linarith

lemma G_upper (n : ℕ) : ∑ i ∈ Finset.Icc 1 n, ee i ≤ 1 + (if 4 ≤ n then 1 / 2 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := ee_upper (n + 1) (by omega)
    by_cases h1 : n + 1 = 1
    · have hn : n = 0 := by omega
      subst hn
      simp [ee_one]
    by_cases h4 : n + 1 = 4
    · have hn : n = 3 := by omega
      subst hn
      have : ∑ i ∈ Finset.Icc 1 3, ee i ≤ 1 := by simpa using ih
      simp [ee_four]
      linarith
    simp only [h1, h4, if_false, add_zero] at this
    by_cases hn : 4 ≤ n
    · have : 4 ≤ n + 1 := by omega
      simp only [hn, this, if_true] at ih ⊢
      linarith
    · have hn2 : ¬ 4 ≤ n + 1 := by omega
      simp only [hn, hn2, if_false] at ih ⊢
      linarith

lemma G_lower (n : ℕ) (hn : 2 ≤ n) :
    -(7 / 4 - 5 / (2 * (n : ℝ))) ≤ ∑ i ∈ Finset.Icc 1 n, ee i := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : ∑ i ∈ Finset.Icc 1 2, ee i = 1 / 2 := by
      rw [show Finset.Icc 1 2 = {1, 2} by decide]
      simp [ee_one, ee_two]
      norm_num
    rw [this]; norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have h := ee_lower (n + 1) (by omega)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have e : 5 / (2 * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1))) = 5 / (2 * (n : ℝ)) - 5 / (2 * ((n : ℝ) + 1)) := by
      push_cast
      have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [show (n : ℝ) + 1 - 1 = n by ring]
      field_simp
      ring
    rw [e] at h
    push_cast
    linarith

end OMA.P339373

open OMA.P339373 in
theorem OMA.solution : type_of% @OMA.S_mo_339373.main := by
  intro n hn
  have hS : S n (Real.pi / 2) = ∑ i ∈ Finset.Icc 1 n, tm i := rfl
  have h := sub_eq n
  rw [hS, h, abs_le]
  have hu := G_upper n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu' : (if 4 ≤ n then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := by split_ifs <;> norm_num
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · have : n = 1 := by omega
    subst this
    simp [ee_one]
    norm_num
  · have hl := G_lower n h2
    have : 0 < 5 / (2 * (n : ℝ)) := by positivity
    constructor <;> linarith
