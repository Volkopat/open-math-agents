import OMAStatements.S_mo_141666

open OMA.S_mo_141666

noncomputable def gg (m : ℕ) (x : ℝ) : ℝ := Real.sin (Real.pi * (Real.Gamma x + 1) / (m : ℝ))

lemma wil (m : ℕ) (hm : 2 ≤ m) : m.Prime ↔ m ∣ (m - 1).factorial + 1 := by
  rw [Nat.prime_iff_fac_equiv_neg_one (by omega), ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    exact eq_neg_of_add_eq_zero_left h

lemma floor_eq' (m : ℕ) (x : ℝ) (h1 : (m : ℝ) ≤ x) (h2 : x < m + 1) : ⌊x⌋ = (m : ℤ) := by
  rw [Int.floor_eq_iff]
  push_cast
  exact ⟨h1, h2⟩

lemma f_eq (m : ℕ) (x : ℝ) (h1 : (m : ℝ) ≤ x) (h2 : x < m + 1) : f x = gg m x := by
  unfold f gg
  rw [floor_eq' m x h1 h2]
  simp

lemma gamma_nat (m : ℕ) (hm : 1 ≤ m) : Real.Gamma m = ((m - 1).factorial : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa using Real.Gamma_nat_eq_factorial k

lemma gg_zero (m k : ℕ) (hm : 2 ≤ m) (hk : (m - 1).factorial + 1 = m * k) : gg m m = 0 := by
  unfold gg
  rw [gamma_nat m (by omega)]
  have h : (((m - 1).factorial : ℕ) : ℝ) + 1 = m * k := by exact_mod_cast hk
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    exact this.ne'
  rw [h]
  have : Real.pi * ((m : ℝ) * (k : ℝ)) / (m : ℝ) = (k : ℝ) * Real.pi := by
    field_simp
  rw [this]
  exact Real.sin_nat_mul_pi k

lemma gg_shift (m k : ℕ) (hm : 2 ≤ m) (hk : (m - 1).factorial + 1 = m * k) (x : ℝ) :
    gg m x = (-1) ^ k * Real.sin (Real.pi * (Real.Gamma x - Real.Gamma m) / m) := by
  unfold gg
  rw [gamma_nat m (by omega)]
  have h : (((m - 1).factorial : ℕ) : ℝ) + 1 = m * k := by exact_mod_cast hk
  have hm0 : (m : ℝ) ≠ 0 := by
    have : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    exact this.ne'
  have e : Real.Gamma x + 1 = (Real.Gamma x - (((m - 1).factorial : ℕ) : ℝ)) + m * k := by
    linarith
  have : Real.pi * (Real.Gamma x + 1) / (m : ℝ)
      = Real.pi * (Real.Gamma x - (((m - 1).factorial : ℕ) : ℝ)) / (m : ℝ) + (k : ℝ) * Real.pi := by
    rw [e]
    field_simp
  rw [this, Real.sin_add_nat_mul_pi]

lemma gamma_upper (m : ℕ) (hm : 2 ≤ m) (x : ℝ) (h1 : (m : ℝ) < x) (h2 : x ≤ m + 1) :
    Real.Gamma x - Real.Gamma m
      ≤ ((m.factorial : ℝ) - (((m - 1).factorial : ℕ) : ℝ)) * (x - m) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have := Real.convexOn_Gamma.secant_mono (a := (m : ℝ)) (x := x) (y := (m : ℝ) + 1)
    (Set.mem_Ioi.2 hmpos) (Set.mem_Ioi.2 (by linarith)) (Set.mem_Ioi.2 (by linarith))
    h1.ne' (by intro h; linarith) h2
  have h3 : ((m : ℝ) + 1 - m) = 1 := by ring
  rw [h3, div_one, Real.Gamma_nat_eq_factorial, gamma_nat m (by omega)] at this
  rw [div_le_iff₀ (by linarith)] at this
  rw [gamma_nat m (by omega)]
  linarith

lemma gamma_lower (m : ℕ) (hm : 2 ≤ m) :
    ∃ s : ℝ, 0 < s ∧ ∀ x : ℝ, (m : ℝ) < x → x ≤ m + 1 →
      s * (x - m) ≤ Real.Gamma x - Real.Gamma m := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hex : ∃ a : ℝ, 0 < a ∧ a < m ∧ Real.Gamma a < Real.Gamma m := by
    by_cases h2 : m = 2
    · subst h2
      refine ⟨3 / 2, by norm_num, by norm_num, ?_⟩
      have e1 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
        have := Real.Gamma_add_one (s := 1 / 2) (by norm_num)
        rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at this
        exact this
      have e2 : Real.Gamma ((2 : ℕ) : ℝ) = 1 := by
        rw [gamma_nat 2 (by omega)]
        simp
      rw [e2, e1, Real.Gamma_one_half_eq]
      have hpi := Real.pi_lt_d2
      have : Real.sqrt Real.pi < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num at hpi ⊢
        linarith
      linarith
    · refine ⟨((m - 1 : ℕ) : ℝ), ?_, ?_, ?_⟩
      · exact Nat.cast_pos.2 (by omega)
      · exact Nat.cast_lt.2 (by omega)
      · rw [gamma_nat (m - 1) (by omega), gamma_nat m (by omega)]
        have : (m - 1 - 1).factorial < (m - 1).factorial :=
          (Nat.factorial_lt (by omega)).2 (by omega)
        exact_mod_cast this
  obtain ⟨a, ha0, ham, hGa⟩ := hex
  refine ⟨(Real.Gamma m - Real.Gamma a) / (m - a), div_pos (by linarith) (by linarith), ?_⟩
  intro x h1 h2
  have := Real.convexOn_Gamma.secant_mono (a := (m : ℝ)) (x := a) (y := x)
    (Set.mem_Ioi.2 hmpos) (Set.mem_Ioi.2 ha0) (Set.mem_Ioi.2 (by linarith))
    ham.ne (by intro h; linarith) (by linarith)
  have e : (Real.Gamma a - Real.Gamma m) / (a - m) = (Real.Gamma m - Real.Gamma a) / (m - a) := by
    rw [← neg_div_neg_eq]
    ring_nf
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)] at this
  have h3 : 0 < (x - m) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

lemma prime_lower (m k : ℕ) (hm : 2 ≤ m) (hk : (m - 1).factorial + 1 = m * k) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, (m : ℝ) < x → x < m + δ →
      c * (x - m) ≤ |gg m x| := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  obtain ⟨s, hs, hsl⟩ := gamma_lower m hm
  set U : ℝ := |(m.factorial : ℝ) - (((m - 1).factorial : ℕ) : ℝ)| + 1 with hU
  have hUpos : 0 < U := by positivity
  refine ⟨2 * s / m, by positivity, min 1 (m / (2 * U)), by positivity, ?_⟩
  intro x h1 h2
  have hd1 : x - m < 1 := by
    have := min_le_left 1 ((m : ℝ) / (2 * U))
    linarith
  have hd2 : x - m < m / (2 * U) := by
    have := min_le_right 1 ((m : ℝ) / (2 * U))
    linarith
  have hup := gamma_upper m hm x h1 (by linarith)
  have hlow := hsl x h1 (by linarith)
  have hxm : 0 < x - m := by linarith
  have hUle : ((m.factorial : ℝ) - (((m - 1).factorial : ℕ) : ℝ)) ≤ U := by
    have := le_abs_self ((m.factorial : ℝ) - (((m - 1).factorial : ℕ) : ℝ))
    rw [hU]
    linarith
  have hGx : Real.Gamma x - Real.Gamma m ≤ m / 2 := by
    have h4 : (x - m) * U ≤ m / 2 := by
      have : (x - m) * (2 * U) < m := by
        rw [lt_div_iff₀ (by positivity)] at hd2
        exact hd2
      linarith
    have h5 : ((m.factorial : ℝ) - (((m - 1).factorial : ℕ) : ℝ)) * (x - m) ≤ U * (x - m) :=
      mul_le_mul_of_nonneg_right hUle hxm.le
    nlinarith
  rw [gg_shift m k hm hk x, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hy0 : 0 ≤ Real.pi * (Real.Gamma x - Real.Gamma m) / m := by
    have : 0 ≤ Real.Gamma x - Real.Gamma m := by nlinarith
    positivity
  have hy1 : Real.pi * (Real.Gamma x - Real.Gamma m) / m ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hmpos]
    have := Real.pi_pos
    nlinarith
  have hsin := Real.mul_le_sin hy0 hy1
  rw [abs_of_nonneg (le_trans (by positivity) hsin)]
  refine le_trans ?_ hsin
  have e : 2 / Real.pi * (Real.pi * (Real.Gamma x - Real.Gamma m) / m)
      = 2 * (Real.Gamma x - Real.Gamma m) / m := by
    field_simp
  rw [e, div_mul_eq_mul_div, mul_assoc]
  rw [div_le_div_iff_of_pos_right hmpos]
  nlinarith

lemma prime_upper (m k : ℕ) (hm : 2 ≤ m) (hk : (m - 1).factorial + 1 = m * k) :
    ∃ C : ℝ, ∀ x : ℝ, (m : ℝ) < x → x < m + 1 → |gg m x| ≤ C * (x - m) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  obtain ⟨s, hs, hsl⟩ := gamma_lower m hm
  refine ⟨Real.pi * ((m.factorial : ℝ) - (((m - 1).factorial : ℕ) : ℝ)) / m, ?_⟩
  intro x h1 h2
  have hup := gamma_upper m hm x h1 (by linarith)
  have hlow := hsl x h1 (by linarith)
  have hxm : 0 < x - m := by linarith
  rw [gg_shift m k hm hk x, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hy0 : 0 ≤ Real.pi * (Real.Gamma x - Real.Gamma m) / m := by
    have : 0 ≤ Real.Gamma x - Real.Gamma m := by nlinarith
    positivity
  refine le_trans (Real.abs_sin_le_abs) ?_
  rw [abs_of_nonneg hy0]
  rw [div_le_iff₀ hmpos]
  have e : Real.pi * ((m.factorial : ℝ) - (((m - 1).factorial : ℕ) : ℝ)) / m * (x - m) * m
      = Real.pi * (((m.factorial : ℝ) - (((m - 1).factorial : ℕ) : ℝ)) * (x - m)) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hup Real.pi_pos.le

lemma nonprime_val (m : ℕ) (hm : 2 ≤ m) (hk : ¬ m ∣ (m - 1).factorial + 1) : gg m m ≠ 0 := by
  intro h
  unfold gg at h
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h
  rw [gamma_nat m (by omega)] at hj
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega : 0 < m)).ne'
  have hpi := Real.pi_pos.ne'
  have h1 : (j : ℝ) * m = (((m - 1).factorial : ℕ) : ℝ) + 1 := by
    field_simp at hj
    nlinarith [hj, Real.pi_pos]
  have h2 : j * (m : ℤ) = (((m - 1).factorial + 1 : ℕ) : ℤ) := by
    exact_mod_cast h1
  apply hk
  have h3 : (m : ℤ) ∣ (((m - 1).factorial + 1 : ℕ) : ℤ) := ⟨j, by rw [← h2]; ring⟩
  exact Int.natCast_dvd_natCast.1 h3

lemma nonprime_near (m : ℕ) (hm : 2 ≤ m) (hk : ¬ m ∣ (m - 1).factorial + 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, (m : ℝ) ≤ x → x < m + δ → c ≤ |gg m x| := by
  have hne := nonprime_val m hm hk
  have hpos : 0 < |gg m m| := abs_pos.2 hne
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hG : ContinuousAt Real.Gamma (m : ℝ) := by
    refine (Real.differentiableAt_Gamma ?_).continuousAt
    intro l h
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith
  have hc : ContinuousAt (fun x : ℝ => Real.pi * (Real.Gamma x + 1) / (m : ℝ)) (m : ℝ) :=
    ((hG.add continuousAt_const).const_mul _).div_const _
  have hcont : ContinuousAt (gg m) (m : ℝ) := by
    have := Real.continuous_sin.continuousAt.comp hc
    exact this
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont (|gg m m| / 2) (by positivity)
  refine ⟨|gg m m| / 2, by positivity, δ, hδ, ?_⟩
  intro x h1 h2
  have hd : dist x m < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have := hball hd
  rw [Real.dist_eq] at this
  have h5 : |gg m m| - |gg m x| ≤ |gg m x - gg m m| := by
    have := abs_sub_abs_le_abs_sub (gg m m) (gg m x)
    rw [abs_sub_comm (gg m m) (gg m x)] at this
    exact this
  linarith

lemma contra (c C δ : ℝ) (hc : 0 < c) (hδ : 0 < δ)
    (h : ∀ u : ℝ, 0 < u → u < δ → c * u ≤ C * u ^ 2) : False := by
  set u : ℝ := min (δ / 2) (c / (2 * (|C| + 1))) with hu
  have hC : 0 < |C| + 1 := by positivity
  have hu0 : 0 < u := lt_min (by positivity) (by positivity)
  have hu1 : u < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hu2 : u ≤ c / (2 * (|C| + 1)) := min_le_right _ _
  have h1 := h u hu0 hu1
  have h2 : c ≤ C * u := by nlinarith
  have h3 : C * u ≤ |C| * u := mul_le_mul_of_nonneg_right (le_abs_self C) hu0.le
  have h4 : u * (2 * (|C| + 1)) ≤ c := by
    rwa [le_div_iff₀ (by positivity)] at hu2
  nlinarith [abs_nonneg C]

theorem OMA.solution : type_of% @OMA.S_mo_141666.main := by
  intro n hn
  have hn2 : 2 ≤ n + 2 := by omega
  have key : ∀ x : ℝ, (n : ℝ) ≤ x → x < n + 1 → t x = gg n x * gg (n + 2) (x + 2) := by
    intro x h1 h2
    unfold t
    rw [f_eq n x h1 h2, f_eq (n + 2) (x + 2) (by push_cast; linarith) (by push_cast; linarith)]
  have hcast : (((n + 2 : ℕ)) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  have wn := wil n hn
  have wq := wil (n + 2) hn2
  constructor
  · rintro ⟨h0, C, δ, hδ, hb⟩
    by_cases hp : n.Prime
    · by_cases hq : (n + 2).Prime
      · exact ⟨hp, hq⟩
      · exfalso
        obtain ⟨k, hk⟩ := wn.1 hp
        obtain ⟨c1, hc1, δ1, hδ1, hl1⟩ := prime_lower n k hn hk
        obtain ⟨c2, hc2, δ2, hδ2, hl2⟩ := nonprime_near (n + 2) hn2 (fun h => hq (wq.2 h))
        refine contra (c1 * c2) C (min (min δ δ1) (min δ2 1)) (by positivity)
          (lt_min (lt_min hδ hδ1) (lt_min hδ2 one_pos)) ?_
        intro u hu0 hu1
        have hu_δ : u < δ := lt_of_lt_of_le hu1 ((min_le_left _ _).trans (min_le_left _ _))
        have hu_δ1 : u < δ1 := lt_of_lt_of_le hu1 ((min_le_left _ _).trans (min_le_right _ _))
        have hu_δ2 : u < δ2 := lt_of_lt_of_le hu1 ((min_le_right _ _).trans (min_le_left _ _))
        have hu_1 : u < 1 := lt_of_lt_of_le hu1 ((min_le_right _ _).trans (min_le_right _ _))
        have e1 := hl1 ((n : ℝ) + u) (by linarith) (by linarith)
        have e2 := hl2 ((n : ℝ) + u + 2) (by rw [hcast]; linarith) (by rw [hcast]; linarith)
        have e3 := hb ((n : ℝ) + u) (by linarith) (by linarith)
        rw [key _ (by linarith) (by linarith), abs_mul] at e3
        have e1' : c1 * u ≤ |gg n ((n : ℝ) + u)| := by
          have := e1
          rwa [add_sub_cancel_left] at this
        have e4 : c1 * u * c2 ≤ |gg n ((n : ℝ) + u)| * |gg (n + 2) ((n : ℝ) + u + 2)| :=
          mul_le_mul e1' e2 hc2.le (abs_nonneg _)
        have e5 : (n : ℝ) + u - n = u := by ring
        rw [e5] at e3
        nlinarith
    · exfalso
      by_cases hq : (n + 2).Prime
      · obtain ⟨k, hk⟩ := wq.1 hq
        obtain ⟨c1, hc1, δ1, hδ1, hl1⟩ := prime_lower (n + 2) k hn2
          hk
        obtain ⟨c2, hc2, δ2, hδ2, hl2⟩ := nonprime_near n hn (fun h => hp (wn.2 h))
        refine contra (c2 * c1) C (min (min δ δ1) (min δ2 1)) (by positivity)
          (lt_min (lt_min hδ hδ1) (lt_min hδ2 one_pos)) ?_
        intro u hu0 hu1
        have hu_δ : u < δ := lt_of_lt_of_le hu1 ((min_le_left _ _).trans (min_le_left _ _))
        have hu_δ1 : u < δ1 := lt_of_lt_of_le hu1 ((min_le_left _ _).trans (min_le_right _ _))
        have hu_δ2 : u < δ2 := lt_of_lt_of_le hu1 ((min_le_right _ _).trans (min_le_left _ _))
        have hu_1 : u < 1 := lt_of_lt_of_le hu1 ((min_le_right _ _).trans (min_le_right _ _))
        have e1 := hl1 ((n : ℝ) + u + 2) (by rw [hcast]; linarith) (by rw [hcast]; linarith)
        have e2 := hl2 ((n : ℝ) + u) (by linarith) (by linarith)
        have e3 := hb ((n : ℝ) + u) (by linarith) (by linarith)
        rw [key _ (by linarith) (by linarith), abs_mul] at e3
        have e1' : c1 * u ≤ |gg (n + 2) ((n : ℝ) + u + 2)| := by
          have := e1
          rw [hcast] at this
          have e6 : (n : ℝ) + u + 2 - ((n : ℝ) + 2) = u := by ring
          rwa [e6] at this
        have e4 : c2 * (c1 * u) ≤ |gg n ((n : ℝ) + u)| * |gg (n + 2) ((n : ℝ) + u + 2)| :=
          mul_le_mul e2 e1' (by positivity) (abs_nonneg _)
        have e5 : (n : ℝ) + u - n = u := by ring
        rw [e5] at e3
        nlinarith
      · have h1 := key n le_rfl (by linarith)
        rw [h1] at h0
        have a1 := nonprime_val n hn (fun h => hp (wn.2 h))
        have a2 := nonprime_val (n + 2) hn2 (fun h => hq (wq.2 h))
        rw [hcast] at a2
        exact mul_ne_zero a1 a2 h0
  · rintro ⟨hp, hq⟩
    obtain ⟨k, hk⟩ := wn.1 hp
    obtain ⟨k2, hk2⟩ := wq.1 hq
    have hk' : (n - 1).factorial + 1 = n * k := hk
    have hk2' : (n + 2 - 1).factorial + 1 = (n + 2) * k2 := hk2
    refine ⟨?_, ?_⟩
    · have h1 := key n le_rfl (by linarith)
      rw [h1, gg_zero n k hn hk', zero_mul]
    · obtain ⟨C1, hC1⟩ := prime_upper n k hn hk'
      obtain ⟨C2, hC2⟩ := prime_upper (n + 2) k2 hn2 hk2'
      refine ⟨C1 * C2, 1, one_pos, ?_⟩
      intro x h1 h2
      have e1 := hC1 x h1 (by linarith)
      have e2 := hC2 (x + 2) (by rw [hcast]; linarith) (by rw [hcast]; linarith)
      rw [hcast] at e2
      have e6 : x + 2 - ((n : ℝ) + 2) = x - n := by ring
      rw [e6] at e2
      rw [key x h1.le (by linarith), abs_mul]
      have := mul_le_mul e1 e2 (abs_nonneg _) (le_trans (abs_nonneg _) e1)
      calc _ ≤ C1 * (x - n) * (C2 * (x - n)) := this
        _ = C1 * C2 * (x - n) ^ 2 := by ring
