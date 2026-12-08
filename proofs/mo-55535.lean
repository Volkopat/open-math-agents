import OMAStatements.S_mo_55535

open OMA.S_mo_55535

namespace OMA.P55535

lemma upper_fin (n : ℕ) (a b : ℝ) : (upperSet n a b).Finite := by
  refine Set.Finite.subset
    (Set.Finite.image (fun p : ℕ × ℕ =>
      (((nint ((p.2 : ℕ) * a + b) - nint ((p.1 : ℕ) * a + b) : ℤ) : ℝ) + 1) / (((p.2 : ℕ) : ℝ) - (p.1 : ℕ)))
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).finite_toSet) ?_
  rintro x ⟨i, j, hi, hij, hj, rfl⟩
  exact ⟨(i, j), by simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]; omega, rfl⟩

lemma lower_fin (n : ℕ) (a b : ℝ) : (lowerSet n a b).Finite := by
  refine Set.Finite.subset
    (Set.Finite.image (fun p : ℕ × ℕ =>
      (((nint ((p.2 : ℕ) * a + b) - nint ((p.1 : ℕ) * a + b) : ℤ) : ℝ) - 1) / (((p.2 : ℕ) : ℝ) - (p.1 : ℕ)))
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).finite_toSet) ?_
  rintro x ⟨i, j, hi, hij, hj, rfl⟩
  exact ⟨(i, j), by simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]; omega, rfl⟩

lemma upper_le {n i j : ℕ} {a b : ℝ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    sInf (upperSet n a b) ≤
      (((nint ((j : ℕ) * a + b) - nint ((i : ℕ) * a + b) : ℤ) : ℝ) + 1) / ((j : ℝ) - i) :=
  csInf_le (upper_fin n a b).bddBelow ⟨i, j, hi, hij, hj, rfl⟩

lemma lower_ge {n i j : ℕ} {a b : ℝ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    (((nint ((j : ℕ) * a + b) - nint ((i : ℕ) * a + b) : ℤ) : ℝ) - 1) / ((j : ℝ) - i) ≤
      sSup (lowerSet n a b) :=
  le_csSup (lower_fin n a b).bddAbove ⟨i, j, hi, hij, hj, rfl⟩

open Real in
lemma nint_even (k : ℕ) (hk : 1 ≤ k) (he : Even k) :
    nint ((Nat.fib k : ℕ) * goldenRatio + 1 / 2) = (Nat.fib (k + 1) : ℤ) := by
  have h := fib_succ_sub_goldenRatio_mul_fib k
  have hpos : 0 < goldenConj ^ k := he.pow_pos goldenConj_ne_zero
  have hle : goldenConj ^ k < 1 := by
    have : |goldenConj| < 1 := by rw [abs_lt]; exact ⟨neg_one_lt_goldenConj, by linarith [goldenConj_neg]⟩
    calc goldenConj ^ k ≤ |goldenConj ^ k| := le_abs_self _
      _ = |goldenConj| ^ k := abs_pow _ _
      _ < 1 := pow_lt_one₀ (abs_nonneg _) this (by omega)
  unfold nint
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> nlinarith

open Real in
lemma nint_odd (k : ℕ) (hk : 1 ≤ k) (ho : Odd k) :
    nint ((Nat.fib k : ℕ) * goldenRatio + 1 / 2) = (Nat.fib (k + 1) : ℤ) + 1 := by
  have h := fib_succ_sub_goldenRatio_mul_fib k
  have hneg : goldenConj ^ k < 0 := ho.pow_neg goldenConj_neg
  have hle : -1 < goldenConj ^ k := by
    have : |goldenConj| < 1 := by rw [abs_lt]; exact ⟨neg_one_lt_goldenConj, by linarith [goldenConj_neg]⟩
    have h2 : |goldenConj| ^ k < 1 := pow_lt_one₀ (abs_nonneg _) this (by omega)
    rw [← abs_pow] at h2
    exact (abs_lt.mp h2).1
  unfold nint
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> nlinarith

noncomputable def R (k : ℕ) : ℝ :=
  (((Nat.fib (k + 4) : ℕ) : ℝ) - (Nat.fib (k + 1) : ℕ)) /
    (((Nat.fib (k + 3) : ℕ) : ℝ) - (Nat.fib k : ℕ))

lemma fib3 (k : ℕ) : ((Nat.fib (k + 3) : ℕ) : ℝ) = 2 * (Nat.fib (k + 1) : ℕ) + (Nat.fib k : ℕ) := by
  have h1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  rw [h1, h2]; push_cast; ring

lemma fib4 (k : ℕ) : ((Nat.fib (k + 4) : ℕ) : ℝ) = 3 * (Nat.fib (k + 1) : ℕ) + 2 * (Nat.fib k : ℕ) := by
  have h1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  rw [h1, h3, h2]; push_cast; ring

lemma fib_lt3 {k : ℕ} (hk : 1 ≤ k) : Nat.fib k < Nat.fib (k + 3) := by
  have h1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have : 0 < Nat.fib (k + 1) := Nat.fib_pos.2 (by omega)
  omega

lemma upper_R {n k : ℕ} (hk : 1 ≤ k) (ho : Odd k) (hn : Nat.fib (k + 3) ≤ n) :
    sInf (upperSet n Real.goldenRatio (1 / 2)) ≤ R k := by
  have hpos : 1 ≤ Nat.fib k := Nat.fib_pos.2 (by omega)
  have h := upper_le (n := n) (a := Real.goldenRatio) (b := 1 / 2) hpos (fib_lt3 hk) hn
  have he : Even (k + 3) := by rcases ho with ⟨t, rfl⟩; exact ⟨t + 2, by omega⟩
  rw [nint_even (k + 3) (by omega) he, nint_odd k hk ho] at h
  refine h.trans (le_of_eq ?_)
  unfold R
  congr 1
  push_cast
  ring

lemma lower_R {n k : ℕ} (hk : 1 ≤ k) (he : Even k) (hn : Nat.fib (k + 3) ≤ n) :
    R k ≤ sSup (lowerSet n Real.goldenRatio (1 / 2)) := by
  have hpos : 1 ≤ Nat.fib k := Nat.fib_pos.2 (by omega)
  have h := lower_ge (n := n) (a := Real.goldenRatio) (b := 1 / 2) hpos (fib_lt3 hk) hn
  have ho : Odd (k + 3) := by rcases he with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
  rw [nint_odd (k + 3) (by omega) ho, nint_even k hk he] at h
  refine le_trans (le_of_eq ?_) h
  unfold R
  congr 1
  push_cast
  ring

open Real in
lemma R_sub (k : ℕ) : R k - goldenRatio =
    2 * goldenConj ^ (k + 1) / (((Nat.fib (k + 3) : ℕ) : ℝ) - (Nat.fib k : ℕ)) := by
  have hm : 0 < ((Nat.fib (k + 3) : ℕ) : ℝ) - (Nat.fib k : ℕ) := by
    have e3 := fib3 k
    have : (0:ℝ) ≤ (Nat.fib (k + 1) : ℕ) := Nat.cast_nonneg _
    have : (0:ℝ) < (Nat.fib (k + 1) : ℕ) := by
      rcases Nat.eq_zero_or_pos (Nat.fib (k + 1)) with h | h
      · exact absurd h (Nat.fib_pos.2 (by omega)).ne'
      · exact_mod_cast h
    have : (Nat.fib k : ℝ) ≤ (Nat.fib (k + 1) : ℕ) := by exact_mod_cast Nat.fib_le_fib_succ
    linarith
  unfold R
  rw [div_sub' hm.ne', ]
  congr 1
  rw [fib4, fib3]
  have h := fib_succ_sub_goldenRatio_mul_fib k
  have hp : goldenConj * goldenRatio = -1 := goldenConj_mul_goldenRatio
  have hs : goldenConj = 1 - goldenRatio := by linarith [goldenRatio_add_goldenConj]
  have hy : (Nat.fib (k + 1) : ℝ) = goldenRatio * Nat.fib k + goldenConj ^ k := by linarith
  rw [pow_succ, hy]
  nlinarith [hp, hs]

open Real in
lemma fib_le_pow (k : ℕ) : ((Nat.fib (k + 1) : ℕ) : ℝ) ≤ goldenRatio ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp [one_lt_goldenRatio.le]
  | more k h1 h2 =>
    have e : Nat.fib (k + 2 + 1) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
    rw [e]; push_cast
    have := goldenRatio_pow_sub_goldenRatio_pow k
    calc _ ≤ goldenRatio ^ k + goldenRatio ^ (k + 1) := add_le_add h1 h2
      _ = goldenRatio ^ (k + 2) := by linarith

open Real in
lemma pow_le_fib (k : ℕ) : goldenRatio ^ k ≤ ((Nat.fib (k + 2) : ℕ) : ℝ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h3 : Nat.fib 3 = 2 := rfl
    simp [h3]; linarith [goldenRatio_lt_two]
  | more k h1 h2 =>
    have e : Nat.fib (k + 2 + 2) = Nat.fib (k + 2) + Nat.fib (k + 1 + 2) := Nat.fib_add_two
    rw [e]; push_cast
    have := goldenRatio_pow_sub_goldenRatio_pow k
    calc goldenRatio ^ (k + 2) = goldenRatio ^ k + goldenRatio ^ (k + 1) := by linarith
      _ ≤ _ := add_le_add h1 h2

open Real in
lemma R_bound (m : ℕ) (n : ℕ) (hn : (n : ℝ) < goldenRatio ^ (m + 2 + 4)) :
    |R (m + 2) - goldenRatio| * (n : ℝ) ^ 2 ≤ 2 * goldenRatio ^ 10 := by
  set k := m + 2 with hk
  have hφ := goldenRatio_pos
  have hψ : |goldenConj| * goldenRatio = 1 := by
    have := goldenConj_mul_goldenRatio
    rw [abs_of_neg goldenConj_neg]; linarith
  have hψ1 : |goldenConj| < 1 := by
    rw [abs_lt]; exact ⟨neg_one_lt_goldenConj, by linarith [goldenConj_neg]⟩
  have hFk : 1 ≤ Nat.fib k := Nat.fib_pos.2 (by omega)
  have hFkR : (1:ℝ) ≤ (Nat.fib k : ℕ) := by exact_mod_cast hFk
  have hF1 : (Nat.fib k : ℝ) ≤ (Nat.fib (k + 1) : ℕ) := by exact_mod_cast Nat.fib_le_fib_succ
  have hm : ((Nat.fib (k + 3) : ℕ) : ℝ) - (Nat.fib k : ℕ) = 2 * (Nat.fib (k + 1) : ℕ) := by
    rw [fib3]; ring
  have hmpos : (Nat.fib k : ℝ) ≤ ((Nat.fib (k + 3) : ℕ) : ℝ) - (Nat.fib k : ℕ) := by
    rw [hm]; linarith
  have hab : |R k - goldenRatio| = 2 * |goldenConj| ^ (k + 1) /
      (((Nat.fib (k + 3) : ℕ) : ℝ) - (Nat.fib k : ℕ)) := by
    rw [R_sub, abs_div, abs_mul, abs_pow, abs_of_pos (by linarith : (0:ℝ) < ((Nat.fib (k + 3) : ℕ) : ℝ) - (Nat.fib k : ℕ))]
    simp
  have hpk : |goldenConj| ^ k * goldenRatio ^ k = 1 := by
    rw [← mul_pow, hψ, one_pow]
  have hpk0 : 0 < |goldenConj| ^ k := pow_pos (abs_pos.2 goldenConj_ne_zero) _
  have hFlow : goldenRatio ^ m ≤ (Nat.fib k : ℝ) := pow_le_fib m
  have hs : |goldenConj| ^ (k + 1) ≤ |goldenConj| ^ k :=
    pow_le_pow_of_le_one (abs_nonneg _) hψ1.le (by omega)
  have hpowm : 0 < goldenRatio ^ m := pow_pos hφ _
  have hb1 : |R k - goldenRatio| ≤ 2 * |goldenConj| ^ k / goldenRatio ^ m := by
    rw [hab]
    calc 2 * |goldenConj| ^ (k + 1) / (((Nat.fib (k + 3) : ℕ) : ℝ) - (Nat.fib k : ℕ))
        ≤ 2 * |goldenConj| ^ k / (Nat.fib k : ℝ) := by
          apply div_le_div₀ (by positivity) (by linarith) (by linarith) hmpos
      _ ≤ 2 * |goldenConj| ^ k / goldenRatio ^ m := by
          apply div_le_div_of_nonneg_left (by positivity) hpowm hFlow
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hn2 : (n : ℝ) ^ 2 ≤ goldenRatio ^ (2 * k + 8) := by
    have : (n : ℝ) ^ 2 ≤ (goldenRatio ^ (k + 4)) ^ 2 := by
      apply pow_le_pow_left₀ hn0 hn.le
    calc _ ≤ _ := this
      _ = _ := by rw [← pow_mul]; ring_nf
  have hkm : goldenRatio ^ k = goldenRatio ^ m * goldenRatio ^ 2 := by rw [hk, pow_add]
  calc |R k - goldenRatio| * (n : ℝ) ^ 2
      ≤ (2 * |goldenConj| ^ k / goldenRatio ^ m) * goldenRatio ^ (2 * k + 8) := by
        apply mul_le_mul hb1 hn2 (by positivity) (by positivity)
    _ = 2 * goldenRatio ^ 10 := by
        have h1 : |goldenConj| ^ k = 1 / goldenRatio ^ k := by
          field_simp; linarith
        rw [h1]
        have : goldenRatio ^ (2 * k + 8) = goldenRatio ^ k * goldenRatio ^ k * goldenRatio ^ 8 := by
          rw [← pow_add, ← pow_add]; ring_nf
        rw [this, hkm]
        field_simp

lemma f_small {n : ℕ} (hn : 2 ≤ n) : f n Real.goldenRatio (1 / 2) ≤ 2 := by
  have h1 := upper_le (n := n) (a := Real.goldenRatio) (b := 1 / 2) (i := 1) (j := 2)
    le_rfl (by norm_num) hn
  have h2 := lower_ge (n := n) (a := Real.goldenRatio) (b := 1 / 2) (i := 1) (j := 2)
    le_rfl (by norm_num) hn
  have hc : (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 1 := by norm_num
  rw [hc] at h1 h2
  simp only [div_one] at h1 h2
  unfold f
  linarith

lemma exists_k0 {n : ℕ} (hn : 8 ≤ n) :
    ∃ k0 : ℕ, 6 ≤ k0 ∧ Nat.fib k0 ≤ n ∧ n < Nat.fib (k0 + 1) := by
  have hex : ∃ k, n < Nat.fib k := ⟨n + 3, by
    have : n + 1 ≤ Nat.fib (n + 3) := Nat.fib_add_two_strictMono.id_le (n + 1)
    omega⟩
  classical
  have hK := Nat.find_spec hex
  have h6 : 7 ≤ Nat.find hex := by
    by_contra hlt
    have : Nat.fib (Nat.find hex) ≤ Nat.fib 6 := Nat.fib_mono (by omega)
    have h8 : Nat.fib 6 = 8 := rfl
    omega
  refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
  · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    omega
  · have : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [this]; exact hK

open Real in
lemma one_side {n k0 k : ℕ} (hk2 : 2 ≤ k) (hk3 : k + 3 ≤ k0) (hk4 : k0 ≤ k + 4)
    (hF : Nat.fib k0 ≤ n) (hF1 : n < Nat.fib (k0 + 1)) :
    Nat.fib (k + 3) ≤ n ∧ |R k - goldenRatio| * (n : ℝ) ^ 2 ≤ 2 * goldenRatio ^ 10 := by
  refine ⟨(Nat.fib_mono hk3).trans hF, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  apply R_bound
  have h1 : ((Nat.fib (k0 + 1) : ℕ) : ℝ) ≤ goldenRatio ^ k0 := fib_le_pow k0
  have h2 : (n : ℝ) < ((Nat.fib (k0 + 1) : ℕ) : ℝ) := by exact_mod_cast hF1
  have h3 : goldenRatio ^ k0 ≤ goldenRatio ^ (m + 2 + 4) :=
    pow_le_pow_right₀ one_lt_goldenRatio.le hk4
  linarith

open Real in
lemma f_large {n : ℕ} (hn : 8 ≤ n) :
    f n goldenRatio (1 / 2) ≤ 4 * goldenRatio ^ 10 / (n : ℝ) ^ 2 := by
  obtain ⟨k0, h6, hF, hF1⟩ := exists_k0 hn
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  obtain ⟨ko, ke, hko, hke, hko1, hko2, hke1, hke2⟩ :
      ∃ ko ke : ℕ, Odd ko ∧ Even ke ∧ k0 ≤ ko + 4 ∧ ko + 3 ≤ k0 ∧ k0 ≤ ke + 4 ∧ ke + 3 ≤ k0 := by
    rcases Nat.even_or_odd (k0 - 4) with he | ho
    · refine ⟨k0 - 3, k0 - 4, ?_, he, by omega, by omega, by omega, by omega⟩
      rcases he with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    · refine ⟨k0 - 4, k0 - 3, ho, ?_, by omega, by omega, by omega, by omega⟩
      rcases ho with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩
  obtain ⟨hFo, hbo⟩ := one_side (n := n) (k0 := k0) (k := ko) (by omega) hko2 hko1 hF hF1
  obtain ⟨hFe, hbe⟩ := one_side (n := n) (k0 := k0) (k := ke) (by omega) hke2 hke1 hF hF1
  have hu := upper_R (n := n) (k := ko) (by omega) hko hFo
  have hl := lower_R (n := n) (k := ke) (by omega) hke hFe
  have hfle : f n goldenRatio (1 / 2) ≤ |R ko - goldenRatio| + |R ke - goldenRatio| := by
    unfold f
    have a1 := le_abs_self (R ko - goldenRatio)
    have a2 := neg_abs_le (R ke - goldenRatio)
    linarith
  rw [le_div_iff₀ hnpos]
  calc f n goldenRatio (1 / 2) * (n : ℝ) ^ 2
      ≤ (|R ko - goldenRatio| + |R ke - goldenRatio|) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hfle hnpos.le
    _ ≤ 4 * goldenRatio ^ 10 := by nlinarith

end OMA.P55535

open OMA.P55535 in
theorem OMA.solution : type_of% @OMA.S_mo_55535.main := by
  refine ⟨4 * Real.goldenRatio ^ 10 + 98, by positivity, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  by_cases h8 : 8 ≤ n
  · refine (f_large h8).trans ?_
    gcongr
    linarith
  · have hf := f_small hn
    have hn7 : (n : ℝ) ≤ 7 := by exact_mod_cast (by omega : n ≤ 7)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hsq : (n : ℝ) ^ 2 ≤ 49 := by nlinarith
    have hg : (0 : ℝ) < Real.goldenRatio ^ 10 := pow_pos Real.goldenRatio_pos _
    rw [le_div_iff₀ hnpos]
    nlinarith
