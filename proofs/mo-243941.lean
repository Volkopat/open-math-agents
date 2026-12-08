import OMAStatements.S_mo_243941

open OMA.S_mo_243941

namespace Mo243941

/-- Telescoping of increments. -/
lemma tele (φ : ℝ → ℝ) (x δ : ℝ) (k : ℕ) :
    φ (x + k * δ) - φ x = ∑ j ∈ Finset.range k, (φ (x + j * δ + δ) - φ (x + j * δ)) := by
  have := Finset.sum_range_sub (fun j : ℕ => φ (x + j * δ)) k
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring_nf

lemma real_aux (φ : ℝ → ℝ) (C : ℝ)
    (h : ∀ s t δ : ℝ, φ s + φ t - φ (s + δ) - φ (t - δ) ≤ C * δ ^ 2) :
    φ 1 + φ (-1) = 2 * φ 0 := by
  have key : ∀ k : ℕ, 0 < k →
      |(φ 1 - φ 0) - (φ 0 - φ (-1))| ≤ C / k := by
    intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    set δ : ℝ := 1 / k with hδ
    have hkδ : (k : ℝ) * δ = 1 := by rw [hδ]; field_simp
    have t1 := tele φ 0 δ k
    have t2 := tele φ (-1) δ k
    rw [hkδ] at t1 t2
    have e1 : (-1 : ℝ) + 1 = 0 := by norm_num
    rw [zero_add] at t1
    rw [e1] at t2
    have hdiff : (φ 1 - φ 0) - (φ 0 - φ (-1)) =
        ∑ j ∈ Finset.range k, ((φ (0 + j * δ + δ) - φ (0 + j * δ)) -
          (φ (-1 + j * δ + δ) - φ (-1 + j * δ))) := by
      rw [Finset.sum_sub_distrib, ← t1, ← t2]
    have hb : ∀ x y : ℝ, (φ (x + δ) - φ x) - (φ (y + δ) - φ y) ≤ C * δ ^ 2 := by
      intro x y
      have := h y (x + δ) δ
      have e : x + δ - δ = x := by ring
      rw [e] at this
      linarith
    have hup : (φ 1 - φ 0) - (φ 0 - φ (-1)) ≤ C / k := by
      rw [hdiff]
      calc _ ≤ ∑ j ∈ Finset.range k, C * δ ^ 2 :=
            Finset.sum_le_sum fun j _ => by
              have := hb (0 + j * δ) (-1 + j * δ)
              exact this
        _ = C / k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ]
            field_simp
    have hlo : -((φ 1 - φ 0) - (φ 0 - φ (-1))) ≤ C / k := by
      have : -((φ 1 - φ 0) - (φ 0 - φ (-1))) =
          ∑ j ∈ Finset.range k, ((φ (-1 + j * δ + δ) - φ (-1 + j * δ)) -
            (φ (0 + j * δ + δ) - φ (0 + j * δ))) := by
        rw [hdiff, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [this]
      calc _ ≤ ∑ j ∈ Finset.range k, C * δ ^ 2 :=
            Finset.sum_le_sum fun j _ => hb (-1 + j * δ) (0 + j * δ)
        _ = C / k := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hδ]
            field_simp
    exact abs_le.mpr ⟨by linarith, hup⟩
  set D : ℝ := (φ 1 - φ 0) - (φ 0 - φ (-1)) with hD
  have hD0 : D = 0 := by
    by_contra hne
    have hpos : 0 < |D| := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (C / |D|)
    have hn1 : 0 < n + 1 := Nat.succ_pos n
    have := key (n + 1) hn1
    have hn2 : C / |D| < ((n + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hn3 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn1
    have : |D| * ((n + 1 : ℕ) : ℝ) ≤ C := by
      have h2 := (le_div_iff₀ hn3).mp (by simpa [hD] using key (n + 1) hn1)
      linarith
    have h5 : C < |D| * ((n + 1 : ℕ) : ℝ) := by
      have := (div_lt_iff₀ hpos).mp hn2
      linarith
    linarith
  linarith

lemma key_ineq {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {X : Type} [Fintype X]
    (hX : 3 ≤ Fintype.card X)
    (H : ∀ ζ : X → Y, ∑ x, ‖Q ζ x‖ ^ 2 ≤ ∑ x, ‖ζ x‖ ^ 2) (p r m : Y) :
    ‖r‖ ^ 2 + ‖p‖ ^ 2 + ‖r + p‖ ^ 2 ≤
      ‖r + m‖ ^ 2 + ‖p + m‖ ^ 2 + ‖m - (r + p)‖ ^ 2 + ((Fintype.card X : ℝ) - 3) * ‖m‖ ^ 2 := by
  classical
  have h3 : 2 < Fintype.card X := by omega
  obtain ⟨x1, x2, x3, h12, h13, h23⟩ := Fintype.two_lt_card_iff.mp h3
  set wf : X → Y := fun x => (if x = x1 then r else 0) + (if x = x2 then p else 0)
    + (if x = x3 then -(r + p) else 0) with hwf
  have hsum : ∑ x, wf x = 0 := by
    simp only [hwf, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    abel
  have hK : (Fintype.card X : ℝ) ≠ 0 := by
    have : 0 < Fintype.card X := by omega
    exact_mod_cast this.ne'
  set ζ : X → Y := fun x => wf x + m with hζ
  have hsumζ : ∑ x, ζ x = (Fintype.card X : ℝ) • m := by
    simp only [hζ, Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ,
      zero_add, Nat.cast_smul_eq_nsmul]
  have hQ : ∀ x, Q ζ x = wf x := by
    intro x
    have hq : Q ζ x = ζ x - ((Fintype.card X : ℝ)⁻¹) • ∑ s, ζ s := rfl
    rw [hq, hsumζ, smul_smul, inv_mul_cancel₀ hK, one_smul]
    simp only [hζ]
    abel
  have hmain := H ζ
  simp only [hQ] at hmain
  have e1 : ∀ x, ‖wf x‖ ^ 2 = (if x = x1 then ‖r‖ ^ 2 else 0) + (if x = x2 then ‖p‖ ^ 2 else 0)
      + (if x = x3 then ‖r + p‖ ^ 2 else 0) := by
    intro x
    by_cases a1 : x = x1
    · subst a1
      simp [hwf, h12, h13]
    · by_cases a2 : x = x2
      · subst a2
        simp [hwf, a1, h23]
      · by_cases a3 : x = x3
        · rw [a3]
          simp [hwf, h13.symm, h23.symm]
          rw [← norm_neg (r + p)]
          congr 1
          abel
        · simp [hwf, a1, a2, a3]
  have e2 : ∀ x, ‖ζ x‖ ^ 2 = ‖m‖ ^ 2 + (if x = x1 then ‖r + m‖ ^ 2 - ‖m‖ ^ 2 else 0)
      + (if x = x2 then ‖p + m‖ ^ 2 - ‖m‖ ^ 2 else 0)
      + (if x = x3 then ‖m - (r + p)‖ ^ 2 - ‖m‖ ^ 2 else 0) := by
    intro x
    by_cases a1 : x = x1
    · subst a1
      simp [hζ, hwf, h12, h13]
    · by_cases a2 : x = x2
      · subst a2
        simp [hζ, hwf, a1, h23]
      · by_cases a3 : x = x3
        · subst a3
          simp only [hζ, hwf, a1, a2, if_true, if_false, zero_add, add_zero]
          rw [show -(r + p) + m = m - (r + p) by abel]
          ring
        · simp [hζ, hwf, a1, a2, a3]
  simp only [e1, e2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmain
  nlinarith [hmain]

lemma para_of_contr {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {X : Type} [Fintype X]
    (hX : 3 ≤ Fintype.card X)
    (H : ∀ ζ : X → Y, ∑ x, ‖Q ζ x‖ ^ 2 ≤ ∑ x, ‖ζ x‖ ^ 2) (a b : Y) :
    ‖b + a‖ ^ 2 + ‖b - a‖ ^ 2 = 2 * ‖b‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
  set K : ℝ := (Fintype.card X : ℝ) with hK
  set q : ℝ := ‖a‖ ^ 2 with hq
  set f : ℝ → ℝ := fun τ => ‖b + τ • a‖ ^ 2 with hf
  set φ : ℝ → ℝ := fun τ => f τ - q * τ ^ 2 with hφ
  have hlem : ∀ s t δ : ℝ, φ s + φ t - φ (s + δ) - φ (t - δ) ≤ (K * q) * δ ^ 2 := by
    intro s t δ
    have hk := key_ineq hX H (b + s • a) ((t - s) • a) (δ • a)
    have n1 : ‖(t - s) • a‖ = |t - s| * ‖a‖ := by rw [norm_smul, Real.norm_eq_abs]
    have n2 : ‖(t - s) • a + δ • a‖ = |t - s + δ| * ‖a‖ := by
      rw [← add_smul, norm_smul, Real.norm_eq_abs]
    have n3 : ‖δ • a‖ = |δ| * ‖a‖ := by rw [norm_smul, Real.norm_eq_abs]
    have n4 : (t - s) • a + (b + s • a) = b + t • a := by
      rw [sub_smul]; abel
    have n5 : δ • a - (b + t • a) = -(b + (t - δ) • a) := by
      rw [sub_smul]; abel
    have n6 : b + s • a + δ • a = b + (s + δ) • a := by rw [add_smul]; abel
    rw [n4, n5, n2, n3, n1, norm_neg, n6] at hk
    have s1 : |t - s| ^ 2 = (t - s) ^ 2 := sq_abs _
    have s2 : |t - s + δ| ^ 2 = (t - s + δ) ^ 2 := sq_abs _
    have s3 : |δ| ^ 2 = δ ^ 2 := sq_abs _
    have hh : ∀ (u : ℝ), (|u| * ‖a‖) ^ 2 = u ^ 2 * q := by
      intro u
      rw [mul_pow, sq_abs]
    rw [hh, hh, hh] at hk
    simp only [hφ, hf]
    nlinarith [hk]
  have := real_aux φ (K * q) hlem
  simp only [hφ, hf] at this
  simp only [zero_smul, add_zero, one_smul, neg_smul, ← sub_eq_add_neg] at this
  nlinarith [this]

lemma contr_of_para {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {X : Type} [Fintype X]
    (hP : ∀ u v : Y, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2)
    (ζ : X → Y) : ∑ x, ‖Q ζ x‖ ^ 2 ≤ ∑ x, ‖ζ x‖ ^ 2 := by
  classical
  let _ : InnerProductSpace ℝ Y := InnerProductSpace.ofNorm (𝕜 := ℝ) (fun x y => by
    have := hP x y
    nlinarith [this])
  by_cases hX : Fintype.card X = 0
  · have : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
    simp
  set K : ℝ := (Fintype.card X : ℝ) with hK
  have hK0 : 0 < K := by
    have : 0 < Fintype.card X := Nat.pos_of_ne_zero hX
    rw [hK]
    exact_mod_cast this
  set S : Y := ∑ s, ζ s with hS
  set c : Y := K⁻¹ • S with hc
  have e : ∀ x, ‖Q ζ x‖ ^ 2 = ‖ζ x‖ ^ 2 - 2 * inner ℝ (ζ x) c + ‖c‖ ^ 2 := by
    intro x
    exact norm_sub_sq_real (ζ x) c
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← sum_inner]
  have h1 : inner ℝ S c = K⁻¹ * ‖S‖ ^ 2 := by
    rw [hc, inner_smul_right, real_inner_self_eq_norm_sq]
  have h2 : ‖c‖ ^ 2 = K⁻¹ ^ 2 * ‖S‖ ^ 2 := by
    rw [hc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← hS, h1, h2]
  have : K * (K⁻¹ ^ 2 * ‖S‖ ^ 2) = K⁻¹ * ‖S‖ ^ 2 := by
    field_simp
  have hnn : 0 ≤ K⁻¹ * ‖S‖ ^ 2 := by positivity
  nlinarith [this, hnn]

end Mo243941

theorem OMA.solution : type_of% @OMA.S_mo_243941.main := by
  intro Y _ _ X _ hX
  exact ⟨fun H u v => Mo243941.para_of_contr hX H v u, fun hP ζ => Mo243941.contr_of_para hP ζ⟩
