import OMAStatements.S_mo_422308

open OMA.S_mo_422308


namespace OMA.S_mo_422308

lemma dim_sq_ge_one {I : Type} [Fintype I] (F : FusionData I) (i : I) :
    1 ≤ F.dim i ^ 2 := by
  have h := F.dim_ge_one i
  nlinarith [sq_nonneg (F.dim i - 1)]

lemma sum_sq_ge_card {I : Type} [Fintype I] (F : FusionData I) (S : Finset I) :
    (S.card : ℝ) ≤ ∑ i ∈ S, F.dim i ^ 2 := by
  calc
    (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ S, F.dim i ^ 2 := by
      exact Finset.sum_le_sum (fun i _ => dim_sq_ge_one F i)

lemma sum_sq_ge_one_of_nonempty {I : Type} [Fintype I] (F : FusionData I)
    {S : Finset I} (hS : S.Nonempty) : 1 ≤ ∑ i ∈ S, F.dim i ^ 2 := by
  have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hS)
  linarith [sum_sq_ge_card F S]

lemma sum_sq_ge_two_of_mem_ne {I : Type} [Fintype I] [DecidableEq I]
    (F : FusionData I) {S : Finset I} {u v : I}
    (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) :
    2 ≤ ∑ i ∈ S, F.dim i ^ 2 := by
  have hsub : ({u, v} : Finset I) ⊆ S := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => sq_nonneg (F.dim i))
  rw [Finset.sum_pair huv] at hle
  have hu1 := dim_sq_ge_one F u
  have hv1 := dim_sq_ge_one F v
  linarith

lemma irrational_of_sq_eq {t : ℝ} (ht2 : t ^ 2 = t + 1) (htpos : 0 < t) :
    Irrational t := by
  have htφ : t = Real.goldenRatio := by
    have hfac : (t - Real.goldenRatio) * (t + Real.goldenRatio - 1) = 0 := by
      nlinarith [Real.goldenRatio_sq]
    have hne : t + Real.goldenRatio - 1 ≠ 0 := by
      have ht1 : 1 < t := by nlinarith [sq_nonneg (t - 1)]
      have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
      linarith
    have : t - Real.goldenRatio = 0 := (mul_eq_zero.mp hfac).resolve_right hne
    linarith
  rw [htφ]
  exact Real.goldenRatio_irrational

lemma false_of_irrational_sq_eq_linear {t b : ℝ} {c r : ℕ}
    (htirr : Irrational t) (ht2 : t ^ 2 = t + 1) (hb2 : b ^ 2 = t)
    (h : t = (c : ℝ) + (r : ℝ) * b) : False := by
  have hlin : (1 + (c : ℝ) ^ 2) = ((r : ℝ) ^ 2 + 2 * (c : ℝ) - 1) * t := by
    nlinarith
  have hDneR : ((r : ℝ) ^ 2 + 2 * (c : ℝ) - 1) ≠ 0 := by
    intro hD
    rw [hD, zero_mul] at hlin
    nlinarith [sq_nonneg (c : ℝ)]
  let q : ℚ := (1 + (c : ℚ) ^ 2) / ((r : ℚ) ^ 2 + 2 * (c : ℚ) - 1)
  have hq : t = (q : ℝ) := by
    dsimp [q]
    push_cast
    rw [eq_div_iff hDneR]
    nlinarith
  exact htirr.ne_rat q hq

lemma simple_of_FPDim_eq_golden {I : Type} [Fintype I] [DecidableEq I]
    (F : FusionData I) (t : ℝ) (ht2 : t ^ 2 = t + 1) (htpos : 0 < t)
    (hD : FPDim F = t + 2) : Simple F := by
  have ht_lt_two : t < 2 := by
    nlinarith [sq_nonneg (t - 1)]
  have htirr : Irrational t := irrational_of_sq_eq ht2 htpos
  intro S hunitS hSdual hSclosed
  by_cases hSunit : S = {F.unit}
  · exact Or.inl hSunit
  · right
    by_contra hSne_univ
    have hx_exists : ∃ x ∈ S, x ≠ F.unit := by
      by_contra h
      push Not at h
      apply hSunit
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hunitS, fun x hx => h x hx⟩
    obtain ⟨x, hxS, hxne⟩ := hx_exists
    let T : Finset I := Finset.univ \ S
    have hTnonempty : T.Nonempty := by
      change (Finset.univ \ S).Nonempty
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact hSne_univ (Finset.univ_subset_iff.mp hsub)
    let A : ℝ := ∑ i ∈ S, F.dim i ^ 2
    let B : ℝ := ∑ i ∈ T, F.dim i ^ 2
    have hD' : (∑ i, F.dim i ^ 2) = t + 2 := by
      simpa [FPDim] using hD
    have hBA : B + A = t + 2 := by
      have hpart := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
        (f := fun i => F.dim i ^ 2) (by intro i _; simp)
      dsimp [B, T]
      exact hpart.trans hD'
    have hAB : A + B = t + 2 := by linarith
    have hA_ge_two : 2 ≤ A := by
      dsimp [A]
      exact sum_sq_ge_two_of_mem_ne F hunitS hxS hxne.symm
    have hB_ge_one : 1 ≤ B := by
      dsimp [B]
      exact sum_sq_ge_one_of_nonempty F hTnonempty
    have hTcard_le_one : T.card ≤ 1 := by
      by_contra h
      have h2 : 2 ≤ T.card := by omega
      have hB_ge_two : 2 ≤ B := by
        dsimp [B]
        have hcardR : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h2
        linarith [sum_sq_ge_card F T]
      nlinarith
    have hTcard_pos : 0 < T.card := Finset.card_pos.mpr hTnonempty
    have hTcard_eq_one : T.card = 1 := by omega
    obtain ⟨y, hT_eq⟩ := Finset.card_eq_one.mp hTcard_eq_one
    have hyT : y ∈ T := by
      rw [hT_eq]
      simp
    have hy_notS : y ∉ S := (Finset.mem_sdiff.mp hyT).2
    have hpair_subset : ({F.unit, x} : Finset I) ⊆ S := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hunitS
      · exact hxS
    have hScard_ge_two : 2 ≤ S.card := by
      have hle := Finset.card_le_card hpair_subset
      simpa [Finset.card_pair hxne.symm] using hle
    have hScard_le_two : S.card ≤ 2 := by
      by_contra h
      have h3 : 3 ≤ S.card := by omega
      have hA_ge_three : 3 ≤ A := by
        dsimp [A]
        have hcardR : (3 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h3
        linarith [sum_sq_ge_card F S]
      nlinarith
    have hScard_eq_two : S.card = 2 := by omega
    have hS_eq : S = {F.unit, x} := by
      have hcardle : S.card ≤ ({F.unit, x} : Finset I).card := by
        rw [Finset.card_pair hxne.symm, hScard_eq_two]
      exact (Finset.eq_of_subset_of_card_le hpair_subset hcardle).symm
    have hy_ne_unit : y ≠ F.unit := by
      intro hy
      apply hy_notS
      rw [hS_eq]
      simp [hy]
    have hy_ne_x : y ≠ x := by
      intro hy
      apply hy_notS
      rw [hS_eq]
      simp [hy]
    let a : ℝ := F.dim x
    let b : ℝ := F.dim y
    have ha_ge_one : 1 ≤ a := by
      dsimp [a]
      exact F.dim_ge_one x
    have hb_ge_one : 1 ≤ b := by
      dsimp [b]
      exact F.dim_ge_one y
    have hSsum : ∑ i ∈ S, F.dim i ^ 2 = 1 + a ^ 2 := by
      rw [hS_eq, Finset.sum_pair hxne.symm]
      simp [a, F.dim_unit]
    have hTsum : ∑ i ∈ T, F.dim i ^ 2 = b ^ 2 := by
      rw [hT_eq]
      simp [b]
    have htotal : b ^ 2 + (1 + a ^ 2) = t + 2 := by
      have hpart := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
        (f := fun i => F.dim i ^ 2) (by intro i _; simp)
      simpa [T, hTsum, hSsum] using hpart.trans hD'
    have hab : a ^ 2 + b ^ 2 = t + 1 := by linarith
    have hb_sq_ge_one : 1 ≤ b ^ 2 := by
      nlinarith [sq_nonneg (b - 1)]
    have ha_sq_le_t : a ^ 2 ≤ t := by linarith
    have hxx_sum : ∑ k, (F.mul x x k : ℝ) * F.dim k =
        (F.mul x x F.unit : ℝ) * F.dim F.unit +
          (F.mul x x x : ℝ) * F.dim x := by
      have hsub : ({F.unit, x} : Finset I) ⊆ Finset.univ := by
        intro i _
        simp
      have hzero : ∀ k ∈ (Finset.univ : Finset I), k ∉ ({F.unit, x} : Finset I) →
          (F.mul x x k : ℝ) * F.dim k = 0 := by
        intro k _ hnot
        by_contra hterm
        have hmul_ne : F.mul x x k ≠ 0 := by
          intro hm
          simp [hm] at hterm
        have hpos : 0 < F.mul x x k := Nat.pos_of_ne_zero hmul_ne
        have hkS : k ∈ S := hSclosed x hxS x hxS k hpos
        rw [hS_eq] at hkS
        exact hnot (by simpa [Finset.mem_insert, Finset.mem_singleton] using hkS)
      have hpair_sum : ∑ k ∈ ({F.unit, x} : Finset I),
          (F.mul x x k : ℝ) * F.dim k =
          (F.mul x x F.unit : ℝ) * F.dim F.unit +
            (F.mul x x x : ℝ) * F.dim x := by
        rw [Finset.sum_pair hxne.symm]
      rw [← hpair_sum]
      exact (Finset.sum_subset hsub hzero).symm
    have hxx_eq : a ^ 2 = (F.mul x x F.unit : ℝ) + (F.mul x x x : ℝ) * a := by
      have h := F.dim_mul x x
      rw [hxx_sum] at h
      simp [F.dim_unit] at h
      nlinarith
    let m : ℕ := F.mul x x F.unit
    let n : ℕ := F.mul x x x
    have hxx_eq' : a ^ 2 = (m : ℝ) + (n : ℝ) * a := by
      simpa [m, n] using hxx_eq
    have ha_pos : 0 < a := by linarith
    have ha_lt_two : a < 2 := by
      nlinarith [ha_sq_le_t, ht_lt_two, sq_nonneg (a - 2)]
    have hn_le_a : (n : ℝ) ≤ a := by
      have hm_nonneg : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
      have hna : (n : ℝ) * a ≤ a ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right (by nlinarith) ha_pos
    have hn_lt_two_nat : n < 2 := by
      have hn_lt_two : (n : ℝ) < 2 := by linarith
      exact_mod_cast hn_lt_two
    have ha_eq_one : a = 1 := by
      have hn_cases : n = 0 ∨ n = 1 := by omega
      rcases hn_cases with hn | hn
      · have hxx0 : a ^ 2 = (m : ℝ) := by simpa [hn] using hxx_eq'
        by_contra hane
        have ha_gt_one : 1 < a := lt_of_le_of_ne ha_ge_one (Ne.symm hane)
        have ha_sq_gt_one : 1 < a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
        have hm_gt_one : (1 : ℝ) < m := by linarith
        have hm_lt_two : (m : ℝ) < 2 := by linarith
        have hm_gt_one_nat : 1 < m := by exact_mod_cast hm_gt_one
        have hm_lt_two_nat : m < 2 := by exact_mod_cast hm_lt_two
        have hm_eq_one : m = 1 := by omega
        have : a ^ 2 = 1 := by simpa [hm_eq_one] using hxx0
        nlinarith [sq_nonneg (a - 1)]
      · have hxx1 : a ^ 2 = (m : ℝ) + a := by simpa [hn] using hxx_eq'
        have hm_lt_one : (m : ℝ) < 1 := by
          nlinarith [hxx1, ha_sq_le_t, ht_lt_two, ha_ge_one]
        have hm_lt_one_nat : m < 1 := by exact_mod_cast hm_lt_one
        have hm_eq_zero : m = 0 := by omega
        have haa : a ^ 2 = a := by simpa [hm_eq_zero] using hxx1
        have hzero : a * (a - 1) = 0 := by
          calc
            a * (a - 1) = a ^ 2 - a := by ring
            _ = 0 := by rw [haa]; ring
        have : a - 1 = 0 := (mul_eq_zero.mp hzero).resolve_left (by linarith)
        exact sub_eq_zero.mp this
    have ha_sq_one : a ^ 2 = 1 := by
      rw [ha_eq_one]
      norm_num
    have hb2 : b ^ 2 = t := by
      linarith only [htotal, ha_sq_one]
    have hsum_split : ∑ k, (F.mul y y k : ℝ) * F.dim k =
        (∑ k ∈ S, (F.mul y y k : ℝ) * F.dim k) +
          (∑ k ∈ T, (F.mul y y k : ℝ) * F.dim k) := by
      have hpart := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
        (f := fun k => (F.mul y y k : ℝ) * F.dim k) (by intro i _; simp)
      rw [← hpart]
      ring
    have hSyy : ∑ k ∈ S, (F.mul y y k : ℝ) * F.dim k =
        (F.mul y y F.unit : ℝ) + (F.mul y y x : ℝ) * a := by
      rw [hS_eq, Finset.sum_pair hxne.symm]
      simp [a, F.dim_unit]
    have hTyy : ∑ k ∈ T, (F.mul y y k : ℝ) * F.dim k =
        (F.mul y y y : ℝ) * b := by
      rw [hT_eq]
      simp [b]
    have hyy_eq : b ^ 2 = (F.mul y y F.unit : ℝ) +
        (F.mul y y x : ℝ) * a + (F.mul y y y : ℝ) * b := by
      have h := F.dim_mul y y
      rw [hsum_split, hSyy, hTyy] at h
      linarith
    let c : ℕ := F.mul y y F.unit + F.mul y y x
    let r : ℕ := F.mul y y y
    have hyy_eq1 : b ^ 2 = (F.mul y y F.unit : ℝ) +
        (F.mul y y x : ℝ) + (F.mul y y y : ℝ) * b := by
      simpa [ha_eq_one] using hyy_eq
    have hlin : t = (c : ℝ) + (r : ℝ) * b := by
      dsimp [c, r]
      push_cast
      linarith only [hyy_eq1, hb2]
    exact false_of_irrational_sq_eq_linear htirr ht2 hb2 hlin

end OMA.S_mo_422308

theorem OMA.solution : type_of% @OMA.S_mo_422308.main := by
  intro C hunit hff hft I _ _ F hFP
  let t : ℝ := C.dim true
  have hf : C.dim false = 1 := by simpa [hunit] using C.dim_unit
  have ht2 : t ^ 2 = t + 1 := by
    have h := C.dim_mul true true
    simp [hff, hft, hf] at h
    linarith
  have htpos : 0 < t := by
    dsimp [t]
    linarith [C.dim_ge_one true]
  have hFPC : FPDim C = t + 2 := by
    simp [FPDim, t, hf, ht2]
    ring
  have hD : FPDim F = t + 2 := by
    rw [hFP, hFPC]
  exact simple_of_FPDim_eq_golden F t ht2 htpos hD
