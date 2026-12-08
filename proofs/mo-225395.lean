import OMAStatements.S_mo_225395

open Matrix

namespace S225395

noncomputable def hh {m : ℕ} (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - (2 / (x ⬝ᵥ x)) • vecMulVec x x

lemma hh_apply {m : ℕ} (x : Fin m → ℝ) (i j : Fin m) :
    hh x i j = (if i = j then 1 else 0) - 2 / (x ⬝ᵥ x) * (x i * x j) := by
  simp [hh, Matrix.one_apply, vecMulVec_apply]

lemma hh_transpose {m : ℕ} (x : Fin m → ℝ) : (hh x)ᵀ = hh x := by
  ext i j
  simp only [transpose_apply, hh_apply]
  rw [mul_comm (x j) (x i)]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

lemma hh_mul_self {m : ℕ} (x : Fin m → ℝ) (h : x ⬝ᵥ x ≠ 0) : hh x * hh x = 1 := by
  have hA : vecMulVec x x * vecMulVec x x = (x ⬝ᵥ x) • vecMulVec x x := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply, dotProduct, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  unfold hh
  set c : ℝ := 2 / (x ⬝ᵥ x) with hc
  have hc2 : c * c * (x ⬝ᵥ x) = 2 * c := by
    rw [hc]; field_simp
  calc (1 - c • vecMulVec x x) * (1 - c • vecMulVec x x)
      = 1 - (2 * c) • vecMulVec x x + (c * c) • (vecMulVec x x * vecMulVec x x) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
        module
    _ = 1 := by
        rw [hA, smul_smul, hc2]
        abel

lemma hh_orth {m : ℕ} (x : Fin m → ℝ) (h : x ⬝ᵥ x ≠ 0) : (hh x)ᵀ * hh x = 1 := by
  rw [hh_transpose]; exact hh_mul_self x h

/-- product of two Householder matrices, entrywise -/
lemma hh_mul_hh_apply {m : ℕ} (v u : Fin m → ℝ) (i j : Fin m) :
    (hh v * hh u) i j = (if i = j then 1 else 0) - 2 / (v ⬝ᵥ v) * (v i * v j)
      - 2 / (u ⬝ᵥ u) * (u i * u j)
      + 2 / (v ⬝ᵥ v) * (2 / (u ⬝ᵥ u)) * (v ⬝ᵥ u) * (v i * u j) := by
  have h : hh v * hh u = 1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v - (2 / (u ⬝ᵥ u)) • vecMulVec u u
      + ((2 / (v ⬝ᵥ v)) * (2 / (u ⬝ᵥ u)) * (v ⬝ᵥ u)) • vecMulVec v u := by
    have hA : vecMulVec v v * vecMulVec u u = (v ⬝ᵥ u) • vecMulVec v u := by
      ext i j
      simp [Matrix.mul_apply, vecMulVec_apply, dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    unfold hh
    set c : ℝ := 2 / (v ⬝ᵥ v)
    set d : ℝ := 2 / (u ⬝ᵥ u)
    calc (1 - c • vecMulVec v v) * (1 - d • vecMulVec u u)
        = 1 - c • vecMulVec v v - d • vecMulVec u u
          + (c * d) • (vecMulVec v v * vecMulVec u u) := by
          simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
          module
      _ = _ := by rw [hA, smul_smul, mul_assoc]
  rw [h]
  simp [Matrix.one_apply, vecMulVec_apply]

noncomputable def vv {m : ℕ} (q : Fin m) : Fin m → ℝ := fun k => if k = q then 2 else 1

noncomputable def uu {m : ℕ} (p q : Fin m) (r : ℝ) : Fin m → ℝ :=
  fun k => if k = p then 2 * r + 1 else if k = q then 1 else 0

noncomputable def TT {m : ℕ} (p q : Fin m) (r : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  hh (vv q) * hh (uu p q r)

lemma dot_vv {m : ℕ} (q : Fin m) : vv q ⬝ᵥ vv q = (m : ℝ) + 3 := by
  have : ∀ k : Fin m, vv q k * vv q k = 1 + (if k = q then 3 else 0) := by
    intro k; unfold vv; split_ifs <;> norm_num
  simp only [dotProduct, this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

lemma dot_uu {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2) :
    uu p q r ⬝ᵥ uu p q r = 4 + 4 * r := by
  have : ∀ k : Fin m, uu p q r k * uu p q r k =
      (if k = p then (2 * r + 1) ^ 2 else 0) + (if k = q then 1 else 0) := by
    intro k; unfold uu
    by_cases h1 : k = p
    · subst h1; simp [hpq]; ring
    · by_cases h2 : k = q
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [dotProduct, this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  nlinarith [hr]

lemma dot_vu {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) :
    vv q ⬝ᵥ uu p q r = 2 * r + 3 := by
  have : ∀ k : Fin m, vv q k * uu p q r k =
      (if k = p then 2 * r + 1 else 0) + (if k = q then 2 else 0) := by
    intro k; unfold vv uu
    by_cases h1 : k = p
    · subst h1; simp [hpq]
    · by_cases h2 : k = q
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp only [dotProduct, this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

lemma TT_apply {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2) (i j : Fin m) :
    TT p q r i j = (if i = j then 1 else 0) - 2 / ((m : ℝ) + 3) * (vv q i * vv q j)
      - 2 / (4 + 4 * r) * (uu p q r i * uu p q r j)
      + 2 / ((m : ℝ) + 3) * (2 / (4 + 4 * r)) * (2 * r + 3) * (vv q i * uu p q r j) := by
  unfold TT
  rw [hh_mul_hh_apply, dot_vv, dot_uu p q r hpq hr, dot_vu p q r hpq]

lemma T_oo {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2)
    (i j : Fin m) (hip : i ≠ p) (hiq : i ≠ q) (hjp : j ≠ p) (hjq : j ≠ q) :
    TT p q r i j = (if i = j then 1 else 0) - 2 / ((m : ℝ) + 3) := by
  rw [TT_apply p q r hpq hr]
  simp [vv, uu, hip, hiq, hjp, hjq]

lemma T_pp {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2) (hr0 : 0 < r) :
    TT p q r p p = -r * (1 - 6 / ((m : ℝ) + 3)) := by
  rw [TT_apply p q r hpq hr]
  have hN : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  simp [vv, uu, hpq]
  field_simp
  nlinarith [hr]

lemma T_pq {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2) (hr0 : 0 < r) :
    TT p q r p q = -r * (1 + 2 / ((m : ℝ) + 3)) := by
  rw [TT_apply p q r hpq hr]
  have hN : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  simp [vv, uu, hpq, Ne.symm hpq]
  field_simp
  nlinarith [hr]

lemma T_qq {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2) (hr0 : 0 < r) :
    TT p q r q q = r * (1 - 4 / ((m : ℝ) + 3)) := by
  rw [TT_apply p q r hpq hr]
  have hN : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  simp [vv, uu, Ne.symm hpq]
  field_simp
  nlinarith [hr]

lemma T_po {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2)
    (j : Fin m) (hjp : j ≠ p) (hjq : j ≠ q) : TT p q r p j = -2 / ((m : ℝ) + 3) := by
  rw [TT_apply p q r hpq hr]
  have hN : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  simp [vv, uu, hpq, hjp, hjq, Ne.symm hjp]
  field_simp

lemma T_qo {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2)
    (j : Fin m) (hjp : j ≠ p) (hjq : j ≠ q) : TT p q r q j = -4 / ((m : ℝ) + 3) := by
  rw [TT_apply p q r hpq hr]
  have hN : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  simp [vv, uu, Ne.symm hpq, hjp, hjq, Ne.symm hjq]
  field_simp
  nlinarith [hr]

lemma T_op {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2) (hr0 : 0 < r)
    (i : Fin m) (hip : i ≠ p) (hiq : i ≠ q) : TT p q r i p = 6 * r / ((m : ℝ) + 3) := by
  rw [TT_apply p q r hpq hr]
  have hN : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  simp [vv, uu, hpq, hip, hiq]
  field_simp
  nlinarith [hr]

lemma T_oq {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2) (hr0 : 0 < r)
    (i : Fin m) (hip : i ≠ p) (hiq : i ≠ q) : TT p q r i q = -2 * r / ((m : ℝ) + 3) := by
  rw [TT_apply p q r hpq hr]
  have hN : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  simp [vv, uu, Ne.symm hpq, hip, hiq]
  field_simp
  nlinarith [hr]

lemma T_top {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2)
    (hp : p.val + 1 = q.val) (i j : Fin m) (hi : i.val < q.val) (hj : q.val < j.val) :
    TT p q r i j = -2 / ((m : ℝ) + 3) := by
  have hjp : j ≠ p := fun h => by rw [h] at hj; omega
  have hjq : j ≠ q := fun h => by rw [h] at hj; omega
  have hiq : i ≠ q := fun h => by rw [h] at hi; omega
  have hij : i ≠ j := fun h => by rw [h] at hi; omega
  by_cases hip : i = p
  · subst hip
    exact T_po i q r hpq hr j hjp hjq
  · rw [T_oo p q r hpq hr i j hip hiq hjp hjq, if_neg hij]
    ring

lemma TT_orth {m : ℕ} (p q : Fin m) (r : ℝ) (hpq : p ≠ q) (hr : r ^ 2 = 1 / 2) (hr0 : 0 < r) :
    (TT p q r)ᵀ * TT p q r = 1 := by
  have hv : vv q ⬝ᵥ vv q ≠ 0 := by
    rw [dot_vv]; positivity
  have hu : uu p q r ⬝ᵥ uu p q r ≠ 0 := by
    rw [dot_uu p q r hpq hr]; positivity
  unfold TT
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (hh (vv q))ᵀ,
    hh_orth _ hv, Matrix.one_mul, hh_orth _ hu]

end S225395

set_option maxHeartbeats 1600000 in
open S225395 in
theorem OMA.solution : type_of% @OMA.S_mo_225395.main := by
  intro α ε hα0 hα1 hε0 hε1
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / α + 2 / (1 - α) + 32 / (1 - 2 * ε) + 20)
  refine ⟨M, fun m hm _ => ?_⟩
  have hmR : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have h1a : 0 < 1 - α := by linarith
  have h1e : 0 < 1 - 2 * ε := by linarith
  have hp1 : 0 < 1 / α := by positivity
  have hp2 : 0 < 2 / (1 - α) := by positivity
  have hp3 : 0 < 32 / (1 - 2 * ε) := by positivity
  have hm1 : 1 / α ≤ (m : ℝ) := by linarith
  have hm2 : 2 / (1 - α) ≤ (m : ℝ) := by linarith
  have hm3 : 32 / (1 - 2 * ε) ≤ (m : ℝ) := by linarith
  have hm4 : (20 : ℝ) ≤ (m : ℝ) := by linarith
  rw [div_le_iff₀ hα0] at hm1
  rw [div_le_iff₀ h1a] at hm2
  rw [div_le_iff₀ h1e] at hm3
  set a : ℕ := ⌊α * (m : ℝ)⌋₊ with ha
  have haR : (a : ℝ) ≤ α * (m : ℝ) := Nat.floor_le (by positivity)
  have ha1 : 1 ≤ a := Nat.le_floor (by push_cast; linarith)
  have ha2 : a + 2 ≤ m := by
    have : (a : ℝ) + 2 ≤ (m : ℝ) := by nlinarith
    exact_mod_cast this
  have hm20 : 20 ≤ m := by exact_mod_cast hm4
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 1 / 2 :=
    ⟨Real.sqrt (1 / 2), by positivity, Real.sq_sqrt (by norm_num)⟩
  let p : Fin m := ⟨a - 1, by omega⟩
  let q : Fin m := ⟨a, by omega⟩
  have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; simp [p, q] at this; omega
  have hp : p.val + 1 = q.val := by simp [p, q]; omega
  have hpv : p.val < q.val := by omega
  set N : ℝ := (m : ℝ) + 3 with hN
  have hNpos : 0 < N := by positivity
  have hx : 4 / N ≤ (1 - 2 * ε) / 8 := by
    rw [div_le_iff₀ hNpos]; nlinarith
  have hx0 : 0 < 4 / N := by positivity
  have hx8 : 4 / N ≤ 1 / 8 := by linarith
  have h2N : 2 / N = (4 / N) / 2 := by ring
  have h4N : 16 / N ^ 2 * N = 4 * (4 / N) := by field_simp; norm_num
  have hN23 : (23 : ℝ) ≤ N := by rw [hN]; linarith
  have h6 : 0 < 1 - 6 / N := by
    have : 6 / N ≤ 1 / 2 := by rw [div_le_iff₀ hNpos]; linarith
    linarith
  have h4 : 0 < 1 - 4 / N := by linarith
  have h2 : 0 < 1 - 2 / N := by linarith
  refine ⟨TT p q r, TT_orth p q r hpq hr hr0, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hip : i = p
    · rw [hip]
      by_cases hjp : j = p
      · rw [hjp, T_pp p q r hpq hr hr0]
        exact mul_ne_zero (neg_ne_zero.mpr hr0.ne') h6.ne'
      · by_cases hjq : j = q
        · rw [hjq, T_pq p q r hpq hr hr0]
          exact mul_ne_zero (neg_ne_zero.mpr hr0.ne') (by positivity)
        · rw [T_po p q r hpq hr j hjp hjq]
          exact div_ne_zero (by norm_num) hNpos.ne'
    · by_cases hiq : i = q
      · rw [hiq]
        by_cases hjq : j = q
        · rw [hjq, T_qq p q r hpq hr hr0]
          exact mul_ne_zero hr0.ne' h4.ne'
        · have hjp : j ≠ p := by
            intro h
            have h1 : q ≤ j := hiq ▸ hij
            rw [h] at h1
            have := Fin.lt_def.mp (show p < q from hpv)
            exact absurd (Fin.le_def.mp h1) (by omega)
          rw [T_qo p q r hpq hr j hjp hjq]
          exact div_ne_zero (by norm_num) hNpos.ne'
      · by_cases hjp : j = p
        · rw [hjp, T_op p q r hpq hr hr0 i hip hiq]
          positivity
        · by_cases hjq : j = q
          · rw [hjq, T_oq p q r hpq hr hr0 i hip hiq]
            have : (-2 * r) / N = -((2 * r) / N) := by ring_nf
            rw [this]
            exact neg_ne_zero.mpr (by positivity)
          · rw [T_oo p q r hpq hr i j hip hiq hjp hjq]
            by_cases hij' : i = j
            · rw [if_pos hij']; exact h2.ne'
            · rw [if_neg hij']
              have : (0 : ℝ) - 2 / N = -(2 / N) := by ring_nf
              rw [this]
              exact neg_ne_zero.mpr (by positivity)
  · intro i hi
    have hqmem : q ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val) := by simp [q]
    by_cases hiq : i = q
    · rw [hiq]
      have hs : TT p q r q q ^ 2 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val),
          TT p q r q j ^ 2 :=
        Finset.single_le_sum (f := fun j => TT p q r q j ^ 2) (fun j _ => sq_nonneg _) hqmem
      have he : TT p q r q q ^ 2 = (1 / 2) * (1 - 4 / N) ^ 2 := by
        rw [T_qq p q r hpq hr hr0, mul_pow, hr]
      have := sq_nonneg (4 / N)
      nlinarith
    · have hip : i ≠ p := by
        intro h; apply hiq
        apply Fin.ext
        have h1 := congrArg Fin.val h
        simp only [p] at h1
        simp only [q]
        omega
      have hmem : i ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val) := by simp [hi]
      have hs : TT p q r i i ^ 2 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val),
          TT p q r i j ^ 2 :=
        Finset.single_le_sum (f := fun j => TT p q r i j ^ 2) (fun j _ => sq_nonneg _) hmem
      rw [T_oo p q r hpq hr i i hip hiq hip hiq, if_pos rfl] at hs
      have := sq_nonneg (2 / N)
      nlinarith
  · refine ⟨q, by simp [q], ?_⟩
    have hqmem : q ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val) := by simp [q]
    have hcard : ((Finset.univ.filter (fun j : Fin m => a ≤ j.val)).card : ℝ) ≤ (m : ℝ) := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j : Fin m => a ≤ j.val)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val), TT p q r q j ^ 2 ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val),
          ((if j = q then TT p q r q q ^ 2 else 0) + 16 / N ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : a ≤ j.val := (Finset.mem_filter.mp hj).2
      by_cases hjq : j = q
      · rw [hjq, if_pos rfl]
        have : (0 : ℝ) ≤ 16 / N ^ 2 := by positivity
        linarith
      · have hjp : j ≠ p := by
          intro h
          have h1 := congrArg Fin.val h
          simp only [p] at h1
          omega
        rw [T_qo p q r hpq hr j hjp hjq, if_neg hjq]
        have : (-4 / N) ^ 2 = 16 / N ^ 2 := by ring_nf
        rw [this]; linarith
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hqmem, Finset.sum_const,
      nsmul_eq_mul] at hle
    have he : TT p q r q q ^ 2 = (1 / 2) * (1 - 4 / N) ^ 2 := by
      rw [T_qq p q r hpq hr hr0, mul_pow, hr]
    have hmN : (m : ℝ) ≤ N := by rw [hN]; linarith
    have hc16 : ((Finset.univ.filter (fun j : Fin m => a ≤ j.val)).card : ℝ) * (16 / N ^ 2)
        ≤ 4 * (4 / N) := by
      have h16 : (0 : ℝ) ≤ 16 / N ^ 2 := by positivity
      calc ((Finset.univ.filter (fun j : Fin m => a ≤ j.val)).card : ℝ) * (16 / N ^ 2)
          ≤ N * (16 / N ^ 2) := by
            apply mul_le_mul_of_nonneg_right (le_trans hcard hmN) h16
        _ = 4 * (4 / N) := by rw [mul_comm]; exact h4N
    have hx0' := hx0
    have hsq : (1 - 4 / N) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  · intro i i' hi hi'
    have hiq : i.val < q.val := hi
    by_cases hi'q : i' = q
    · let j : Fin m := ⟨a + 1, by omega⟩
      have hj : q.val < j.val := by simp [q, j]
      have hjp : j ≠ p := fun h => by rw [h] at hj; omega
      have hjq : j ≠ q := fun h => by rw [h] at hj; omega
      have e1 : TT p q r i j = -(4 / N) / 2 := by
        rw [T_top p q r hpq hr hp i j hiq hj]; rw [hN]; ring_nf
      have e2 : TT p q r i' j = -(4 / N) := by
        rw [hi'q, T_qo p q r hpq hr j hjp hjq]; rw [hN]; ring_nf
      refine ⟨⟨j, by simp [j], ?_⟩, ⟨j, by simp [j], ?_⟩⟩
      · rw [e1, e2]; intro h; linarith
      · rw [e1, e2]; intro h; linarith
    · have hgt : q.val < i'.val := by
        have : q.val ≠ i'.val := fun h => hi'q (Fin.ext h.symm)
        have h2 : a ≤ i'.val := hi'
        simp only [q] at this ⊢
        omega
      have hi'p : i' ≠ p := fun h => by rw [h] at hgt; omega
      have e1 : TT p q r i i' = -(4 / N) / 2 := by
        rw [T_top p q r hpq hr hp i i' hiq hgt]; rw [hN]; ring_nf
      have e2 : TT p q r i' i' = 1 - (4 / N) / 2 := by
        rw [T_oo p q r hpq hr i' i' hi'p hi'q hi'p hi'q, if_pos rfl, h2N]
      refine ⟨⟨i', hi', ?_⟩, ⟨i', hi', ?_⟩⟩
      · rw [e1, e2]; intro h; linarith
      · rw [e1, e2]; intro h; linarith
