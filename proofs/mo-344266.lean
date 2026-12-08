import OMAStatements.S_mo_344266

open OMA.S_mo_344266

namespace OMA.H344266

lemma concave_step {x y p : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (y - x) * y ^ (p - 1) ≤ y ^ p - x ^ p := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hs : -1 ≤ (x - y) / y := by
    rw [le_div_iff₀ hy]; linarith
  have h := rpow_one_add_le_one_add_mul_self hs hp0 hp1
  have e1 : 1 + (x - y) / y = x / y := by field_simp; ring
  rw [e1, Real.div_rpow hx.le hy.le] at h
  have e2 : y ^ (p - 1) = y ^ p / y := by rw [Real.rpow_sub hy, Real.rpow_one]
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
  rw [div_le_iff₀ hyp] at h
  rw [e2]
  have e3 : p * (y - x) * (y ^ p / y) = -(p * ((x - y) / y)) * y ^ p := by
    field_simp; ring
  rw [e3]
  nlinarith [h]

lemma convex_step {x y a : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    a * (y - x) * y ^ (-a - 1) ≤ x ^ (-a) - y ^ (-a) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 := concave_step hx hxy ha0.le ha1
  have hX : 0 < x ^ a := Real.rpow_pos_of_pos hx a
  have hY : 0 < y ^ a := Real.rpow_pos_of_pos hy a
  have hle : x ^ a ≤ y ^ a := Real.rpow_le_rpow hx.le hxy ha0.le
  have e2 : y ^ (a - 1) = y ^ a / y := by rw [Real.rpow_sub hy, Real.rpow_one]
  have e3 : y ^ (-a - 1) = (y ^ a)⁻¹ / y := by
    rw [Real.rpow_sub hy, Real.rpow_neg hy.le, Real.rpow_one]
  rw [e3, Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  rw [e2] at h1
  have h2 : a * (y - x) * (y ^ a)⁻¹ / y ≤ (y ^ a - x ^ a) / (y ^ a) ^ 2 := by
    rw [div_le_div_iff₀ hy (by positivity)]
    have : a * (y - x) * (y ^ a)⁻¹ * (y ^ a) ^ 2 = a * (y - x) * y ^ a := by
      field_simp
    rw [this]
    calc a * (y - x) * y ^ a = a * (y - x) * (y ^ a / y) * y := by field_simp
      _ ≤ (y ^ a - x ^ a) * y := mul_le_mul_of_nonneg_right h1 hy.le
  have h3 : (y ^ a - x ^ a) / (y ^ a) ^ 2 ≤ (x ^ a)⁻¹ - (y ^ a)⁻¹ := by
    have : (x ^ a)⁻¹ - (y ^ a)⁻¹ = (y ^ a - x ^ a) / (x ^ a * y ^ a) := by
      field_simp
    rw [this]
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  calc a * (y - x) * ((y ^ a)⁻¹ / y) = a * (y - x) * (y ^ a)⁻¹ / y := by ring
    _ ≤ _ := h2.trans h3

lemma term_tail {x y r a : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hr : y ≤ r * x) (ha0 : 0 < a)
    (ha1 : a < 1) :
    (y - x) * x ^ (-a - 1) ≤ (r ^ (a + 1) / a) * (x ^ (-a) - y ^ (-a)) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hr0 : 0 < r := by
    by_contra h
    push Not at h
    nlinarith
  have h1 := convex_step hx hxy ha0 ha1.le
  have h2 : x ^ (-a - 1) ≤ r ^ (a + 1) * y ^ (-a - 1) := by
    have hh : y / r ≤ x := by rw [div_le_iff₀ hr0]; linarith
    have := Real.rpow_le_rpow_of_nonpos (div_pos hy hr0) hh (show -a - 1 ≤ 0 by linarith)
    rw [Real.div_rpow hy.le hr0.le] at this
    have e : r ^ (-a - 1) = (r ^ (a + 1))⁻¹ := by
      rw [← Real.rpow_neg hr0.le]; congr 1; ring
    rw [e] at this
    have hrp : 0 < r ^ (a + 1) := Real.rpow_pos_of_pos hr0 _
    calc x ^ (-a - 1) ≤ y ^ (-a - 1) / (r ^ (a + 1))⁻¹ := this
      _ = r ^ (a + 1) * y ^ (-a - 1) := by field_simp
  have hyx : 0 ≤ y - x := by linarith
  have hrp : 0 < r ^ (a + 1) := Real.rpow_pos_of_pos hr0 _
  calc (y - x) * x ^ (-a - 1) ≤ (y - x) * (r ^ (a + 1) * y ^ (-a - 1)) :=
        mul_le_mul_of_nonneg_left h2 hyx
    _ = (r ^ (a + 1) / a) * (a * (y - x) * y ^ (-a - 1)) := by field_simp
    _ ≤ (r ^ (a + 1) / a) * (x ^ (-a) - y ^ (-a)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

lemma term_pref {x y r a : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hr : y ≤ r * x) (ha0 : 0 < a)
    (ha1 : a < 1) :
    (y - x) * x ^ (-a) ≤ (r ^ a / (1 - a)) * (y ^ (1 - a) - x ^ (1 - a)) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hr0 : 0 < r := by
    by_contra h
    push Not at h
    nlinarith
  have h1 := concave_step hx hxy (show 0 ≤ 1 - a by linarith) (show 1 - a ≤ 1 by linarith)
  have e0 : (1 - a) - 1 = -a := by ring
  rw [e0] at h1
  have h2 : x ^ (-a) ≤ r ^ a * y ^ (-a) := by
    have hh : y / r ≤ x := by rw [div_le_iff₀ hr0]; linarith
    have := Real.rpow_le_rpow_of_nonpos (div_pos hy hr0) hh (show -a ≤ 0 by linarith)
    rw [Real.div_rpow hy.le hr0.le] at this
    have e : r ^ (-a) = (r ^ a)⁻¹ := Real.rpow_neg hr0.le a
    rw [e] at this
    have hrp : 0 < r ^ a := Real.rpow_pos_of_pos hr0 _
    calc x ^ (-a) ≤ y ^ (-a) / (r ^ a)⁻¹ := this
      _ = r ^ a * y ^ (-a) := by field_simp
  have hyx : 0 ≤ y - x := by linarith
  have hrp : 0 < r ^ a := Real.rpow_pos_of_pos hr0 _
  have h1a : 0 < 1 - a := by linarith
  calc (y - x) * x ^ (-a) ≤ (y - x) * (r ^ a * y ^ (-a)) :=
        mul_le_mul_of_nonneg_left h2 hyx
    _ = (r ^ a / (1 - a)) * ((1 - a) * (y - x) * y ^ (-a)) := by field_simp
    _ ≤ (r ^ a / (1 - a)) * (y ^ (1 - a) - x ^ (1 - a)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)


structure HP (θ : ℕ → ℝ) (r : ℝ) : Prop where
  h0 : θ 0 = 1
  mono : StrictMono θ
  hr : ∀ j, θ (j + 1) ≤ r * θ j

lemma HP.pos {θ : ℕ → ℝ} {r : ℝ} (h : HP θ r) (j : ℕ) : 0 < θ j := by
  have : θ 0 ≤ θ j := h.mono.monotone (Nat.zero_le j)
  rw [h.h0] at this
  linarith

lemma HP.r_gt {θ : ℕ → ℝ} {r : ℝ} (h : HP θ r) : 1 < r := by
  have h1 := h.hr 0
  have h2 : θ 0 < θ 1 := h.mono (by norm_num)
  rw [h.h0] at h1 h2
  linarith

lemma tail_part {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) (ha0 : 0 < α) (ha1 : α < 1) (J n : ℕ) :
    ∑ i ∈ Finset.range n, (θ (i + J + 1) - θ (i + J)) * θ (i + J) ^ (-α - 1) ≤
      (r ^ (α + 1) / α) * (θ J ^ (-α) - θ (n + J) ^ (-α)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := term_tail (h.pos (n + J)) (h.mono.monotone (Nat.le_succ _)) (h.hr (n + J)) ha0 ha1
    have e : n + 1 + J = n + J + 1 := by ring
    rw [e]
    nlinarith [this, ih]

lemma tail_bound {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) (ha0 : 0 < α) (ha1 : α < 1) (J n : ℕ) :
    ∑ i ∈ Finset.range n, (θ (i + J + 1) - θ (i + J)) * θ (i + J) ^ (-α - 1) ≤
      (r ^ (α + 1) / α) * θ J ^ (-α) := by
  refine (tail_part h ha0 ha1 J n).trans ?_
  have hr0 : 0 < r := by have := h.r_gt; linarith
  have : 0 < θ (n + J) ^ (-α) := Real.rpow_pos_of_pos (h.pos _) _
  have hc : 0 < r ^ (α + 1) / α := by positivity
  nlinarith

lemma tail_summable {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) (ha0 : 0 < α) (ha1 : α < 1) (J : ℕ) :
    Summable (fun i : ℕ => (θ (i + J + 1) - θ (i + J)) * θ (i + J) ^ (-α - 1)) := by
  apply summable_of_sum_range_le (c := (r ^ (α + 1) / α) * θ J ^ (-α))
  · intro i
    have h1 : 0 ≤ θ (i + J + 1) - θ (i + J) := by
      have := h.mono (show i + J < i + J + 1 by omega)
      linarith
    have := Real.rpow_pos_of_pos (h.pos (i + J)) (-α - 1)
    positivity
  · exact tail_bound h ha0 ha1 J

lemma tail_tsum {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) (ha0 : 0 < α) (ha1 : α < 1) (J : ℕ) :
    ∑' i : ℕ, (θ (i + J + 1) - θ (i + J)) * θ (i + J) ^ (-α - 1) ≤
      (r ^ (α + 1) / α) * θ J ^ (-α) :=
  (tail_summable h ha0 ha1 J).tsum_le_of_sum_range_le (tail_bound h ha0 ha1 J)

lemma pref_part {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) (ha0 : 0 < α) (ha1 : α < 1) (J : ℕ) :
    ∑ i ∈ Finset.range J, (θ (i + 1) - θ i) * θ i ^ (-α) ≤
      (r ^ α / (1 - α)) * (θ J ^ (1 - α) - θ 0 ^ (1 - α)) := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := term_pref (h.pos n) (h.mono.monotone (Nat.le_succ _)) (h.hr n) ha0 ha1
    nlinarith [this, ih]

lemma pref_bound {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) (ha0 : 0 < α) (ha1 : α < 1) (J : ℕ) :
    ∑ i ∈ Finset.range J, (θ (i + 1) - θ i) * θ i ^ (-α) ≤
      (r ^ α / (1 - α)) * θ J ^ (1 - α) := by
  refine (pref_part h ha0 ha1 J).trans ?_
  have hr0 : 0 < r := by have := h.r_gt; linarith
  have : 0 < θ 0 ^ (1 - α) := Real.rpow_pos_of_pos (h.pos _) _
  have hc : 0 < r ^ α / (1 - α) := by
    have : 0 < 1 - α := by linarith
    positivity
  nlinarith

lemma K_le {E₀ E₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (ι : E₁ →L[ℝ] E₀) {t : ℝ} (ht : 0 ≤ t)
    {u a : E₀} {b : E₁} (hu : u = a + ι b) : K ι t u ≤ ‖a‖ + t * ‖b‖ := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro x ⟨a', b', -, rfl⟩
    exact add_nonneg (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))
  · exact ⟨a, b, hu, rfl⟩

lemma exists_decomp {E₀ E₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (ι : E₁ →L[ℝ] E₀) {t : ℝ}
    (u : E₀) {c : ℝ} (hc : K ι t u < c) : ∃ (a : E₀) (b : E₁), u = a + ι b ∧ ‖a‖ + t * ‖b‖ < c := by
  have hne : ({x : ℝ | ∃ (a : E₀) (b : E₁), u = a + ι b ∧ x = ‖a‖ + t * ‖b‖}).Nonempty :=
    ⟨‖u‖ + t * ‖(0 : E₁)‖, u, 0, by simp, rfl⟩
  obtain ⟨x, ⟨a, b, hab, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne hc
  exact ⟨a, b, hab, hx⟩

lemma tail_norm {E₀ E₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (ι : E₁ →L[ℝ] E₀)
    {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) (ha0 : 0 < α) (ha1 : α < 1)
    {M : ℝ} (hM : 0 ≤ M) {u : E₀} {v : ℕ → E₁}
    (hs : HasSum (fun j => (θ (j + 1) - θ j) • ι (v j)) u)
    (hb : ∀ j, ‖ι (v j)‖ ≤ M * θ j ^ (-α - 1)) (J : ℕ) :
    ‖u - ∑ i ∈ Finset.range J, (θ (i + 1) - θ i) • ι (v i)‖ ≤
      M * ((r ^ (α + 1) / α) * θ J ^ (-α)) := by
  have h1 := (hasSum_nat_add_iff' J).mpr hs
  have h2 := ((tail_summable h ha0 ha1 J).hasSum).mul_left M
  refine le_trans (h1.norm_le_of_bounded h2 ?_) ?_
  · intro n
    have hpos : 0 ≤ θ (n + J + 1) - θ (n + J) := by
      have := h.mono (show n + J < n + J + 1 by omega)
      linarith
    rw [norm_smul, Real.norm_of_nonneg hpos]
    calc (θ (n + J + 1) - θ (n + J)) * ‖ι (v (n + J))‖
        ≤ (θ (n + J + 1) - θ (n + J)) * (M * θ (n + J) ^ (-α - 1)) :=
          mul_le_mul_of_nonneg_left (hb _) hpos
      _ = M * ((θ (n + J + 1) - θ (n + J)) * θ (n + J) ^ (-α - 1)) := by ring
  · exact mul_le_mul_of_nonneg_left (tail_tsum h ha0 ha1 J) hM

lemma pref_norm {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) (ha0 : 0 < α) (ha1 : α < 1)
    {M : ℝ} (hM : 0 ≤ M) {v : ℕ → E₁} (hb : ∀ j, ‖v j‖ ≤ M * θ j ^ (-α)) (J : ℕ) :
    ‖∑ i ∈ Finset.range J, (θ (i + 1) - θ i) • v i‖ ≤
      M * ((r ^ α / (1 - α)) * θ J ^ (1 - α)) := by
  refine (norm_sum_le _ _).trans ?_
  have : ∑ i ∈ Finset.range J, ‖(θ (i + 1) - θ i) • v i‖ ≤
      ∑ i ∈ Finset.range J, M * ((θ (i + 1) - θ i) * θ i ^ (-α)) := by
    apply Finset.sum_le_sum
    intro i _
    have hpos : 0 ≤ θ (i + 1) - θ i := by
      have := h.mono (show i < i + 1 by omega)
      linarith
    rw [norm_smul, Real.norm_of_nonneg hpos]
    calc (θ (i + 1) - θ i) * ‖v i‖ ≤ (θ (i + 1) - θ i) * (M * θ i ^ (-α)) :=
          mul_le_mul_of_nonneg_left (hb _) hpos
      _ = M * ((θ (i + 1) - θ i) * θ i ^ (-α)) := by ring
  refine this.trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (pref_bound h ha0 ha1 J) hM

lemma inv_rpow_eq {t : ℝ} (ht : 0 < t) (a : ℝ) : t⁻¹ ^ a = t ^ (-a) := by
  rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]

lemma exists_scale {θ : ℕ → ℝ} {r : ℝ} (h : HP θ r) (hθ : Filter.Tendsto θ Filter.atTop Filter.atTop)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∃ J : ℕ, t⁻¹ ≤ θ J ∧ θ J ≤ r * t⁻¹ := by
  have hex : ∃ J : ℕ, t⁻¹ ≤ θ J := by
    obtain ⟨J, hJ⟩ := (Filter.tendsto_atTop.mp hθ t⁻¹).exists
    exact ⟨J, hJ⟩
  classical
  have hs1 : 1 < t⁻¹ := by
    rw [lt_inv_comm₀ one_pos ht]; simpa using ht1
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, h.h0] at this
    linarith
  obtain ⟨J', hJ'⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hmin : ¬ t⁻¹ ≤ θ J' := Nat.find_min hex (by omega)
  push Not at hmin
  rw [hJ']
  calc θ (J'.succ) ≤ r * θ J' := h.hr J'
    _ ≤ r * t⁻¹ := by
      have := h.r_gt
      nlinarith

lemma easy_dir {E₀ E₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (ι : E₁ →L[ℝ] E₀)
    {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) (hθ : Filter.Tendsto θ Filter.atTop Filter.atTop)
    (ha0 : 0 < α) (ha1 : α < 1) {M : ℝ} (hM : 0 ≤ M) {u : E₀}
    (hin : InHormander ι θ α u M) {t : ℝ} (ht : 0 < t) :
    K ι t u ≤ ((r ^ (α + 1) / α) + (r ^ α / (1 - α)) * r) * M * t ^ α := by
  obtain ⟨v, hs, hb⟩ := hin
  have hr0 : 0 < r := by have := h.r_gt; linarith
  have hCT : 0 < r ^ (α + 1) / α := by positivity
  have hCP : 0 < r ^ α / (1 - α) := by
    have : 0 < 1 - α := by linarith
    positivity
  by_cases ht1 : 1 ≤ t
  · have hu := tail_norm ι h ha0 ha1 hM hs (fun j => (hb j).1) 0
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, h.h0, Real.one_rpow, mul_one] at hu
    have hk := K_le ι ht.le (u := u) (a := u) (b := 0) (by simp)
    have h1 : 1 ≤ t ^ α := Real.one_le_rpow ht1 ha0.le
    simp only [norm_zero, mul_zero, add_zero] at hk
    have h2 : M * (r ^ (α + 1) / α) * 1 ≤ ((r ^ (α + 1) / α) + (r ^ α / (1 - α)) * r) * M * t ^ α := by
      have : 0 ≤ M * (r ^ α / (1 - α) * r) := by positivity
      have h3 : M * (r ^ (α + 1) / α) * 1 ≤ M * (r ^ (α + 1) / α) * t ^ α :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      nlinarith [mul_nonneg this (Real.rpow_nonneg ht.le α)]
    nlinarith
  · push Not at ht1
    obtain ⟨J, hJ1, hJ2⟩ := exists_scale h hθ ht ht1
    have hta := tail_norm ι h ha0 ha1 hM hs (fun j => (hb j).1) J
    have hpa := pref_norm h ha0 ha1 hM (fun j => (hb j).2) J
    have hdec : u = (u - ∑ i ∈ Finset.range J, (θ (i + 1) - θ i) • ι (v i)) +
        ι (∑ i ∈ Finset.range J, (θ (i + 1) - θ i) • v i) := by
      simp [map_sum, map_smul]
    have hk := K_le ι ht.le hdec
    have hJpos : 0 < θ J := h.pos J
    have e1 : θ J ^ (-α) ≤ t ^ α := by
      have := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr ht) hJ1 (show -α ≤ 0 by linarith)
      rw [inv_rpow_eq ht] at this
      simpa using this
    have e2 : t * θ J ^ (1 - α) ≤ r * t ^ α := by
      have h1 : θ J ^ (1 - α) ≤ (r * t⁻¹) ^ (1 - α) :=
        Real.rpow_le_rpow hJpos.le hJ2 (by linarith)
      rw [Real.mul_rpow hr0.le (inv_pos.mpr ht).le, inv_rpow_eq ht] at h1
      have h2 : t * t ^ (-(1 - α)) = t ^ α := by
        have := Real.rpow_add ht 1 (-(1 - α))
        rw [Real.rpow_one] at this
        rw [← this]
        congr 1; ring
      have h3 : r ^ (1 - α) ≤ r := by
        calc r ^ (1 - α) ≤ r ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h.r_gt.le (by linarith)
          _ = r := Real.rpow_one r
      have h4 : 0 < t ^ (-(1 - α)) := Real.rpow_pos_of_pos ht _
      calc t * θ J ^ (1 - α) ≤ t * (r ^ (1 - α) * t ^ (-(1 - α))) :=
            mul_le_mul_of_nonneg_left h1 ht.le
        _ = r ^ (1 - α) * (t * t ^ (-(1 - α))) := by ring
        _ = r ^ (1 - α) * t ^ α := by rw [h2]
        _ ≤ r * t ^ α := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht.le α)
    have e3 : M * ((r ^ (α + 1) / α) * θ J ^ (-α)) ≤ M * ((r ^ (α + 1) / α) * t ^ α) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 hCT.le) hM
    have e4 : t * (M * ((r ^ α / (1 - α)) * θ J ^ (1 - α))) ≤
        M * ((r ^ α / (1 - α)) * (r * t ^ α)) := by
      calc t * (M * ((r ^ α / (1 - α)) * θ J ^ (1 - α)))
          = M * ((r ^ α / (1 - α)) * (t * θ J ^ (1 - α))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hCP.le) hM
    have e5 : t * ‖∑ i ∈ Finset.range J, (θ (i + 1) - θ i) • v i‖ ≤
        t * (M * ((r ^ α / (1 - α)) * θ J ^ (1 - α))) :=
      mul_le_mul_of_nonneg_left hpa ht.le
    nlinarith

lemma rpow_neg_le {x y R p : ℝ} (hx : 0 < x) (hy : 0 < y) (hR : 0 < R) (hp : 0 ≤ p)
    (h : y ≤ R * x) : x ^ (-p) ≤ R ^ p * y ^ (-p) := by
  have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
  have hRp : 0 < R ^ p := Real.rpow_pos_of_pos hR p
  have h1 : y ^ p ≤ R ^ p * x ^ p := by
    rw [← Real.mul_rpow hR.le hx.le]
    exact Real.rpow_le_rpow hy.le h hp
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  rw [← div_eq_mul_inv, le_div_iff₀ hyp, inv_mul_le_iff₀ hxp]
  linarith

lemma tele_sum {θ : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (θ (j + 1) - θ j) = θ b - θ a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    ring

lemma step_lacunary {θ : ℕ → ℝ} {r : ℝ} (h : HP θ r)
    (hθ : Filter.Tendsto θ Filter.atTop Filter.atTop) (i : ℕ) :
    ∃ i' : ℕ, i < i' ∧ 2 * θ i ≤ θ i' ∧ θ i' ≤ 2 * r * θ i := by
  classical
  have hex : ∃ j : ℕ, 2 * θ i ≤ θ j := by
    obtain ⟨J, hJ⟩ := (Filter.tendsto_atTop.mp hθ (2 * θ i)).exists
    exact ⟨J, hJ⟩
  have hpos := h.pos i
  have hspec := Nat.find_spec hex
  have hgt : i < Nat.find hex := by
    by_contra hcon
    push Not at hcon
    have := h.mono.monotone hcon
    linarith
  obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by omega)
  have hmin : ¬ 2 * θ i ≤ θ j' := Nat.find_min hex (by omega)
  push Not at hmin
  refine ⟨Nat.find hex, hgt, hspec, ?_⟩
  rw [hj']
  have hr0 : 0 < r := by have := h.r_gt; linarith
  calc θ (j'.succ) ≤ r * θ j' := h.hr j'
    _ ≤ r * (2 * θ i) := mul_le_mul_of_nonneg_left hmin.le hr0.le
    _ = 2 * r * θ i := by ring

lemma exists_lacunary {θ : ℕ → ℝ} {r : ℝ} (h : HP θ r)
    (hθ : Filter.Tendsto θ Filter.atTop Filter.atTop) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧
      ∀ k, 2 * θ (f k) ≤ θ (f (k + 1)) ∧ θ (f (k + 1)) ≤ 2 * r * θ (f k) := by
  choose g hg using step_lacunary h hθ
  refine ⟨fun k => Nat.rec 0 (fun _ i => g i) k, rfl, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    exact (hg _).1
  · intro k
    exact (hg _).2

lemma blocks_exist {f : ℕ → ℕ} (hf0 : f 0 = 0) (hfm : StrictMono f) (j : ℕ) :
    ∃ k : ℕ, f k ≤ j ∧ j < f (k + 1) := by
  classical
  have hex : ∃ k : ℕ, j < f (k + 1) :=
    ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (hfm.id_le (j + 1))⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, hf0]; exact Nat.zero_le _
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have := Nat.find_min hex (show m < Nat.find hex by omega)
    rw [hm]
    push Not at this
    exact this

lemma blocks_unique {f : ℕ → ℕ} (hfm : StrictMono f) {j k k' : ℕ} (h1 : f k ≤ j)
    (h2 : j < f (k + 1)) (h1' : f k' ≤ j) (h2' : j < f (k' + 1)) : k' = k := by
  rcases lt_trichotomy k' k with hlt | heq | hgt
  · exfalso
    have : f (k' + 1) ≤ f k := hfm.monotone (by omega)
    omega
  · exact heq
  · exfalso
    have : f (k + 1) ≤ f k' := hfm.monotone (by omega)
    omega

lemma hard_core {E₀ E₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (ι : E₁ →L[ℝ] E₀)
    {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) (hθ : Filter.Tendsto θ Filter.atTop Filter.atTop)
    (ha0 : 0 < α) (ha1 : α < 1)
    {f : ℕ → ℕ} (hf0 : f 0 = 0) (hfm : StrictMono f)
    (hf : ∀ k, 2 * θ (f k) ≤ θ (f (k + 1)) ∧ θ (f (k + 1)) ≤ 2 * r * θ (f k))
    {u : E₀} {N E : ℝ} (hN : 0 ≤ N) (hE : 0 ≤ E)
    (A : ℕ → E₀) (B : ℕ → E₁)
    (P1 : ∀ k, u = A k + ι (B k)) (P2 : ∀ k, ‖A k‖ ≤ E * θ (f k) ^ (-α))
    (P3 : ∀ k, ‖B k‖ ≤ 2 * N * θ (f k) ^ (1 - α)) (P5 : B 0 = 0) :
    InHormander ι θ α u
      (2 * E * (2 * r) ^ (α + 1) + 2 * N * (1 + 2 * r) * (2 * r) ^ α) := by
  have hr1 := h.r_gt
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < 2 * r := by linarith
  have hpos : ∀ k, 0 < θ (f k) := fun k => h.pos _
  have hDpos : ∀ k, θ (f k) ≤ θ (f (k + 1)) - θ (f k) := fun k => by linarith [(hf k).1]
  -- the scalars and elements
  obtain ⟨c, hc⟩ : ∃ c : ℕ → E₁, ∀ k,
      c k = (θ (f (k + 1)) - θ (f k))⁻¹ • (B (k + 1) - B k) := ⟨_, fun _ => rfl⟩
  choose kk hkk using blocks_exist hf0 hfm
  have hkk_eq : ∀ j k, f k ≤ j → j < f (k + 1) → kk j = k := fun j k h1 h2 =>
    blocks_unique hfm h1 h2 (hkk j).1 (hkk j).2
  -- bound on the images
  have hc1 : ∀ k, ‖ι (c k)‖ ≤ 2 * E * θ (f k) ^ (-α - 1) := by
    intro k
    have hx := hpos k
    have hx' : θ (f k) ≤ θ (f (k + 1)) := by linarith [(hf k).1]
    have hD : 0 < θ (f (k + 1)) - θ (f k) := lt_of_lt_of_le hx (hDpos k)
    have ib : ∀ m, ι (B m) = u - A m := fun m => by rw [P1 m]; abel
    have e1 : ι (c k) = (θ (f (k + 1)) - θ (f k))⁻¹ • (A k - A (k + 1)) := by
      rw [hc, map_smul, map_sub, ib, ib]
      congr 1
      abel
    rw [e1, norm_smul, norm_inv, Real.norm_of_nonneg hD.le]
    have hn : ‖A k - A (k + 1)‖ ≤ 2 * E * θ (f k) ^ (-α) := by
      have h3 : θ (f (k + 1)) ^ (-α) ≤ θ (f k) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hx hx' (by linarith)
      calc ‖A k - A (k + 1)‖ ≤ ‖A k‖ + ‖A (k + 1)‖ := norm_sub_le _ _
        _ ≤ E * θ (f k) ^ (-α) + E * θ (f (k + 1)) ^ (-α) := add_le_add (P2 k) (P2 (k + 1))
        _ ≤ E * θ (f k) ^ (-α) + E * θ (f k) ^ (-α) := by
            gcongr
        _ = 2 * E * θ (f k) ^ (-α) := by ring
    have e2 : θ (f k) ^ (-α - 1) = θ (f k) ^ (-α) / θ (f k) := by
      rw [Real.rpow_sub hx, Real.rpow_one]
    rw [e2]
    calc (θ (f (k + 1)) - θ (f k))⁻¹ * ‖A k - A (k + 1)‖
        ≤ (θ (f k))⁻¹ * (2 * E * θ (f k) ^ (-α)) := by
          apply mul_le_mul (inv_anti₀ hx (hDpos k)) hn (norm_nonneg _) (inv_nonneg.mpr hx.le)
      _ = 2 * E * (θ (f k) ^ (-α) / θ (f k)) := by field_simp
  have hc2 : ∀ k, ‖c k‖ ≤ 2 * N * (1 + 2 * r) * θ (f k) ^ (-α) := by
    intro k
    have hx := hpos k
    have hx' : θ (f k) ≤ θ (f (k + 1)) := by linarith [(hf k).1]
    have hD : 0 < θ (f (k + 1)) - θ (f k) := lt_of_lt_of_le hx (hDpos k)
    rw [hc, norm_smul, norm_inv, Real.norm_of_nonneg hD.le]
    have hb1 : θ (f (k + 1)) ^ (1 - α) ≤ 2 * r * θ (f k) ^ (1 - α) := by
      have h1 : θ (f (k + 1)) ^ (1 - α) ≤ (2 * r * θ (f k)) ^ (1 - α) :=
        Real.rpow_le_rpow (by linarith) (hf k).2 (by linarith)
      rw [Real.mul_rpow hR0.le hx.le] at h1
      have h3 : (2 * r) ^ (1 - α) ≤ 2 * r := by
        calc (2 * r) ^ (1 - α) ≤ (2 * r) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          _ = 2 * r := Real.rpow_one _
      have h4 : 0 < θ (f k) ^ (1 - α) := Real.rpow_pos_of_pos hx _
      calc θ (f (k + 1)) ^ (1 - α) ≤ (2 * r) ^ (1 - α) * θ (f k) ^ (1 - α) := h1
        _ ≤ 2 * r * θ (f k) ^ (1 - α) := mul_le_mul_of_nonneg_right h3 h4.le
    have hn : ‖B (k + 1) - B k‖ ≤ 2 * N * (1 + 2 * r) * θ (f k) ^ (1 - α) := by
      calc ‖B (k + 1) - B k‖ ≤ ‖B (k + 1)‖ + ‖B k‖ := norm_sub_le _ _
        _ ≤ 2 * N * θ (f (k + 1)) ^ (1 - α) + 2 * N * θ (f k) ^ (1 - α) :=
            add_le_add (P3 (k + 1)) (P3 k)
        _ ≤ 2 * N * (2 * r * θ (f k) ^ (1 - α)) + 2 * N * θ (f k) ^ (1 - α) := by
            gcongr
        _ = 2 * N * (1 + 2 * r) * θ (f k) ^ (1 - α) := by ring
    have e2 : θ (f k) ^ (-α) = θ (f k) ^ (1 - α) / θ (f k) := by
      rw [← Real.rpow_sub_one hx.ne']; congr 1; ring
    rw [e2]
    calc (θ (f (k + 1)) - θ (f k))⁻¹ * ‖B (k + 1) - B k‖
        ≤ (θ (f k))⁻¹ * (2 * N * (1 + 2 * r) * θ (f k) ^ (1 - α)) := by
          apply mul_le_mul (inv_anti₀ hx (hDpos k)) hn (norm_nonneg _) (inv_nonneg.mpr hx.le)
      _ = 2 * N * (1 + 2 * r) * (θ (f k) ^ (1 - α) / θ (f k)) := by field_simp
  -- the sequence
  set M : ℝ := 2 * E * (2 * r) ^ (α + 1) + 2 * N * (1 + 2 * r) * (2 * r) ^ α with hM
  have hM1 : 0 ≤ 2 * E * (2 * r) ^ (α + 1) := by positivity
  have hM2 : 0 ≤ 2 * N * (1 + 2 * r) * (2 * r) ^ α := by positivity
  have hbd : ∀ j, ‖ι (c (kk j))‖ ≤ M * θ j ^ (-α - 1) ∧ ‖c (kk j)‖ ≤ M * θ j ^ (-α) := by
    intro j
    obtain ⟨hj1, hj2⟩ := hkk j
    have hx := hpos (kk j)
    have hjpos := h.pos j
    have hjle : θ j ≤ 2 * r * θ (f (kk j)) :=
      le_trans (h.mono.monotone (by omega : j ≤ f (kk j + 1))) (hf _).2
    have r1 : θ (f (kk j)) ^ (-α - 1) ≤ (2 * r) ^ (α + 1) * θ j ^ (-α - 1) := by
      have := rpow_neg_le (p := α + 1) hx hjpos hR0 (by linarith) hjle
      rw [show -(α + 1) = -α - 1 by ring] at this
      exact this
    have r2 : θ (f (kk j)) ^ (-α) ≤ (2 * r) ^ α * θ j ^ (-α) :=
      rpow_neg_le (p := α) hx hjpos hR0 ha0.le hjle
    have p1 := Real.rpow_pos_of_pos hjpos (-α - 1)
    have p2 := Real.rpow_pos_of_pos hjpos (-α)
    constructor
    · calc ‖ι (c (kk j))‖ ≤ 2 * E * θ (f (kk j)) ^ (-α - 1) := hc1 _
        _ ≤ 2 * E * ((2 * r) ^ (α + 1) * θ j ^ (-α - 1)) :=
            mul_le_mul_of_nonneg_left r1 (by positivity)
        _ = (2 * E * (2 * r) ^ (α + 1)) * θ j ^ (-α - 1) := by ring
        _ ≤ M * θ j ^ (-α - 1) := mul_le_mul_of_nonneg_right (by linarith) p1.le
    · calc ‖c (kk j)‖ ≤ 2 * N * (1 + 2 * r) * θ (f (kk j)) ^ (-α) := hc2 _
        _ ≤ 2 * N * (1 + 2 * r) * ((2 * r) ^ α * θ j ^ (-α)) :=
            mul_le_mul_of_nonneg_left r2 (by positivity)
        _ = (2 * N * (1 + 2 * r) * (2 * r) ^ α) * θ j ^ (-α) := by ring
        _ ≤ M * θ j ^ (-α) := mul_le_mul_of_nonneg_right (by linarith) p2.le
  refine ⟨fun j => c (kk j), ?_, hbd⟩
  -- summability
  have hMnn : 0 ≤ M := by linarith
  have hsum : Summable (fun j => (θ (j + 1) - θ j) • ι (c (kk j))) := by
    have hg := (tail_summable h ha0 ha1 0).mul_left M
    simp only [Nat.add_zero] at hg
    refine Summable.of_norm_bounded hg ?_
    intro j
    have hpos' : 0 ≤ θ (j + 1) - θ j := by
      have := h.mono (show j < j + 1 by omega)
      linarith
    rw [norm_smul, Real.norm_of_nonneg hpos']
    calc (θ (j + 1) - θ j) * ‖ι (c (kk j))‖
        ≤ (θ (j + 1) - θ j) * (M * θ j ^ (-α - 1)) :=
          mul_le_mul_of_nonneg_left (hbd j).1 hpos'
      _ = M * ((θ (j + 1) - θ j) * θ j ^ (-α - 1)) := by ring
  -- partial sums along the blocks
  have hblock : ∀ K, ∑ j ∈ Finset.range (f K), (θ (j + 1) - θ j) • ι (c (kk j)) = ι (B K) := by
    intro K
    induction K with
    | zero => simp [hf0, P5]
    | succ K ih =>
      rw [← Finset.sum_range_add_sum_Ico _ (hfm.monotone (Nat.le_succ K)), ih]
      have e1 : ∑ j ∈ Finset.Ico (f K) (f (K + 1)), (θ (j + 1) - θ j) • ι (c (kk j)) =
          ∑ j ∈ Finset.Ico (f K) (f (K + 1)), (θ (j + 1) - θ j) • ι (c K) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [Finset.mem_Ico] at hj
        rw [hkk_eq j K hj.1 hj.2]
      rw [e1, ← Finset.sum_smul, tele_sum (hfm.monotone (Nat.le_succ K))]
      have hD : θ (f (K + 1)) - θ (f K) ≠ 0 := by
        have := lt_of_lt_of_le (hpos K) (hDpos K)
        exact this.ne'
      have e2 : (θ (f (K + 1)) - θ (f K)) • ι (c K) = ι (B (K + 1)) - ι (B K) := by
        rw [hc, map_smul, map_sub, smul_smul, mul_inv_cancel₀ hD, one_smul]
      rw [e2]
      abel
  obtain ⟨s, hs⟩ := hsum
  have hlim1 : Filter.Tendsto (fun K => ∑ j ∈ Finset.range (f K),
      (θ (j + 1) - θ j) • ι (c (kk j))) Filter.atTop (nhds s) :=
    hs.tendsto_sum_nat.comp hfm.tendsto_atTop
  have hθf : Filter.Tendsto (fun K => θ (f K)) Filter.atTop Filter.atTop :=
    hθ.comp hfm.tendsto_atTop
  have hAlim : Filter.Tendsto A Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm P2 ?_
    have := (tendsto_rpow_neg_atTop ha0).comp hθf
    simpa using this.const_mul E
  have hlim2 : Filter.Tendsto (fun K => ι (B K)) Filter.atTop (nhds u) := by
    have e : ∀ K, ι (B K) = u - A K := fun K => by rw [P1 K]; abel
    simp_rw [e]
    simpa using (tendsto_const_nhds (x := u)).sub hAlim
  simp_rw [hblock] at hlim1
  have := tendsto_nhds_unique hlim1 hlim2
  rw [this] at hs
  exact hs

lemma InHormander_mono {E₀ E₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (ι : E₁ →L[ℝ] E₀)
    {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) {u : E₀} {M M' : ℝ} (hMM : M ≤ M')
    (hin : InHormander ι θ α u M) : InHormander ι θ α u M' := by
  obtain ⟨v, hs, hb⟩ := hin
  refine ⟨v, hs, fun j => ⟨?_, ?_⟩⟩
  · exact (hb j).1.trans (mul_le_mul_of_nonneg_right hMM (Real.rpow_nonneg (h.pos j).le _))
  · exact (hb j).2.trans (mul_le_mul_of_nonneg_right hMM (Real.rpow_nonneg (h.pos j).le _))

lemma hard_dir {E₀ E₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] (ι : E₁ →L[ℝ] E₀)
    {θ : ℕ → ℝ} {r α : ℝ} (h : HP θ r) (hθ : Filter.Tendsto θ Filter.atTop Filter.atTop)
    (ha0 : 0 < α) (ha1 : α < 1) {u : E₀} {N : ℝ} (hN : 0 < N)
    (hK : ∀ t : ℝ, 0 < t → K ι t u ≤ N * t ^ α) :
    InHormander ι θ α u
      ((4 * (1 + ‖ι‖) * (2 * r) ^ α * (2 * r) ^ (α + 1) + 2 * (1 + 2 * r) * (2 * r) ^ α) * N) := by
  have hr1 := h.r_gt
  have hR1 : 1 ≤ 2 * r := by linarith
  have hR0 : 0 < 2 * r := by linarith
  obtain ⟨f, hf0, hfm, hf⟩ := exists_lacunary h hθ
  -- near optimal decompositions
  have hdec : ∀ j, ∃ (a : E₀) (b : E₁), u = a + ι b ∧ ‖a‖ ≤ 2 * N * θ j ^ (-α) ∧
      ‖b‖ ≤ 2 * N * θ j ^ (1 - α) := by
    intro j
    have hj := h.pos j
    have ht : 0 < (θ j)⁻¹ := inv_pos.mpr hj
    have hlt : K ι (θ j)⁻¹ u < 2 * N * (θ j)⁻¹ ^ α := by
      have h1 := hK _ ht
      have h2 : 0 < N * (θ j)⁻¹ ^ α := mul_pos hN (Real.rpow_pos_of_pos ht _)
      linarith
    obtain ⟨a, b, hab, hn⟩ := exists_decomp ι u hlt
    rw [inv_rpow_eq hj] at hn
    have hb0 : 0 ≤ (θ j)⁻¹ * ‖b‖ := mul_nonneg ht.le (norm_nonneg _)
    refine ⟨a, b, hab, by linarith [norm_nonneg a], ?_⟩
    have h3 : (θ j)⁻¹ * ‖b‖ ≤ 2 * N * θ j ^ (-α) := by linarith [norm_nonneg a]
    have h4 : ‖b‖ ≤ θ j * (2 * N * θ j ^ (-α)) := by
      calc ‖b‖ = θ j * ((θ j)⁻¹ * ‖b‖) := by field_simp
        _ ≤ θ j * (2 * N * θ j ^ (-α)) := mul_le_mul_of_nonneg_left h3 hj.le
    have e : θ j * θ j ^ (-α) = θ j ^ (1 - α) := by
      rw [show 1 - α = -α + 1 by ring, Real.rpow_add_one hj.ne']; ring
    calc ‖b‖ ≤ θ j * (2 * N * θ j ^ (-α)) := h4
      _ = 2 * N * (θ j * θ j ^ (-α)) := by ring
      _ = 2 * N * θ j ^ (1 - α) := by rw [e]
  choose Aj Bj hj using hdec
  obtain ⟨A, B, hA0, hAs, hB0, hBs⟩ : ∃ (A : ℕ → E₀) (B : ℕ → E₁), A 0 = u ∧
      (∀ k, A (k + 1) = Aj (f k)) ∧ B 0 = 0 ∧ ∀ k, B (k + 1) = Bj (f k) :=
    ⟨fun k => Nat.rec u (fun k _ => Aj (f k)) k, fun k => Nat.rec 0 (fun k _ => Bj (f k)) k,
      rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  have hpow1 : 1 ≤ (2 * r) ^ α := Real.one_le_rpow hR1 ha0.le
  have hnorm0 : 0 ≤ ‖ι‖ := norm_nonneg _
  have hE0 : 0 ≤ 2 * N * (1 + ‖ι‖) * (2 * r) ^ α := by positivity
  have P1 : ∀ k, u = A k + ι (B k) := by
    intro k
    cases k with
    | zero => simp [hA0, hB0]
    | succ k => rw [hAs, hBs]; exact (hj (f k)).1
  have P2 : ∀ k, ‖A k‖ ≤ (2 * N * (1 + ‖ι‖) * (2 * r) ^ α) * θ (f k) ^ (-α) := by
    intro k
    cases k with
    | zero =>
      rw [hA0, hf0, h.h0, Real.one_rpow, mul_one]
      obtain ⟨hu, ha, hb⟩ := hj 0
      rw [h.h0, Real.one_rpow, mul_one] at ha hb
      have h1 : ‖ι (Bj 0)‖ ≤ ‖ι‖ * ‖Bj 0‖ := ι.le_opNorm _
      have h2 : ‖u‖ ≤ ‖Aj 0‖ + ‖ι (Bj 0)‖ := by
        calc ‖u‖ = ‖Aj 0 + ι (Bj 0)‖ := by rw [← hu]
          _ ≤ _ := norm_add_le _ _
      have h3 : 2 * N * (1 + ‖ι‖) ≤ 2 * N * (1 + ‖ι‖) * (2 * r) ^ α := by
        have : 0 ≤ 2 * N * (1 + ‖ι‖) := by positivity
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hb hnorm0]
    | succ k =>
      rw [hAs]
      have hx := h.pos (f k)
      have hy := h.pos (f (k + 1))
      have h1 := rpow_neg_le (p := α) hx hy hR0 ha0.le (hf k).2
      calc ‖Aj (f k)‖ ≤ 2 * N * θ (f k) ^ (-α) := (hj _).2.1
        _ ≤ 2 * N * ((2 * r) ^ α * θ (f (k + 1)) ^ (-α)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * N * (2 * r) ^ α) * θ (f (k + 1)) ^ (-α) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy.le _)
            have : 0 ≤ 2 * N * (2 * r) ^ α := by positivity
            nlinarith
  have P3 : ∀ k, ‖B k‖ ≤ 2 * N * θ (f k) ^ (1 - α) := by
    intro k
    cases k with
    | zero =>
      rw [hB0, norm_zero]
      have := Real.rpow_nonneg (h.pos (f 0)).le (1 - α)
      positivity
    | succ k =>
      rw [hBs]
      have hx := h.pos (f k)
      have hx' : θ (f k) ≤ θ (f (k + 1)) := by linarith [(hf k).1]
      calc ‖Bj (f k)‖ ≤ 2 * N * θ (f k) ^ (1 - α) := (hj _).2.2
        _ ≤ 2 * N * θ (f (k + 1)) ^ (1 - α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hx' (by linarith)) (by positivity)
  have key := hard_core ι h hθ ha0 ha1 hf0 hfm hf hN.le hE0 A B P1 P2 P3 hB0
  convert key using 1
  ring

end OMA.H344266

theorem OMA.solution : type_of% @OMA.S_mo_344266.main := by
  intro E₀ E₁ _ _ _ _ _ _ ι _ θ h0 hmono hratio hθ α ha0 ha1
  obtain ⟨r, hr⟩ := hratio
  have h : OMA.H344266.HP θ r := ⟨h0, hmono, hr⟩
  have hr1 := h.r_gt
  refine ⟨max 1 (max (((r ^ (α + 1) / α) + (r ^ α / (1 - α)) * r))
    (4 * (1 + ‖ι‖) * (2 * r) ^ α * (2 * r) ^ (α + 1) + 2 * (1 + 2 * r) * (2 * r) ^ α)),
    le_max_left _ _, fun u => ⟨?_, ?_⟩⟩
  · intro M hM hin t ht
    have h1 := OMA.H344266.easy_dir ι h hθ ha0 ha1 hM hin ht
    have h2 : ((r ^ (α + 1) / α) + (r ^ α / (1 - α)) * r) ≤ max 1 (max (((r ^ (α + 1) / α) +
        (r ^ α / (1 - α)) * r))
        (4 * (1 + ‖ι‖) * (2 * r) ^ α * (2 * r) ^ (α + 1) + 2 * (1 + 2 * r) * (2 * r) ^ α)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    refine h1.trans ?_
    have h3 : 0 ≤ M * t ^ α := mul_nonneg hM (Real.rpow_nonneg ht.le _)
    nlinarith
  · intro N hN hK
    have h1 := OMA.H344266.hard_dir ι h hθ ha0 ha1 hN hK
    refine OMA.H344266.InHormander_mono ι h ?_ h1
    have h2 : (4 * (1 + ‖ι‖) * (2 * r) ^ α * (2 * r) ^ (α + 1) + 2 * (1 + 2 * r) * (2 * r) ^ α) ≤
        max 1 (max (((r ^ (α + 1) / α) + (r ^ α / (1 - α)) * r))
        (4 * (1 + ‖ι‖) * (2 * r) ^ α * (2 * r) ^ (α + 1) + 2 * (1 + 2 * r) * (2 * r) ^ α)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right h2 hN.le
