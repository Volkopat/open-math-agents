import OMAStatements.S_mo_199090

open OMA.S_mo_199090

lemma geo_aux (s : ℝ) (hs : 0 < s) (n : ℕ) :
    s * ∑ i ∈ Finset.range n, Real.exp (-s) ^ (i + 1) ≤ 1 := by
  set z := Real.exp (-s) with hz
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := by rw [hz]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : (1 - z) * ∑ i ∈ Finset.range n, z ^ (i + 1) ≤ z := by
    have : ∀ m : ℕ, (1 - z) * ∑ i ∈ Finset.range m, z ^ (i + 1) = z - z ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [this]
    have : 0 ≤ z ^ (n + 1) := by positivity
    linarith
  have h2 : s * z ≤ 1 - z := by
    have : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have h3 : z * Real.exp s = 1 := by
      rw [hz, ← Real.exp_add]; simp
    nlinarith
  have hsum : 0 ≤ ∑ i ∈ Finset.range n, z ^ (i + 1) := Finset.sum_nonneg (fun i _ => by positivity)
  have : s * z * ∑ i ∈ Finset.range n, z ^ (i + 1) ≤ (1 - z) * ∑ i ∈ Finset.range n, z ^ (i + 1) :=
    mul_le_mul_of_nonneg_right h2 hsum
  nlinarith

lemma log_sum_le (t : ℝ) (ht : 0 < t) (n : ℕ) :
    ∑ i ∈ Finset.range n, -Real.log (1 - Real.exp (-(((i : ℝ) + 1) * t))) ≤ Real.pi ^ 2 / 6 / t := by
  have hy : ∀ i : ℕ, |Real.exp (-(((i : ℝ) + 1) * t))| < 1 := by
    intro i
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have h1 : HasSum (fun j : ℕ => ∑ i ∈ Finset.range n,
      Real.exp (-(((i : ℝ) + 1) * t)) ^ (j + 1) / ((j : ℝ) + 1))
      (∑ i ∈ Finset.range n, -Real.log (1 - Real.exp (-(((i : ℝ) + 1) * t)))) :=
    hasSum_sum (fun i _ => Real.hasSum_pow_div_log_of_abs_lt_one (hy i))
  have hz : HasSum (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ)) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have h2 : HasSum (fun j : ℕ => (1 / t) * (1 / (((j + 1 : ℕ) : ℝ)) ^ 2))
      ((1 / t) * (Real.pi ^ 2 / 6)) := hz.mul_left _
  have h3 : (1 / t) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 6 / t := by field_simp
  rw [h3] at h2
  refine hasSum_le (fun j => ?_) h1 h2
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hg := geo_aux (((j : ℝ) + 1) * t) (by positivity) n
  have e : ∀ i : ℕ, Real.exp (-(((i : ℝ) + 1) * t)) ^ (j + 1)
      = Real.exp (-(((j : ℝ) + 1) * t)) ^ (i + 1) := by
    intro i
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [← Finset.sum_div]
  push_cast
  rw [div_le_iff₀ hj]
  have : (1 / t) * (1 / ((j : ℝ) + 1) ^ 2) * ((j : ℝ) + 1) = 1 / (((j : ℝ) + 1) * t) := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith [hg]

lemma part_count_le (a n : ℕ) (P : Nat.Partition a) (h : a ≤ n) (m : ℕ) :
    P.parts.count m ≤ n := by
  have h1 : P.parts.count m ≤ Multiset.card P.parts := Multiset.count_le_card _ _
  have h2 : Multiset.card P.parts • 1 ≤ P.parts.sum :=
    Multiset.card_nsmul_le_sum (fun x hx => P.parts_pos hx)
  rw [P.parts_sum] at h2
  simp at h2
  omega

lemma part_sum_eq (a n : ℕ) (P : Nat.Partition a) (h : a ≤ n) :
    ∑ i ∈ Finset.range n, (i + 1) * P.parts.count (i + 1) = a := by
  have hsub : P.parts.toFinset ⊆ (Finset.range n).image (fun i => i + 1) := by
    intro m hm
    rw [Multiset.mem_toFinset] at hm
    have h1 := P.parts_pos hm
    have h2 := Nat.Partition.le_of_mem_parts hm
    rw [Finset.mem_image]
    exact ⟨m - 1, by simp; omega, by omega⟩
  have := Finset.sum_multiset_count_of_subset P.parts _ hsub
  rw [P.parts_sum, Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)] at this
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) this.symm
  simp [mul_comm]

lemma part_inj (a b n : ℕ) (P : Nat.Partition a) (Q : Nat.Partition b) (ha : a ≤ n) (hb : b ≤ n)
    (h : ∀ i ∈ Finset.range n, P.parts.count (i + 1) = Q.parts.count (i + 1)) :
    (⟨a, P⟩ : Σ a : ℕ, Nat.Partition a) = ⟨b, Q⟩ := by
  have hp : P.parts = Q.parts := by
    refine Multiset.ext.mpr (fun m => ?_)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Multiset.count_eq_zero.mpr (fun hh => by have := P.parts_pos hh; omega),
        Multiset.count_eq_zero.mpr (fun hh => by have := Q.parts_pos hh; omega)]
    · by_cases hmn : m ≤ n
      · have := h (m - 1) (by simp; omega)
        rwa [Nat.sub_add_cancel hm] at this
      · rw [Multiset.count_eq_zero.mpr (fun hh => by
            have := Nat.Partition.le_of_mem_parts hh; omega),
          Multiset.count_eq_zero.mpr (fun hh => by
            have := Nat.Partition.le_of_mem_parts hh; omega)]
  have hab : a = b := by rw [← P.parts_sum, ← Q.parts_sum, hp]
  subst hab
  have : P = Q := Nat.Partition.ext hp
  rw [this]

lemma card_bound (k n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (multipartition k n : ℝ) * x ^ n ≤
      ∏ p : Fin k × Fin n, ∑ c ∈ Finset.range (n + 1), x ^ ((p.2.val + 1) * c) := by
  classical
  set Tgt : Finset (Fin k × Fin n → ℕ) :=
    Fintype.piFinset (fun _ => Finset.range (n + 1)) with hTgt
  set W : (Fin k × Fin n → ℕ) → ℕ := fun m => ∑ p, (p.2.val + 1) * m p with hW
  set S : Finset (Fin k × Fin n → ℕ) := Tgt.filter (fun m => W m = n) with hS
  have hle : ∀ f : {f : Fin k → Σ a : ℕ, Nat.Partition a // ∑ i, (f i).1 = n}, ∀ j,
      (f.1 j).1 ≤ n := by
    intro f j
    have h1 := Finset.single_le_sum (f := fun i => (f.1 i).1) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have h2 := f.2
    omega
  let φ : {f : Fin k → Σ a : ℕ, Nat.Partition a // ∑ i, (f i).1 = n} → S := fun f =>
    ⟨fun p => ((f.1 p.1).2).parts.count (p.2.val + 1), by
      rw [hS, Finset.mem_filter, hTgt, Fintype.mem_piFinset]
      refine ⟨fun p => ?_, ?_⟩
      · rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (part_count_le _ n _ (hle f p.1) _)
      · rw [hW]
        simp only
        rw [Fintype.sum_prod_type]
        have : ∀ j : Fin k, ∑ i : Fin n, (i.val + 1) *
            ((f.1 j).2).parts.count (i.val + 1) = (f.1 j).1 := by
          intro j
          rw [Fin.sum_univ_eq_sum_range (fun i => (i + 1) * ((f.1 j).2).parts.count (i + 1)) n]
          exact part_sum_eq _ n _ (hle f j)
        simp_rw [this]
        exact f.2⟩
  have hinj : Function.Injective φ := by
    intro f g hfg
    have h1 : ∀ p : Fin k × Fin n, ((f.1 p.1).2).parts.count (p.2.val + 1)
        = ((g.1 p.1).2).parts.count (p.2.val + 1) := fun p => congrFun (congrArg Subtype.val hfg) p
    apply Subtype.ext
    funext j
    have := part_inj _ _ n (f.1 j).2 (g.1 j).2 (hle f j) (hle g j) (fun i hi => by
      have hi' : i < n := Finset.mem_range.mp hi
      exact h1 (j, ⟨i, hi'⟩))
    exact this
  have hcard : multipartition k n ≤ S.card := by
    unfold multipartition
    have := Nat.card_le_card_of_injective φ hinj
    calc _ ≤ Nat.card S := this
      _ = S.card := by simp
  have hx' : 0 ≤ x ^ n := pow_nonneg hx n
  calc (multipartition k n : ℝ) * x ^ n ≤ (S.card : ℝ) * x ^ n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hx'
    _ = ∑ m ∈ S, x ^ W m := by
        rw [Finset.sum_congr rfl (fun m hm => by rw [(Finset.mem_filter.mp hm).2] : ∀ m ∈ S,
          x ^ W m = x ^ n)]
        simp
    _ ≤ ∑ m ∈ Tgt, x ^ W m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun m _ _ => pow_nonneg hx _)
    _ = ∏ p : Fin k × Fin n, ∑ c ∈ Finset.range (n + 1), x ^ ((p.2.val + 1) * c) := by
        rw [← Finset.sum_prod_piFinset (Finset.range (n + 1))
          (fun (p : Fin k × Fin n) c => x ^ ((p.2.val + 1) * c))]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [hW]
        simp only
        rw [← Finset.prod_pow_eq_pow_sum]

lemma geom_le_exp (y : ℝ) (h0 : 0 < y) (h1 : y < 1) (n : ℕ) :
    ∑ c ∈ Finset.range (n + 1), y ^ c ≤ Real.exp (-Real.log (1 - y)) := by
  rw [Real.exp_neg, Real.exp_log (by linarith)]
  have h2 : (1 - y) * ∑ c ∈ Finset.range (n + 1), y ^ c ≤ 1 := by
    have : ∀ m : ℕ, (1 - y) * ∑ c ∈ Finset.range m, y ^ c = 1 - y ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [this]
    have : 0 ≤ y ^ (n + 1) := by positivity
    linarith
  rw [← one_div, le_div_iff₀ (by linarith)]
  linarith

lemma bound_t (k n : ℕ) (t : ℝ) (ht : 0 < t) :
    (multipartition k n : ℝ) ≤ Real.exp (n * t + k * (Real.pi ^ 2 / 6 / t)) := by
  have hb := card_bound k n (Real.exp (-t)) (Real.exp_pos _).le
  have hy : ∀ i : ℕ, 0 < Real.exp (-(((i : ℝ) + 1) * t)) ∧ Real.exp (-(((i : ℝ) + 1) * t)) < 1 := by
    intro i
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])⟩
  have h1 : ∏ p : Fin k × Fin n, ∑ c ∈ Finset.range (n + 1), Real.exp (-t) ^ ((p.2.val + 1) * c)
      ≤ ∏ p : Fin k × Fin n, Real.exp (-Real.log (1 - Real.exp (-(((p.2.val : ℝ) + 1) * t)))) := by
    refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ => ?_)
    · exact Finset.sum_nonneg (fun c _ => by positivity)
    · have e : ∀ c : ℕ, Real.exp (-t) ^ ((p.2.val + 1) * c)
          = Real.exp (-(((p.2.val : ℝ) + 1) * t)) ^ c := by
        intro c
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      simp_rw [e]
      exact geom_le_exp _ (hy p.2.val).1 (hy p.2.val).2 n
  rw [← Real.exp_sum] at h1
  have h2 : ∑ p : Fin k × Fin n, -Real.log (1 - Real.exp (-(((p.2.val : ℝ) + 1) * t)))
      = k * ∑ i ∈ Finset.range n, -Real.log (1 - Real.exp (-(((i : ℝ) + 1) * t))) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i => -Real.log (1 - Real.exp (-(((i : ℝ) + 1) * t)))) n]
  rw [h2] at h1
  have h3 := log_sum_le t ht n
  have h4 : (k : ℝ) * ∑ i ∈ Finset.range n, -Real.log (1 - Real.exp (-(((i : ℝ) + 1) * t)))
      ≤ k * (Real.pi ^ 2 / 6 / t) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
  have h5 := h1.trans (Real.exp_le_exp.mpr h4)
  have h6 : Real.exp (-t) ^ n = Real.exp (-(n * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h6] at hb
  have h7 := hb.trans h5
  have h8 : (multipartition k n : ℝ) = (multipartition k n : ℝ) * Real.exp (-(n * t)) * Real.exp (n * t) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [h8, Real.exp_add]
  calc _ ≤ Real.exp (k * (Real.pi ^ 2 / 6 / t)) * Real.exp (n * t) :=
        mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
    _ = _ := by ring

lemma card_le_one (k n : ℕ) (h : k = 0 ∨ n = 0) : (multipartition k n : ℝ) ≤ 1 := by
  have hb := card_bound k n 1 zero_le_one
  have : ∏ p : Fin k × Fin n, ∑ c ∈ Finset.range (n + 1), (1 : ℝ) ^ ((p.2.val + 1) * c) = 1 := by
    rcases h with rfl | rfl <;> simp
  rw [this] at hb
  simpa using hb

theorem OMA.solution : type_of% @OMA.S_mo_199090.main := by
  intro k n
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := card_le_one 0 n (Or.inl rfl)
    simpa using this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := card_le_one k 0 (Or.inr rfl)
    simpa using this
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set u := Real.sqrt (2 * k * n / 3) with hu
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu2 : u ^ 2 = 2 * k * n / 3 := Real.sq_sqrt (by positivity)
  have hpi := Real.pi_pos
  have ht : 0 < Real.pi * u / (2 * n) := by positivity
  refine (bound_t k n _ ht).trans (Real.exp_le_exp.mpr (le_of_eq ?_))
  field_simp
  nlinarith [hu2]
