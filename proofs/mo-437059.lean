import OMAStatements.S_mo_437059

open OMA.S_mo_437059

lemma pm_sum (f : ℝ → ℝ) : ∑ s ∈ pm, f s = f 1 + f (-1) := by
  unfold pm
  rw [Finset.sum_pair]
  norm_num

lemma sumShort_eq {n : ℕ} (c : ℝ) (l : Fin n → ℝ) :
    sumShort c l = 2 * c ^ 4 * ∑ i, l i ^ 4 := by
  unfold sumShort
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pm_sum]
  ring

lemma sum_Ioi_sym {n : ℕ} (g : Fin n → Fin n → ℝ) (hg : ∀ i j, g i j = g j i) :
    2 * ∑ i, ∑ j ∈ Finset.Ioi i, g i j = ∑ i, ∑ j, g i j - ∑ i, g i i := by
  have h1 : ∑ i, ∑ j ∈ Finset.Ioi i, g i j = ∑ i, ∑ j ∈ Finset.Iio i, g i j := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Iio j)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      exact hg _ _
    · intro x y
      simp [Finset.mem_Ioi, Finset.mem_Iio]
  have h2 : ∀ i, ∑ j, g i j = ∑ j ∈ Finset.Iio i, g i j + g i i + ∑ j ∈ Finset.Ioi i, g i j := by
    intro i
    have : (Finset.univ : Finset (Fin n)) = Finset.Iio i ∪ {i} ∪ Finset.Ioi i := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton,
        Finset.mem_Ioi, true_iff]
      rcases lt_trichotomy j i with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [this, Finset.sum_union, Finset.sum_union]
    · simp
    · simp
    · rw [Finset.disjoint_left]
      intro a ha
      simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_singleton, Finset.mem_Ioi] at ha ⊢
      rcases ha with h | h
      · exact fun h' => absurd (lt_trans h h') (lt_irrefl _)
      · subst h
        exact lt_irrefl _
  have h3 : ∑ i, ∑ j, g i j = ∑ i, (∑ j ∈ Finset.Iio i, g i j + g i i + ∑ j ∈ Finset.Ioi i, g i j) :=
    Finset.sum_congr rfl fun i _ => h2 i
  rw [h3, Finset.sum_add_distrib, Finset.sum_add_distrib, ← h1]
  ring

lemma sumLong_eq {n : ℕ} (l : Fin n → ℝ) :
    sumLong l = (4 * n - 16) * ∑ i, l i ^ 4 + 12 * (∑ i, l i ^ 2) ^ 2 := by
  have h0 : sumLong l = ∑ i, ∑ j ∈ Finset.Ioi i,
      (4 * l i ^ 4 + 4 * l j ^ 4 + 24 * (l i ^ 2 * l j ^ 2)) := by
    unfold sumLong
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [pm_sum]
    ring
  have h1 := sum_Ioi_sym (fun i j => 4 * l i ^ 4 + 4 * l j ^ 4 + 24 * (l i ^ 2 * l j ^ 2))
    (fun i j => by ring)
  have h2 : ∑ i, ∑ j, (4 * l i ^ 4 + 4 * l j ^ 4 + 24 * (l i ^ 2 * l j ^ 2))
      = 8 * n * ∑ i, l i ^ 4 + 24 * (∑ i, l i ^ 2) ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sq]
    ring
  have h3 : ∑ i, (4 * l i ^ 4 + 4 * l i ^ 4 + 24 * (l i ^ 2 * l i ^ 2)) = 32 * ∑ i, l i ^ 4 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, h3] at h1
  rw [h0]
  linarith

lemma ind_sum {n : ℕ} (T : Finset (Fin n)) (k : ℕ) (hk : k ≠ 0) :
    ∑ i, (if i ∈ T then (1 : ℝ) else 0) ^ k = T.card := by
  simp [ite_pow, zero_pow hk]

lemma not_admits_aux {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) (ha : a ≠ 0) (S : (Fin n → ℝ) → ℝ)
    (hS : ∀ l, S l = a * ∑ i, l i ^ 4 + b * (∑ i, l i ^ 2) ^ 2) :
    ¬ Admits S (fun _ => True) := by
  rintro ⟨N, hN⟩
  have h0 : 0 < n := by omega
  have h1 : 1 < n := by omega
  have hne : (⟨0, h0⟩ : Fin n) ≠ ⟨1, h1⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have e1 := hN (fun i => if i ∈ ({⟨0, h0⟩} : Finset (Fin n)) then (1 : ℝ) else 0) trivial
  have e2 := hN (fun i => if i ∈ ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin n)) then (1 : ℝ) else 0)
    trivial
  rw [hS, ind_sum _ 4 (by norm_num), ind_sum _ 2 (by norm_num)] at e1 e2
  simp [Finset.card_pair hne] at e1 e2
  apply ha
  linarith

lemma sumA_eq {n : ℕ} (l : Fin n → ℝ) :
    sumA l = 2 * n * ∑ i, l i ^ 4 - 8 * (∑ i, l i) * (∑ i, l i ^ 3) + 6 * (∑ i, l i ^ 2) ^ 2 := by
  have h0 : sumA l = ∑ i, ∑ j, (l i - l j) ^ 4 := by
    unfold sumA
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_erase _ (by ring)]
  rw [h0]
  have : ∀ i j, (l i - l j) ^ 4 =
      l i ^ 4 - 4 * (l i ^ 3 * l j) + 6 * (l i ^ 2 * l j ^ 2) - 4 * (l i * l j ^ 3) + l j ^ 4 := by
    intro i j; ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sq]
  ring

lemma sumA_hyper {n : ℕ} (l : Fin n → ℝ) (h : ∑ i, l i = 0) :
    sumA l = 2 * n * ∑ i, l i ^ 4 + 6 * (∑ i, l i ^ 2) ^ 2 := by
  rw [sumA_eq, h]
  ring

lemma two_ind {n : ℕ} (T U : Finset (Fin n)) (hd : Disjoint T U) (hc : T.card = U.card) :
    ∑ i, ((if i ∈ T then (1 : ℝ) else 0) - (if i ∈ U then 1 else 0)) = 0 ∧
    ∑ i, ((if i ∈ T then (1 : ℝ) else 0) - (if i ∈ U then 1 else 0)) ^ 2 = 2 * (T.card : ℝ) ∧
    ∑ i, ((if i ∈ T then (1 : ℝ) else 0) - (if i ∈ U then 1 else 0)) ^ 4 = 2 * (T.card : ℝ) := by
  have p2 : ∀ i, ((if i ∈ T then (1 : ℝ) else 0) - (if i ∈ U then 1 else 0)) ^ 2
      = (if i ∈ T then (1 : ℝ) else 0) + (if i ∈ U then 1 else 0) := by
    intro i
    by_cases hT : i ∈ T
    · have hU : i ∉ U := Finset.disjoint_left.mp hd hT
      simp [hT, hU]
    · by_cases hU : i ∈ U <;> simp [hT, hU]
  have p4 : ∀ i, ((if i ∈ T then (1 : ℝ) else 0) - (if i ∈ U then 1 else 0)) ^ 4
      = (if i ∈ T then (1 : ℝ) else 0) + (if i ∈ U then 1 else 0) := by
    intro i
    by_cases hT : i ∈ T
    · have hU : i ∉ U := Finset.disjoint_left.mp hd hT
      simp [hT, hU]
    · by_cases hU : i ∈ U <;> norm_num [hT, hU]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib]
    simp [hc]
  · simp only [p2, Finset.sum_add_distrib]
    simp [hc]
    ring
  · simp only [p4, Finset.sum_add_distrib]
    simp [hc]
    ring

lemma A_fail (m : ℕ) : ¬ Admits (sumA : (Fin (m + 3 + 1) → ℝ) → ℝ) (fun l => ∑ i, l i = 0) := by
  rintro ⟨N, hN⟩
  have d1 : Disjoint ({⟨0, by omega⟩} : Finset (Fin (m + 3 + 1))) {⟨1, by omega⟩} := by
    rw [Finset.disjoint_singleton]
    intro h
    have := congrArg Fin.val h
    simp at this
  have d2 : Disjoint ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3 + 1)))
      {⟨2, by omega⟩, ⟨3, by omega⟩} := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx hx'
    omega
  obtain ⟨a1, a2, a3⟩ := two_ind _ _ d1 (by simp)
  have c2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (m + 3 + 1))).card = 2 := by
    rw [Finset.card_pair]
    intro h
    have := congrArg Fin.val h
    simp at this
  have c2' : ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (m + 3 + 1))).card = 2 := by
    rw [Finset.card_pair]
    intro h
    have := congrArg Fin.val h
    simp at this
  obtain ⟨b1, b2, b3⟩ := two_ind _ _ d2 (by rw [c2, c2'])
  have e1 := hN _ a1
  have e2 := hN _ b1
  rw [sumA_hyper _ a1, a2, a3] at e1
  rw [sumA_hyper _ b1, b2, b3, c2] at e2
  simp only [Finset.card_singleton] at e1
  push_cast at e1 e2
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_437059.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    constructor
    · intro h
      by_contra hlt
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      exact A_fail m h
    · intro hle
      interval_cases n
      · refine ⟨8, fun l h => ?_⟩
        rw [sumA_hyper _ h]
        simp [Fin.sum_univ_succ] at h ⊢
        have : l 1 = - l 0 := by linarith
        rw [this]
        ring
      · refine ⟨9, fun l h => ?_⟩
        rw [sumA_hyper _ h]
        simp [Fin.sum_univ_succ] at h ⊢
        have : l 2 = - l 0 - l 1 := by linarith
        rw [this]
        ring
  · intro n hn
    refine not_admits_aux hn (4 * n - 14) 12 ?_ _ (fun l => ?_)
    · intro h
      have : (4 * n : ℝ) = 14 := by linarith
      have : 4 * n = 14 := by exact_mod_cast this
      omega
    · rw [sumLong_eq, sumShort_eq]
      ring
  · intro n hn
    refine not_admits_aux hn (4 * n + 16) 12 ?_ _ (fun l => ?_)
    · positivity
    · rw [sumLong_eq, sumShort_eq]
      ring
  · intro n hn
    constructor
    · intro h
      by_contra hne
      refine not_admits_aux (by omega) (4 * n - 16) 12 ?_ _ (fun l => sumLong_eq l) h
      intro h0
      have : (4 * n : ℝ) = 16 := by linarith
      have : 4 * n = 16 := by exact_mod_cast this
      omega
    · intro h
      subst h
      exact ⟨12, fun l _ => by rw [sumLong_eq]; push_cast; ring⟩
  · refine ⟨90, fun l h => ?_⟩
    have h2 : l 2 = - l 0 - l 1 := by
      have h' : ∑ i, l i = 0 := h
      rw [Fin.sum_univ_three] at h'
      linarith
    unfold sumG2
    simp only [pm_sum]
    rw [Fin.sum_univ_three, h2]
    ring
  · refine ⟨15, fun l _ => ?_⟩
    unfold sumF4
    rw [sumLong_eq, sumShort_eq]
    simp only [pm_sum, Fin.sum_univ_four]
    push_cast
    ring
