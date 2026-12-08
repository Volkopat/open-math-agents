import OMAStatements.S_mo_368095

open OMA.S_mo_368095 Filter Topology

lemma orth_aux {B : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ B) (k : ℕ) :
    ∑ j : Fin B, ζ ^ ((j : ℕ) * k) = if B ∣ k then (B : ℂ) else 0 := by
  have h1 : ∑ j : Fin B, ζ ^ ((j : ℕ) * k) = ∑ j ∈ Finset.range B, (ζ ^ k) ^ j := by
    rw [Finset.sum_range (fun j => (ζ ^ k) ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_mul, mul_comm]
  rw [h1]
  split_ifs with h
  · have : ζ ^ k = 1 := (hζ.pow_eq_one_iff_dvd k).2 h
    simp [this]
  · have hne : ζ ^ k ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd k).1 h')
    rw [geom_sum_eq hne]
    have : (ζ ^ k) ^ B = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    simp [this]

lemma expand_aux {K B : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ B) (p : Fin K → ℝ) (m : ℕ) :
    ∑ j : Fin K → Fin B, (∑ i, (p i : ℂ) * ζ ^ ((j i : ℕ))) ^ (B * m) =
      (B : ℂ) ^ K * ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (B * m),
        if ∀ i, B ∣ k i then (Nat.multinomial Finset.univ k : ℂ) * ∏ i, (p i : ℂ) ^ (k i) else 0 := by
  have e1 : ∀ j : Fin K → Fin B, (∑ i, (p i : ℂ) * ζ ^ ((j i : ℕ))) ^ (B * m) =
      ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (B * m),
        (Nat.multinomial Finset.univ k : ℂ) * ∏ i, ((p i : ℂ) * ζ ^ ((j i : ℕ))) ^ (k i) :=
    fun j => Finset.sum_pow_eq_sum_piAntidiag _ _ _
  rw [Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e2 : ∀ j : Fin K → Fin B, (Nat.multinomial Finset.univ k : ℂ) *
      ∏ i, ((p i : ℂ) * ζ ^ ((j i : ℕ))) ^ (k i) =
      (Nat.multinomial Finset.univ k : ℂ) * (∏ i, (p i : ℂ) ^ (k i)) *
        ∏ i, ζ ^ ((j i : ℕ) * k i) := by
    intro j
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul]
    ring
  rw [Finset.sum_congr rfl (fun j _ => e2 j), ← Finset.mul_sum]
  have e3 : ∑ j : Fin K → Fin B, ∏ i, ζ ^ ((j i : ℕ) * k i) =
      ∏ i, ∑ a : Fin B, ζ ^ ((a : ℕ) * k i) := by
    rw [Finset.prod_univ_sum]
    simp
  rw [e3]
  simp_rw [orth_aux hζ]
  rw [Fintype.prod_ite_zero]
  split_ifs <;> simp [mul_comm]

lemma bij_aux {K : ℕ} {B : ℕ} (hB : 0 < B) (p : Fin K → ℝ) (m : ℕ) :
    ∑ x ∈ Finset.Nat.antidiagonalTuple K m,
      (Nat.multinomial Finset.univ (fun i => B * x i) : ℂ) * ∏ i, (p i : ℂ) ^ (B * x i) =
    ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (B * m),
      if ∀ i, B ∣ k i then (Nat.multinomial Finset.univ k : ℂ) * ∏ i, (p i : ℂ) ^ (k i) else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => fun i => B * x i) (fun k => fun i => k i / B) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.Nat.mem_antidiagonalTuple] at hx
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true]
    refine ⟨?_, fun i => dvd_mul_right _ _⟩
    rw [← Finset.mul_sum, hx]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true,
      and_true] at hk
    rw [Finset.Nat.mem_antidiagonalTuple]
    have h2 : B * ∑ i, k i / B = B * m := by
      rw [Finset.mul_sum, ← hk.1]
      exact Finset.sum_congr rfl fun i _ => Nat.mul_div_cancel' (hk.2 i)
    exact Nat.eq_of_mul_eq_mul_left hB h2
  · intro x _
    funext i
    exact Nat.mul_div_cancel_left _ hB
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.mem_univ, implies_true,
      and_true] at hk
    funext i
    exact Nat.mul_div_cancel' (hk.2 i)
  · intro x _
    rfl

lemma part1' {K B : ℕ} (hB : 0 < B) {ζ : ℂ} (hζd : ζ = Complex.exp (2 * Real.pi * Complex.I / B))
    (p : Fin K → ℝ) (m : ℕ) :
    ((S K B m p : ℝ) : ℂ) =
      ((B : ℂ) ^ K)⁻¹ * ∑ j : Fin K → Fin B, (∑ i, (p i : ℂ) * ζ ^ ((j i : ℕ))) ^ (B * m) := by
  have hζ : IsPrimitiveRoot ζ B := by
    rw [hζd]
    exact Complex.isPrimitiveRoot_exp B hB.ne'
  rw [expand_aux hζ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hB.ne')),
    one_mul, ← bij_aux hB]
  unfold S
  push_cast
  rfl

lemma part1 {K B : ℕ} (hB : 0 < B) (p : Fin K → ℝ) (m : ℕ) :
    ((S K B m p : ℝ) : ℂ) =
      ((B : ℂ) ^ K)⁻¹ * ∑ j : Fin K → Fin B,
        (∑ i, (p i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j i : ℕ) : ℂ) / B)) ^ (B * m) := by
  have e : ∀ j : Fin K → Fin B,
      (∑ i, (p i : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((j i : ℕ) : ℂ) / B)) =
      ∑ i, (p i : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / B)) ^ ((j i : ℕ)) := by
    intro j
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 2
    ring
  simp_rw [e]
  exact part1' hB rfl p m

lemma norm_lt_aux {K B : ℕ} (hB : 0 < B) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ B) (p : Fin K → ℝ)
    (hp0 : ∀ i, 0 < p i) (hs : ∑ i, p i = 1) (j : Fin K → Fin B) (i i' : Fin K)
    (h : j i ≠ j i') : ‖∑ i, (p i : ℂ) * ζ ^ ((j i : ℕ))‖ < 1 := by
  have := norm_sum_lt_of_strictConvexSpace (t := Finset.univ) (w := p) (r := 1)
    (z := fun i => ζ ^ ((j i : ℕ))) (fun i _ => (hp0 i).le) hs (Finset.mem_univ i)
    (Finset.mem_univ i') ?_ (hp0 i).ne' (hp0 i').ne' ?_
  · simpa [Complex.real_smul] using this
  · intro heq
    exact h (Fin.ext (hζ.pow_inj (j i).2 (j i').2 heq))
  · intro i _
    rw [norm_pow, hζ.norm'_eq_one hB.ne', one_pow]

lemma const_aux {K B : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ B) (p : Fin K → ℝ)
    (hs : ∑ i, p i = 1) (j : Fin K → Fin B) (c : Fin B) (hj : ∀ i, j i = c) (m : ℕ) :
    (∑ i, (p i : ℂ) * ζ ^ ((j i : ℕ))) ^ (B * m) = 1 := by
  have h1 : ∑ i, (p i : ℂ) * ζ ^ ((j i : ℕ)) = ζ ^ (c : ℕ) := by
    simp_rw [hj]
    rw [← Finset.sum_mul]
    have : ∑ i, (p i : ℂ) = 1 := by exact_mod_cast hs
    rw [this, one_mul]
  rw [h1, ← pow_mul, show (c : ℕ) * (B * m) = B * ((c : ℕ) * m) by ring, pow_mul,
    hζ.pow_eq_one, one_pow]

lemma part2 {K B : ℕ} (hB : 0 < B) (p : Fin K → ℝ) (hs : ∑ i, p i = 1) (hp0 : ∀ i, 0 < p i) :
    Tendsto (fun m : ℕ => (B : ℝ) ^ (K - 1) * S K B m p) atTop (𝓝 1) := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h
      simp at hs
    · exact h
  obtain ⟨ζ, hζd⟩ : ∃ ζ : ℂ, ζ = Complex.exp (2 * Real.pi * Complex.I / B) := ⟨_, rfl⟩
  have hζ : IsPrimitiveRoot ζ B := by
    rw [hζd]
    exact Complex.isPrimitiveRoot_exp B hB.ne'
  have hlim : Tendsto (fun m : ℕ => ∑ j : Fin K → Fin B,
      (∑ i, (p i : ℂ) * ζ ^ ((j i : ℕ))) ^ (B * m)) atTop (𝓝 (B : ℂ)) := by
    have hterm : ∀ j : Fin K → Fin B, Tendsto
        (fun m : ℕ => (∑ i, (p i : ℂ) * ζ ^ ((j i : ℕ))) ^ (B * m)) atTop
        (𝓝 (if ∀ i, j i = j ⟨0, hK⟩ then (1 : ℂ) else 0)) := by
      intro j
      split_ifs with h
      · simp_rw [const_aux hζ p hs j (j ⟨0, hK⟩) h]
        exact tendsto_const_nhds
      · push Not at h
        obtain ⟨i, hi⟩ := h
        have hlt := norm_lt_aux hB hζ p hp0 hs j i ⟨0, hK⟩ hi
        have h2 : ‖(∑ i, (p i : ℂ) * ζ ^ ((j i : ℕ))) ^ B‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg _) hlt hB.ne'
        have := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2
        simpa [pow_mul] using this
    have hsum := tendsto_finsetSum Finset.univ (fun j _ => hterm j)
    have hcard : (Finset.univ.filter (fun j : Fin K → Fin B => ∀ i, j i = j ⟨0, hK⟩)).card = B := by
      have himg : Finset.univ.filter (fun j : Fin K → Fin B => ∀ i, j i = j ⟨0, hK⟩) =
          Finset.univ.image (fun c : Fin B => fun _ : Fin K => c) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h
          exact ⟨j ⟨0, hK⟩, funext fun i => (h i).symm⟩
        · rintro ⟨c, rfl⟩ i
          rfl
      rw [himg, Finset.card_image_of_injective _ (fun a b h => congrFun h ⟨0, hK⟩),
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_boole, hcard] at hsum
    exact hsum
  have h3 : Tendsto (fun m : ℕ => (((B : ℝ) ^ (K - 1) * S K B m p : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h4 := hlim.const_mul ((B : ℂ) ^ (K - 1) * ((B : ℂ) ^ K)⁻¹)
    have hB0 : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    have e : (B : ℂ) ^ (K - 1) * ((B : ℂ) ^ K)⁻¹ * B = 1 := by
      obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      field_simp
      ring
    rw [e] at h4
    refine h4.congr fun m => ?_
    rw [Complex.ofReal_mul, part1' hB hζd p m]
    push_cast
    ring
  have h5 := (Complex.continuous_re.tendsto 1).comp h3
  rw [Complex.one_re] at h5
  refine h5.congr fun m => ?_
  exact Complex.ofReal_re _

theorem OMA.solution : type_of% @OMA.S_mo_368095.main := by
  intro K B p hB _ hs
  exact ⟨fun m => part1 hB p m, fun hp0 => part2 hB p hs hp0⟩
