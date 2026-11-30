import OMAStatements.S_mo_346395
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_346395.main := by
  classical
  intro k A _ _ _ _ 𝒜 _ B m p h0 hAm htop hassoc hnondeg hp _hleft hright
  have hInt : DirectSum.IsInternal 𝒜 := DirectSum.Decomposition.isInternal 𝒜
  have hiSup : (⨆ i : ℕ, 𝒜 i) = ⊤ := hInt.submodule_iSup_eq_top
  have hex : ∃ P : A, P ∈ 𝒜 m ∧ P ≠ 0 := by
    by_contra h
    apply hAm
    rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    exact h ⟨x, hx, hx0⟩
  obtain ⟨P, hPmem, hP0⟩ := hex
  have hone : (1 : A) ∈ 𝒜 0 := by
    rw [h0]
    exact Submodule.subset_span (by simp)
  have hP_hom : ∀ d : ℕ, 0 < d → ∀ n : A, n ∈ 𝒜 d → P * n = 0 := by
    intro d hd n hn
    have hmem : P * n ∈ 𝒜 (m + d) := SetLike.mul_mem_graded hPmem hn
    have hdeg : m < m + d := by omega
    rw [htop (m + d) hdeg] at hmem
    simpa using hmem
  have hp_hom : ∀ d : ℕ, 0 < d → ∀ n : A, n ∈ 𝒜 d → p * n = 0 := by
    intro d hd n hn
    obtain ⟨c, hc⟩ := hright n
    have hnpow : ∀ r : ℕ, n ^ r ∈ 𝒜 (r * d) := by
      intro r
      induction r with
      | zero =>
          simp [hone]
      | succ r ih =>
          rw [pow_succ, Nat.succ_mul]
          exact SetLike.mul_mem_graded ih hn
    have hdeg : m < (m + 1) * d := by
      have hd1 : 1 ≤ d := Nat.succ_le_of_lt hd
      have hle : m + 1 ≤ (m + 1) * d := by
        calc
          m + 1 = (m + 1) * 1 := by rw [Nat.mul_one]
          _ ≤ (m + 1) * d := Nat.mul_le_mul_left (m + 1) hd1
      exact lt_of_lt_of_le (Nat.lt_succ_self m) hle
    have hmem := hnpow (m + 1)
    rw [htop ((m + 1) * d) hdeg] at hmem
    have hnzero : n ^ (m + 1) = 0 := by
      simpa using hmem
    have hpid : ∀ r : ℕ, p * n ^ r = c ^ r • p := by
      intro r
      induction r with
      | zero =>
          simp
      | succ r ih =>
          calc
            p * n ^ (r + 1) = (p * n ^ r) * n := by
              rw [pow_succ, mul_assoc]
            _ = (c ^ r • p) * n := by rw [ih]
            _ = c ^ r • (p * n) := by rw [smul_mul_assoc]
            _ = c ^ r • (c • p) := by rw [hc]
            _ = c ^ (r + 1) • p := by simp [pow_succ, smul_smul]
    have hsc : c ^ (m + 1) • p = 0 := by
      calc
        c ^ (m + 1) • p = p * n ^ (m + 1) := (hpid (m + 1)).symm
        _ = 0 := by rw [hnzero, mul_zero]
    have hcpow : c ^ (m + 1) = 0 := by
      rcases smul_eq_zero.mp hsc with h | h
      · exact h
      · exact (hp h).elim
    have hc0 : c = 0 := by
      have hpos : m + 1 ≠ 0 := Nat.succ_ne_zero m
      exact (pow_eq_zero_iff hpos).mp hcpow
    calc
      p * n = c • p := hc
      _ = 0 := by simp [hc0]
  have hPB : ∀ d : ℕ, 0 < d → ∀ n : A, n ∈ 𝒜 d → B P n = 0 := by
    intro d hd n hn
    calc
      B P n = B (1 * P) n := by simp
      _ = B 1 (P * n) := hassoc 1 P n
      _ = 0 := by
        rw [hP_hom d hd n hn]
        simp
  have hpB : ∀ d : ℕ, 0 < d → ∀ n : A, n ∈ 𝒜 d → B p n = 0 := by
    intro d hd n hn
    calc
      B p n = B (1 * p) n := by simp
      _ = B 1 (p * n) := hassoc 1 p n
      _ = 0 := by
        rw [hp_hom d hd n hn]
        simp
  have vanish : ∀ x : A,
      (∀ d : ℕ, 0 < d → ∀ n : A, n ∈ 𝒜 d → B x n = 0) →
      B x 1 = 0 → ∀ y : A, B x y = 0 := by
    intro x hx hx1 y
    have hLker : (⊤ : Submodule k A) ≤ LinearMap.ker (B x) := by
      rw [← hiSup]
      apply iSup_le
      intro d
      intro n hn
      by_cases hd : d = 0
      · subst d
        have hnspan : n ∈ Submodule.span k {(1 : A)} := by
          rw [← h0]
          exact hn
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hnspan
        rw [← hc]
        simp [hx1]
      · have hpos : 0 < d := Nat.pos_of_ne_zero hd
        exact hx d hpos n hn
    have hy : y ∈ LinearMap.ker (B x) := hLker (Submodule.mem_top)
    exact LinearMap.mem_ker.mp hy
  have hBP1 : B P 1 ≠ 0 := by
    intro hzero
    have hPzero : P = 0 := hnondeg P (vanish P hPB hzero)
    exact hP0 hPzero
  let c : k := B p 1 / B P 1
  have hc : c * B P 1 = B p 1 := by
    dsimp [c]
    exact div_mul_cancel₀ (B p 1) hBP1
  have hq1 : B (p - c • P) 1 = 0 := by
    have h : B (p - c • P) 1 = B p 1 - c * B P 1 := by
      simp
    rw [h, hc, sub_self]
  have hqhom : ∀ d : ℕ, 0 < d → ∀ n : A, n ∈ 𝒜 d →
      B (p - c • P) n = 0 := by
    intro d hd n hn
    have hpp : B p n = 0 := hpB d hd n hn
    have hPn : B P n = 0 := hPB d hd n hn
    have h : B (p - c • P) n = B p n - c * B P n := by
      simp
    rw [h, hpp, hPn]
    simp
  have hq0 : p - c • P = 0 := hnondeg (p - c • P) (vanish (p - c • P) hqhom hq1)
  have hpeq : p = c • P := sub_eq_zero.mp hq0
  rw [hpeq]
  exact (𝒜 m).smul_mem c hPmem
