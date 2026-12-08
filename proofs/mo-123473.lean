import OMAStatements.S_mo_123473

open OMA.S_mo_123473

lemma real_const {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0) (hrow : ∀ i, ∑ j, L i j = 0)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ L a b ≠ 0) i j)
    (u : Fin n → ℝ) (h : ∀ i, ∑ j, L i j * u j = 0) : ∀ i j, u i = u j := by
  intro i j
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ u ⟨i, Finset.mem_univ i⟩
  have step : ∀ a b, (a ≠ b ∧ L a b ≠ 0) → u a = u m → u b = u m := by
    intro a b ⟨hab, hL⟩ ha
    have hs : ∑ k, L a k * (u k - u a) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, h, ← Finset.sum_mul, hrow]
      ring
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ L a k * (u k - u a) := by
      intro k _
      by_cases hk : a = k
      · subst hk; simp
      · apply mul_nonneg_of_nonpos_of_nonpos (hoff a k hk)
        have := hm k (Finset.mem_univ k)
        linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs b (Finset.mem_univ b)
    rcases mul_eq_zero.1 hz with h1 | h1
    · exact absurd h1 hL
    · linarith
  have hall : ∀ k, u k = u m := by
    intro k
    induction hconn m k with
    | refl => rfl
    | tail _ hbc ih => exact step _ _ hbc ih
  rw [hall i, hall j]

lemma entry {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (i j : Fin n) :
    ((Matrix.diagonal d * L).map (algebraMap ℝ ℂ)) i j = ((d i * L i j : ℝ) : ℂ) := by
  simp [Matrix.diagonal_mul]

lemma kernel_part {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0) (hrow : ∀ i, ∑ j, L i j = 0)
    (hconn : ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ L a b ≠ 0) i j)
    (hd : ∀ i, 0 < d i) (v : Fin n → ℂ)
    (hv : ((Matrix.diagonal d * L).map (algebraMap ℝ ℂ)).mulVec v = 0) :
    ∃ c : ℂ, ∀ i, v i = c := by
  have h1 : ∀ i, ∑ j, (L i j : ℂ) * v j = 0 := by
    intro i
    have := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, entry, Pi.zero_apply] at this
    have h2 : ((d i : ℝ) : ℂ) * ∑ j, (L i j : ℂ) * v j = 0 := by
      rw [Finset.mul_sum, ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd (Complex.ofReal_eq_zero.1 h3) (hd i).ne'
    · exact h3
  have hre : ∀ i, ∑ j, L i j * (v j).re = 0 := by
    intro i
    have := congrArg Complex.re (h1 i)
    simpa [Complex.re_sum] using this
  have him : ∀ i, ∑ j, L i j * (v j).im = 0 := by
    intro i
    have := congrArg Complex.im (h1 i)
    simpa [Complex.im_sum] using this
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i0⟩ := hn
    refine ⟨v i0, fun i => ?_⟩
    apply Complex.ext
    · exact real_const L hoff hrow hconn _ hre i i0
    · exact real_const L hoff hrow hconn _ him i i0
  · exact ⟨0, fun i => absurd ⟨i⟩ hn⟩

lemma gersh_part {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hoff : ∀ i j, i ≠ j → L i j ≤ 0) (hrow : ∀ i, ∑ j, L i j = 0)
    (hd : ∀ i, 0 < d i) (μ : ℂ) (v : Fin n → ℂ) (hv0 : v ≠ 0)
    (hv : ((Matrix.diagonal d * L).map (algebraMap ℝ ℂ)).mulVec v = μ • v) :
    (μ = 0 ∨ 0 < μ.re) ∧ ∃ k, ‖μ - (↑(d k * L k k) : ℂ)‖ ≤ d k * L k k := by
  have hev : Module.End.HasEigenvalue
      (Matrix.toLin' ((Matrix.diagonal d * L).map (algebraMap ℝ ℂ))) μ := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨?_, hv0⟩
    rw [Module.End.mem_eigenspace_iff]
    simpa using hv
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hev
  have hsum : ∑ j ∈ Finset.univ.erase k,
      ‖((Matrix.diagonal d * L).map (algebraMap ℝ ℂ)) k j‖ = d k * L k k := by
    have h1 : ∀ j ∈ Finset.univ.erase k,
        ‖((Matrix.diagonal d * L).map (algebraMap ℝ ℂ)) k j‖ = d k * (- L k j) := by
      intro j hj
      rw [entry, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hd k).le
          (hoff k j (Finset.ne_of_mem_erase hj).symm))]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_neg_distrib]
    have := Finset.sum_erase_eq_sub (f := fun j => L k j) (Finset.mem_univ k)
    simp only [hrow k] at this
    rw [this]
    ring
  rw [hsum, entry] at hk
  have hk' : ‖μ - (↑(d k * L k k) : ℂ)‖ ≤ d k * L k k := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hk
  refine ⟨?_, k, hk'⟩
  set c : ℝ := d k * L k k with hc
  have hc0 : 0 ≤ c := le_trans (norm_nonneg _) hk'
  have hsq : ‖μ - (c : ℂ)‖ ^ 2 ≤ c ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hk' 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im] at hsq
  by_cases hre : 0 < μ.re
  · exact Or.inr hre
  · left
    have hre0 : μ.re ≤ 0 := not_lt.1 hre
    have h1 : μ.re * μ.re + μ.im * μ.im ≤ 2 * c * μ.re := by nlinarith
    have h2 : μ.re = 0 := by nlinarith [mul_self_nonneg μ.re, mul_self_nonneg μ.im, mul_nonneg hc0 (neg_nonneg.2 hre0)]
    have h3 : μ.im = 0 := by
      rw [h2] at h1
      nlinarith [mul_self_nonneg μ.im]
    exact Complex.ext h2 h3

theorem OMA.solution : type_of% @OMA.S_mo_123473.main := by
  intro n L d hoff hrow hconn hd
  exact ⟨fun μ v hv0 hv => gersh_part L d hoff hrow hd μ v hv0 hv,
    fun v hv => kernel_part L d hoff hrow hconn hd v hv⟩
