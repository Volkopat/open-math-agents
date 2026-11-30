import OMAStatements.S_mo_485479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_485479.main := by
  intro V _ _ G _ p δp hG hedge hp
  let C : ℝ × ℝ → ℝ × ℝ → ℝ := OMA.S_mo_485479.cross
  let N : ℝ × ℝ → ℝ := OMA.S_mo_485479.normSq
  let K : ℝ × ℝ → ℝ × ℝ := OMA.S_mo_485479.J
  let R : V → V → ℝ := OMA.S_mo_485479.rot p δp
  have N_ne : ∀ {e : ℝ × ℝ}, e ≠ 0 → N e ≠ 0 := by
    intro e he hzero
    apply he
    have hsum : e.1 ^ 2 + e.2 ^ 2 = 0 := by
      exact hzero
    have hx2 : e.1 ^ 2 = 0 := by
      nlinarith [sq_nonneg e.1, sq_nonneg e.2]
    have hy2 : e.2 ^ 2 = 0 := by
      nlinarith [sq_nonneg e.1, sq_nonneg e.2]
    apply Prod.ext
    · simpa using sq_eq_zero_iff.mp hx2
    · simpa using sq_eq_zero_iff.mp hy2
  have pair_decomp : ∀ (e d : ℝ × ℝ) (ω : ℝ), N e ≠ 0 →
      C e d = ω * N e →
      d = ((d.1 * e.1 + d.2 * e.2) / N e) • e + ω • K e := by
    intro e d ω hn hc
    apply Prod.ext
    · change d.1 =
        (d.1 * e.1 + d.2 * e.2) / (e.1 ^ 2 + e.2 ^ 2) * e.1 + ω * (-e.2)
      simp only [C, N, OMA.S_mo_485479.cross, OMA.S_mo_485479.normSq] at hc hn
      field_simp [hn]
      linear_combination -e.2 * hc
    · change d.2 =
        (d.1 * e.1 + d.2 * e.2) / (e.1 ^ 2 + e.2 ^ 2) * e.2 + ω * e.1
      simp only [C, N, OMA.S_mo_485479.cross, OMA.S_mo_485479.normSq] at hc hn
      field_simp [hn]
      linear_combination e.1 * hc
  have C_decomp : ∀ (e : ℝ × ℝ) (a ω : ℝ),
      C e (a • e + ω • K e) = ω * N e := by
    intro e a ω
    simp [C, N, K, OMA.S_mo_485479.cross, OMA.S_mo_485479.J,
      OMA.S_mo_485479.normSq] <;> ring
  have edge_N_ne : ∀ {v u : V}, G.Adj v u → N (p u - p v) ≠ 0 := by
    intro v u huv
    apply N_ne
    exact sub_ne_zero.mpr (hp v u huv).symm
  constructor
  · intro hstar
    change ∀ v u w, G.Adj v u → G.Adj v w → R v u = R v w at hstar
    have R_symm : ∀ v u : V, R v u = R u v := by
      intro v u
      simp only [R, OMA.S_mo_485479.rot]
      rw [show p v - p u = -(p u - p v) by abel,
        show δp v - δp u = -(δp u - δp v) by abel]
      simp [OMA.S_mo_485479.cross, OMA.S_mo_485479.normSq] <;> ring
    have walk_rot : ∀ {x y : V}, G.Walk x y →
        ∀ {u z : V}, G.Adj x u → G.Adj y z → R x u = R y z := by
      intro x y w
      induction w with
      | nil =>
          intro u z hxu hyz
          exact hstar _ _ _ hxu hyz
      | @cons a b c hab _w ih =>
          intro u z hau hcz
          calc
            R a u = R a b := hstar a u b hau hab
            _ = R b a := R_symm a b
            _ = R c z := ih hab.symm hcz
    obtain ⟨a, b, hab⟩ := hedge
    refine ⟨R a b, fun v u =>
      ((δp u - δp v).1 * (p u - p v).1 +
        (δp u - δp v).2 * (p u - p v).2) / N (p u - p v), ?_⟩
    intro v u huv
    apply pair_decomp
    · exact edge_N_ne huv
    · have hr : R v u = R a b :=
        walk_rot (hG.preconnected v a).some huv hab
      have hr' : C (p u - p v) (δp u - δp v) / N (p u - p v) = R a b := hr
      exact (div_eq_iff (edge_N_ne huv)).mp hr'
  · rintro ⟨ω, α, hα⟩
    change ∀ v u w, G.Adj v u → G.Adj v w → R v u = R v w
    have edge_rot : ∀ {v u : V}, G.Adj v u → R v u = ω := by
      intro v u huv
      change C (p u - p v) (δp u - δp v) / N (p u - p v) = ω
      rw [hα v u huv, C_decomp]
      field_simp [edge_N_ne huv]
    intro v u w hvu hvw
    rw [edge_rot hvu, edge_rot hvw]
