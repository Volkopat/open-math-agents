import OMAStatements.S_mo_35005

open OMA.S_mo_35005

theorem OMA.solution : type_of% @OMA.S_mo_35005.main := by
  intro n x α β c F y hF hy₂ hy₁ hy
  have aux : ∀ m : ℕ, ∀ y : ℕ → ℝ,
      (∀ k : ℕ, 1 ≤ k → k ≤ m →
        y k = α k * y (k + 1) + β (k + 1) * y (k + 2) + c k) →
      ∑ k ∈ Finset.range (m + 1), c k * F k x =
        y 1 * F 1 x + (β 1 * y 2 + c 0) * F 0 x -
          y (m + 1) * F (m + 1) x - β (m + 1) * y (m + 2) * F m x := by
    intro m
    induction m with
    | zero =>
        intro y _
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
        ring
    | succ m ih =>
        intro y hy
        have hy' : ∀ k : ℕ, 1 ≤ k → k ≤ m →
            y k = α k * y (k + 1) + β (k + 1) * y (k + 2) + c k := by
          intro k hk hkm
          exact hy k hk (by omega)
        have hlast : y (m + 1) =
            α (m + 1) * y (m + 2) + β (m + 2) * y (m + 3) + c (m + 1) := by
          exact hy (m + 1) (by omega) (by omega)
        have hF' : F (m + 2) x =
            α (m + 1) * F (m + 1) x + β (m + 1) * F m x := by
          exact hF (m + 1) (by omega)
        rw [Finset.sum_range_succ, ih y hy', hlast, hF']
        ring
  have h := aux n y hy
  simpa [hy₁, hy₂] using h
