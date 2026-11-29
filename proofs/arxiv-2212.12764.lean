import OMAStatements.S_arxiv_2212_12764

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12764.main := by
  intro X _ _ _ f hf
  rcases hf with ⟨k, hk0, hk1, hdist⟩
  let K : NNReal := ⟨k, hk0⟩
  have hK : K < 1 := by
    change k < 1
    exact hk1
  have hLip : LipschitzWith K f := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    change dist (f x) (f y) ≤ k * dist x y
    exact hdist x y
  have hcontract : ContractingWith K f := ⟨hK, hLip⟩
  have unique : ∀ {x y : X}, f x = x → f y = y → x = y := by
    intro x y hx hy
    have hle : dist x y ≤ k * dist x y := by
      calc
        dist x y = dist (f x) (f y) := by rw [hx, hy]
        _ ≤ k * dist x y := hdist x y
    have hd : dist x y = 0 := by
      by_contra hne
      have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
      have hlt : k * dist x y < dist x y := by
        calc
          k * dist x y < 1 * dist x y := mul_lt_mul_of_pos_right hk1 hpos
          _ = dist x y := one_mul _
      linarith
    exact dist_eq_zero.mp hd
  obtain ⟨x, hx, _, _⟩ :=
    hcontract.exists_fixedPoint (Classical.choice (inferInstance : Nonempty X))
      (edist_ne_top _ _)
  refine ⟨x, hx, ?_, ?_⟩
  · intro y hy
    exact unique hy hx
  · intro y
    obtain ⟨z, hz, hzlim, _⟩ := hcontract.exists_fixedPoint y (edist_ne_top _ _)
    have hzx : z = x := unique hz hx
    subst z
    exact hzlim
