import OMAStatements.S_arxiv_2608_21648

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_21648.main := by
  intro X _ _ _ f hf
  obtain ⟨K, hK0, hK1, hK⟩ := hf
  let K' : NNReal := ⟨K, hK0⟩
  have hK' : K' < 1 := by
    exact_mod_cast hK1
  have hLip : LipschitzWith K' f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (f x) (f y) ≤ K * dist x y
    exact hK x y
  have hContr : ContractingWith K' f := ⟨hK', hLip⟩
  obtain ⟨x, hx, _, _⟩ :=
    hContr.exists_fixedPoint (Classical.arbitrary X) (by simp)
  change f x = x at hx
  refine ⟨x, hx, ?_⟩
  intro y hy
  have hdist := hK x y
  rw [hx, hy] at hdist
  by_contra hxy
  have hpos : 0 < dist x y := dist_pos.mpr (fun h => hxy h.symm)
  have hlt : K * dist x y < dist x y := by
    simpa using mul_lt_mul_of_pos_right hK1 hpos
  exact (not_lt_of_ge hdist) hlt
