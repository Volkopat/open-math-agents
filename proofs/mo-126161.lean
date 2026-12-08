import OMAStatements.S_mo_126161

open OMA.S_mo_126161

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨(Finset.Icc 1 m) ×ˢ (Finset.Icc 1 n), by simp, ?_⟩
  intro z hz
  simp only [Finset.mem_product, Finset.mem_Icc] at hz
  rcases hz with ⟨⟨hx1, hxm⟩, ⟨hy1, hyn⟩⟩
  refine ⟨by omega, by omega, ?_⟩
  nlinarith [Nat.mul_le_mul_left (2 * n + 1) hxm,
    Nat.mul_le_mul_left (2 * m + 1) hyn]
