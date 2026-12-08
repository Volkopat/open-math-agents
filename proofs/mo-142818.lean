import OMAStatements.S_mo_142818

open OMA.S_mo_142818

theorem OMA.solution : type_of% @OMA.S_mo_142818.main := by
  refine ⟨5, 6, by norm_num, by norm_num, ?_⟩
  intro x hx
  rcases hx with ⟨hxlo, hxhi⟩
  have hxpos : 0 < x := by linarith
  have hxsq : 0 < x ^ 2 := by
    nlinarith [mul_pos hxpos hxpos]
  have h₁ : x ^ 3 < 6 * x ^ 2 := by
    have h := mul_pos hxsq (sub_pos.mpr hxhi)
    nlinarith
  have h₂ : 6 * x ^ 2 - 112 * x + 400 < 0 := by
    have h := mul_pos (sub_pos.mpr hxlo) (sub_pos.mpr hxhi)
    nlinarith
  have hneg : x ^ 3 - 112 * x + 400 < 0 := by
    linarith
  rintro ⟨s, hs, hseq⟩
  have hsq : 0 ≤ s ^ 2 := by
    nlinarith [mul_nonneg hs hs]
  linarith
