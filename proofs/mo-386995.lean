import OMAStatements.S_mo_386995

open OMA.S_mo_386995

theorem OMA.solution : type_of% @OMA.S_mo_386995.main := by
  intro S _ hne hL hR
  obtain ⟨a⟩ := hne
  obtain ⟨e, he⟩ := (hL a).2 a
  obtain ⟨f, hf⟩ := (hR a).2 a
  have hre : ∀ x : S, x * e = x := by
    intro x
    obtain ⟨y, hy⟩ := (hR a).2 x
    simp only at hy he
    rw [← hy, mul_assoc, he]
  have hlf : ∀ x : S, f * x = x := by
    intro x
    obtain ⟨y, hy⟩ := (hL a).2 x
    simp only at hy hf
    rw [← hy, ← mul_assoc, hf]
  have hef : f = e := by
    have := hre f
    rw [hlf e] at this
    exact this.symm
  subst hef
  refine ⟨f, fun x => ⟨hlf x, hre x⟩, fun x => ?_⟩
  obtain ⟨y, hy⟩ := (hL x).2 f
  obtain ⟨z, hz⟩ := (hR x).2 f
  simp only at hy hz
  have hyz : y = z := by
    calc y = f * y := (hlf y).symm
      _ = (z * x) * y := by rw [hz]
      _ = z * (x * y) := mul_assoc _ _ _
      _ = z * f := by rw [hy]
      _ = z := hre z
  subst hyz
  exact ⟨y, hy, hz⟩
