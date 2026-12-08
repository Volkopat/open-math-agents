import OMAStatements.S_mo_184499

open OMA.S_mo_184499

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_184499.main) := by
  intro h
  let ρ : Representation ℝ ℂˣ ℂ :=
    { toFun := fun u : ℂˣ => Algebra.lmul ℝ ℂ (u : ℂ)
      map_one' := by
        ext z
        simp
      map_mul' := by
        intro u v
        ext z
        simp [mul_assoc] }
  have hρ (u : ℂˣ) (z : ℂ) : ρ u z = (u : ℂ) * z := by
    simp [ρ]
  let P : Submodule ℝ (ℂ →ₗ[ℝ] ℂ) :=
    LinearMap.range (Algebra.lmul ℝ ℂ).toLinearMap
  have hirr : IsIrred ρ := by
    constructor
    · infer_instance
    · intro W hW
      by_cases hbot : W = ⊥
      · exact Or.inl hbot
      · right
        obtain ⟨w, hwW, hw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        rw [eq_top_iff]
        intro z _
        by_cases hz : z = 0
        · rw [hz]
          exact W.zero_mem
        · let u : ℂˣ := Units.mk0 (z / w) (div_ne_zero hz hw)
          have hmem : ρ u w ∈ W := hW u w hwW
          have hzw : z / w * w = z := div_mul_cancel₀ z hw
          have hact : ρ u w = z := by
            rw [hρ]
            simpa [u] using hzw
          rw [hact] at hmem
          exact hmem
  have hP : ∀ g : ℂˣ, ∀ f ∈ P, ρ g ∘ₗ f ∈ P := by
    intro g f hf
    rcases hf with ⟨a, rfl⟩
    refine ⟨(g : ℂ) * a, ?_⟩
    ext z
    simp [hρ, mul_assoc]
  have hid : LinearMap.id ∈ P := by
    refine ⟨1, ?_⟩
    ext z
    simp
  let c : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => (starRingEnd ℂ) z
      map_add' := by
        intro x y
        simp
      map_smul' := by
        intro r z
        simp [Complex.real_smul] }
  have hc : c ∉ P := by
    intro hc
    rcases hc with ⟨a, ha⟩
    have ha1 : a = 1 := by
      have h1 := LinearMap.congr_fun ha 1
      simpa [c] using h1
    have hai : a * Complex.I = -Complex.I := by
      have hi := LinearMap.congr_fun ha Complex.I
      simpa [c] using hi
    rw [ha1, one_mul] at hai
    have him := congrArg Complex.im hai
    norm_num at him
  have htop : P = ⊤ := h ℝ ℂˣ ℂ ρ hirr P hP hid
  apply hc
  rw [htop]
  exact Submodule.mem_top
