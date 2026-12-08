import OMAStatements.S_mo_375377

open OMA.S_mo_375377

theorem OMA.solution : type_of% @OMA.S_mo_375377.main := by
  intro G _ _ _ _
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro w _
    exact ⟨⊤, fun k _ => rfl⟩
  · rintro ⟨_, h⟩
    have hfin := h ⊤ (by
      show IsCompact (Set.univ : Set G)
      exact isCompact_univ)
    have htop : fixedBy (⊤ : OpenSubgroup G).toSubgroup
        (Representation.trivial ℂ G (ℕ →₀ ℂ)) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      simp only [fixedBy, Submodule.mem_iInf, LinearMap.mem_ker]
      intro k
      simp
    rw [htop] at hfin
    have hfin2 : Module.Finite ℂ (ℕ →₀ ℂ) := Module.Finite.equiv Submodule.topEquiv
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
    exact not_finite ℕ
  · let ρ : Representation ℂ G (ℕ →₀ ℂ) := Representation.trivial ℂ G (ℕ →₀ ℂ)
    have hall : ∀ f : Module.Dual ℂ (ℕ →₀ ℂ), f ∈ contragredient ρ := by
      intro f
      refine ⟨⊤, fun k _ => ?_⟩
      apply LinearMap.ext
      intro x
      simp [ρ, Representation.dual]
    let P := contragredient ρ
    let b : Module.Basis ℕ ℂ (ℕ →₀ ℂ) := Finsupp.basisSingleOne
    let δ : ℕ → Module.Dual ℂ (ℕ →₀ ℂ) := fun n => b.coord n
    have hδ : LinearIndependent ℂ δ := b.linearIndependent_coord
    let δ' : ℕ → P := fun n => ⟨δ n, hall (δ n)⟩
    have hδ' : LinearIndependent ℂ δ' := by
      apply LinearIndependent.of_comp P.subtype
      exact hδ
    let p : Submodule ℂ P := Submodule.span ℂ (Set.range δ')
    let f : p →ₗ[ℂ] ℂ :=
      (Finsupp.linearCombination ℂ (fun _ : ℕ => (1 : ℂ))).comp hδ'.repr
    obtain ⟨Φ, hΦ⟩ := f.exists_extend
    have hΦδ (n : ℕ) : Φ (δ' n) = 1 := by
      let x : p := ⟨δ' n, Submodule.subset_span (Set.mem_range_self n)⟩
      have hx := LinearMap.congr_fun hΦ x
      change Φ (δ' n) = f x at hx
      rw [hx]
      have hr : hδ'.repr x = Finsupp.single n 1 := hδ'.repr_eq_single n x rfl
      simp [f, hr]
    refine ⟨Φ, ⟨⊤, fun k _ g h => ?_⟩, ?_⟩
    · have : (⟨Representation.dual ρ k g.1, h⟩ : P) = g := by
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        simp [ρ, Representation.dual]
      rw [this]
    · intro v hv
      have hv_one (n : ℕ) : v n = 1 := by
        have hx := LinearMap.congr_fun hv (δ' n)
        rw [hΦδ n] at hx
        have : evalContra ρ v (δ' n) = δ n v := rfl
        rw [this] at hx
        have h2 : δ n v = v n := by simp [δ, b]
        rw [h2] at hx
        exact hx.symm
      obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset v.support
      have hzero : v n = 0 := Finsupp.notMem_support_iff.mp hn
      rw [hv_one n] at hzero
      exact one_ne_zero hzero
