import OMAStatements.S_mo_169152

open OMA.S_mo_169152

theorem OMA.solution : type_of% @OMA.S_mo_169152.main := by
  intro X A B C _ _ _ _ α β γ δ hpb
  rcases hpb with ⟨hcomm, huniv⟩
  let σ : X →⋆ₙₐ[ℂ] pullbackSubalgebra α β :=
    comparisonMap α β γ δ hcomm
  have hfst_snd :
      α.comp (pullbackFst α β) = β.comp (pullbackSnd α β) := by
    ext p
    exact p.property
  obtain ⟨χ, hχ, hχuniq⟩ :=
    huniv (pullbackSubalgebra α β) (pullbackFst α β) (pullbackSnd α β) hfst_snd
  have hχσγ : γ.comp (χ.comp σ) = γ := by
    ext x
    have h := DFunLike.congr_fun hχ.1 (σ x)
    change γ (χ (σ x)) = γ x at h
    exact h
  have hχσδ : δ.comp (χ.comp σ) = δ := by
    ext x
    have h := DFunLike.congr_fun hχ.2 (σ x)
    change δ (χ (σ x)) = δ x at h
    exact h
  have hχσ : χ.comp σ = NonUnitalStarAlgHom.id ℂ X := by
    apply (huniv X γ δ hcomm).unique
    · exact ⟨hχσγ, hχσδ⟩
    · constructor
      · ext x
        rfl
      · ext x
        rfl
  have hσχ :
      σ.comp χ = NonUnitalStarAlgHom.id ℂ (pullbackSubalgebra α β) := by
    apply NonUnitalStarAlgHom.ext
    intro p
    apply Subtype.ext
    apply Prod.ext
    · exact DFunLike.congr_fun hχ.1 p
    · exact DFunLike.congr_fun hχ.2 p
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨χ, ⟨hχ.1, hχ.2, hχσ, hσχ⟩, ?_⟩
    intro χ' hχ'
    exact hχuniq χ' ⟨hχ'.1, hχ'.2.1⟩
  · intro x hγx hδx
    have hσx : σ x = 0 := by
      apply Subtype.ext
      apply Prod.ext
      · exact hγx
      · exact hδx
    calc
      x = χ (σ x) := (DFunLike.congr_fun hχσ x).symm
      _ = χ 0 := by rw [hσx]
      _ = 0 := map_zero χ
  · intro a
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨δ x, DFunLike.congr_fun hcomm x⟩
    · rintro ⟨b, hab⟩
      let p : pullbackSubalgebra α β := ⟨(a, b), hab⟩
      exact ⟨χ p, DFunLike.congr_fun hχ.1 p⟩
  · intro b
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨γ x, DFunLike.congr_fun hcomm x⟩
    · rintro ⟨a, hab⟩
      let p : pullbackSubalgebra α β := ⟨(a, b), hab⟩
      exact ⟨χ p, DFunLike.congr_fun hχ.2 p⟩
  · intro b
    constructor
    · intro hb
      let p : pullbackSubalgebra α β :=
        ⟨(0, b), by
          change α 0 = β b
          rw [map_zero]
          exact hb.symm⟩
      exact ⟨χ p, DFunLike.congr_fun hχ.1 p, DFunLike.congr_fun hχ.2 p⟩
    · rintro ⟨x, hγx, hδx⟩
      calc
        β b = β (δ x) := by rw [hδx]
        _ = α (γ x) := (DFunLike.congr_fun hcomm x).symm
        _ = α 0 := by rw [hγx]
        _ = 0 := map_zero α
  · intro a
    constructor
    · intro ha
      let p : pullbackSubalgebra α β :=
        ⟨(a, 0), by
          change α a = β 0
          rw [map_zero]
          exact ha⟩
      exact ⟨χ p, DFunLike.congr_fun hχ.2 p, DFunLike.congr_fun hχ.1 p⟩
    · rintro ⟨x, hδx, hγx⟩
      calc
        α a = α (γ x) := by rw [hγx]
        _ = β (δ x) := DFunLike.congr_fun hcomm x
        _ = β 0 := by rw [hδx]
        _ = 0 := map_zero β
