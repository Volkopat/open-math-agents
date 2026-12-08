import OMAStatements.S_mo_422613

open OMA.S_mo_422613

theorem OMA.solution : type_of% @OMA.S_mo_422613.main := by
  intro D _ M1 M0 M2 S _ _ _ _ _ _ _ _ d1 d0 _ hfin hS f _ hz
  let B := (LinearMap.range d1).comap (LinearMap.ker d0).subtype
  let g : S →ₗ[D] (LinearMap.ker d0 ⧸ B) :=
    B.mkQ ∘ₗ (LinearMap.codRestrict (LinearMap.ker d0) f (fun s => hz s))
  have hker : LinearMap.ker g ≠ ⊥ := by
    intro h
    exact hS (Module.Finite.of_injective g (LinearMap.ker_eq_bot.mp h))
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨b, hb0, ?_⟩
  have h1 : g b = 0 := hb
  have h2 : (⟨f b, hz b⟩ : LinearMap.ker d0) ∈ B := by
    exact (Submodule.Quotient.mk_eq_zero B).mp h1
  obtain ⟨y, hy⟩ := h2
  exact ⟨y, hy⟩
