import OMAStatements.S_mo_280381

open OMA.S_mo_280381

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280381.main) := by
  intro h
  obtain ⟨m, hm⟩ :=
    h 1 0 1 ⟨⟨(0, 0, 1, 0), by simp [Mon]⟩⟩ (by norm_num)
  let e : Mon 1 (m * 0) (m * 1) :=
    ⟨(0, 0, m, 0), by simp [Mon]⟩
  have he (x : Mon 1 (m * 0) (m * 1)) : x = e := by
    rcases x with ⟨⟨x₁, x₂, x₃, x₄⟩, hx, hy⟩
    apply Subtype.ext
    dsimp at hx hy
    have h₁ : x₁ = 0 := by omega
    have h₂ : x₂ = 0 := by omega
    have h₄ : x₄ = 0 := by omega
    have h₃ : x₃ = m := by omega
    subst x₁
    subst x₂
    subst x₃
    subst x₄
    rfl
  let φ : ℂ →ₗ[ℂ] Sections 1 (m * 0) (m * 1) :=
    { toFun := fun c => c • Finsupp.single e (1 : ℂ)
      map_add' := by
        intro c d
        simp [add_smul]
      map_smul' := by
        intro c d
        simp [mul_smul] }
  have hφ : Function.Bijective φ := by
    constructor
    · intro c d hcd
      have hcd' := congrArg (fun s : Sections 1 (m * 0) (m * 1) => s e) hcd
      simpa [φ] using hcd'
    · intro s
      refine ⟨s e, ?_⟩
      ext i
      have hi : i = e := he i
      subst i
      simp [φ]
  let ψ : ℂ ≃ₗ[ℂ] Sections 1 (m * 0) (m * 1) :=
    LinearEquiv.ofBijective φ hφ
  have hr : Module.finrank ℂ (Sections 1 (m * 0) (m * 1)) = 1 := by
    calc
      Module.finrank ℂ (Sections 1 (m * 0) (m * 1)) =
          Module.finrank ℂ ℂ := ψ.finrank_eq.symm
      _ = 1 := by simp
  rw [hr] at hm
  norm_num at hm
