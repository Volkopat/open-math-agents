import OMAStatements.S_mo_376903

open OMA.S_mo_376903
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_376903.main := by
  refine ⟨Real.exp, Real.contDiff_exp, ?_, ?_, ?_⟩
  · intro x
    rw [Real.deriv_exp]
    exact Real.exp_ne_zero x
  · rintro ⟨x, hx⟩
    exact Real.exp_ne_zero x hx
  · intro ε hε
    let δ : ℝ := ε / 2
    let Ψ : ℝ → ℝ := fun x => Real.exp x - δ
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    have hΨsmooth : ContDiff ℝ ∞ Ψ := by
      exact Real.contDiff_exp.sub contDiff_const
    have hΨderiv : ∀ x : ℝ, deriv Ψ x ≠ 0 := by
      intro x
      have hderiv : deriv Ψ x = Real.exp x := by
        simp [Ψ, Real.deriv_exp]
      rw [hderiv]
      exact Real.exp_ne_zero x
    have hdist : ∀ x : ℝ, dist (Real.exp x) (Ψ x) = δ := by
      intro x
      rw [Real.dist_eq]
      change |Real.exp x - (Real.exp x - δ)| = δ
      rw [show Real.exp x - (Real.exp x - δ) = δ by ring, abs_of_pos hδ]
    have hzero : ∃ x : ℝ, Ψ x = 0 := by
      refine ⟨Real.log δ, ?_⟩
      change Real.exp (Real.log δ) - δ = 0
      rw [Real.exp_log hδ]
      exact sub_self δ
    refine ⟨Ψ, hΨsmooth, hΨderiv, ⟨δ, hδ, ?_, hdist⟩, hzero, ?_⟩
    · dsimp [δ]
      linarith
    · rintro ⟨e⟩
      obtain ⟨x, hx⟩ := hzero
      exact Real.exp_ne_zero _ (e.symm ⟨x, hx⟩).property
