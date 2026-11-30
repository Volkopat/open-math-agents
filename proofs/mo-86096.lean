import OMAStatements.S_mo_86096
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_86096.main := by
  intro N hN χ hχadd hχnontriv h
  haveI : NeZero N := ⟨by omega⟩
  rcases h with ⟨χ', h_ext, h_comp⟩
  let α : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 2]
  let γ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; (N : ℤ), 1 + 2 * (N : ℤ)]
  let δ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 2 * (N : ℤ), 1 + 2 * (N : ℤ)]
  have hα : α ∈ OMA.S_mo_86096.Delta N := by
    unfold OMA.S_mo_86096.Delta
    change 0 < Matrix.det α ∧
      ((α 0 0 : ℤ) : ZMod N) = 1 ∧
      ((α 1 0 : ℤ) : ZMod N) = 0
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      change (0 < 1 * 2 - 0 * 0)
      norm_num
    · change (((1 : ℤ) : ZMod N) = 1)
      norm_num
    · change (((0 : ℤ) : ZMod N) = 0)
      norm_num
  have hγ : γ ∈ OMA.S_mo_86096.Gamma1 N := by
    unfold OMA.S_mo_86096.Gamma1
    change Matrix.det γ = 1 ∧
      ((γ 0 0 : ℤ) : ZMod N) = 1 ∧
      ((γ 1 0 : ℤ) : ZMod N) = 0 ∧
      ((γ 1 1 : ℤ) : ZMod N) = 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      change (1 * (1 + 2 * (N : ℤ)) - 2 * (N : ℤ) = 1)
      ring
    · change (((1 : ℤ) : ZMod N) = 1)
      norm_num
    · change (((N : ℤ) : ZMod N) = 0)
      push_cast
      exact ZMod.natCast_self N
    · change (((1 + 2 * (N : ℤ) : ℤ) : ZMod N) = 1)
      push_cast
      rw [ZMod.natCast_self N]
      norm_num
  have hδ : δ ∈ OMA.S_mo_86096.Gamma1 N := by
    unfold OMA.S_mo_86096.Gamma1
    change Matrix.det δ = 1 ∧
      ((δ 0 0 : ℤ) : ZMod N) = 1 ∧
      ((δ 1 0 : ℤ) : ZMod N) = 0 ∧
      ((δ 1 1 : ℤ) : ZMod N) = 1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      change (1 * (1 + 2 * (N : ℤ)) - 1 * (2 * (N : ℤ)) = 1)
      ring
    · change (((1 : ℤ) : ZMod N) = 1)
      norm_num
    · change (((2 * (N : ℤ) : ℤ) : ZMod N) = 0)
      push_cast
      rw [ZMod.natCast_self N]
      norm_num
    · change (((1 + 2 * (N : ℤ) : ℤ) : ZMod N) = 1)
      push_cast
      rw [ZMod.natCast_self N]
      norm_num
  have hmul : α * γ = δ * α := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, α, γ, δ] <;> ring
  have hδext : χ' δ = χ (1 : ZMod N) := by
    have h := h_ext δ hδ
    simpa [δ] using h
  have hcomp : χ' δ = χ (2 : ZMod N) := by
    have h := h_comp α hα γ hγ δ hδ hmul
    simpa [γ] using h
  have hχ12 : χ (1 : ZMod N) = χ (2 : ZMod N) := hδext.symm.trans hcomp
  have hχ1 : χ (1 : ZMod N) = 1 := by
    have h := hχ12
    have htwo : (2 : ZMod N) = (1 : ZMod N) + 1 := by norm_num
    rw [htwo, hχadd (1 : ZMod N) (1 : ZMod N)] at h
    have hc := congrArg (fun z : ℂˣ => (χ (1 : ZMod N))⁻¹ * z) h
    have hone : (1 : ℂˣ) = χ (1 : ZMod N) := by
      simpa [mul_assoc] using hc
    exact hone.symm
  have hχ0 : χ (0 : ZMod N) = 1 := by
    have h := hχadd (0 : ZMod N) (1 : ZMod N)
    have hone : (1 : ℂˣ) = χ (0 : ZMod N) := by
      simpa [hχ1] using h
    exact hone.symm
  have hnat : ∀ n : ℕ, χ ((n : ZMod N)) = 1 := by
    intro n
    induction n with
    | zero =>
        simpa using hχ0
    | succ n ih =>
        rw [Nat.cast_succ, hχadd, ih, hχ1]
        simp
  have htriv : ∀ x : ZMod N, χ x = 1 := by
    intro x
    rw [← ZMod.natCast_zmod_val x]
    exact hnat x.val
  rcases hχnontriv with ⟨x, hx⟩
  exact hx (htriv x)
