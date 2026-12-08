import OMAStatements.S_mo_319950

open OMA.S_mo_319950

theorem OMA.solution : type_of% @OMA.S_mo_319950.main := by
  classical
  intro K L _ _ _ _ _ _ _ _ ψ ν f x
  let N : Lˣ →* Kˣ := Units.map (Algebra.norm K)
  let A : Lˣ → ℂ := fun t =>
    ψ (Algebra.trace K L (t : L)) * (ν t : ℂ)
  let T : Kˣ → ℂ := fun u =>
    ∑ t : Lˣ, if N t = N x * u then A t else 0
  have hcore :
      (ν x : ℂ)⁻¹ * ∑ u : Kˣ, T u * f u =
        ∑ y : Lˣ, ψ (Algebra.trace K L ((x : L) * y)) *
          (ν y : ℂ) * f (N y) := by
    simp only [T]
    calc
      _ = (ν x : ℂ)⁻¹ * ∑ u : Kˣ,
          (∑ y : Lˣ, if N y = u then A (x * y) else 0) * f u := by
        apply congrArg (fun z : ℂ => (ν x : ℂ)⁻¹ * z)
        apply Finset.sum_congr rfl
        intro u _
        apply congrArg (fun z : ℂ => z * f u)
        symm
        calc
          (∑ y : Lˣ, if N y = u then A (x * y) else 0) =
              ∑ y : Lˣ, if N (x * y) = N x * u then A (x * y) else 0 := by
            simp only [map_mul, mul_left_cancel_iff]
          _ = ∑ t : Lˣ, if N t = N x * u then A t else 0 := by
            simpa using
              (Equiv.sum_comp (Equiv.mulLeft x)
                (fun t : Lˣ => if N t = N x * u then A t else 0))
      _ = (ν x : ℂ)⁻¹ * ∑ u : Kˣ, ∑ y : Lˣ,
          if N y = u then A (x * y) * f u else 0 := by
        apply congrArg (fun z : ℂ => (ν x : ℂ)⁻¹ * z)
        apply Finset.sum_congr rfl
        intro u _
        simp only [Finset.sum_mul, ite_mul, zero_mul]
      _ = (ν x : ℂ)⁻¹ * ∑ y : Lˣ, ∑ u : Kˣ,
          if N y = u then A (x * y) * f u else 0 := by
        rw [Finset.sum_comm]
      _ = (ν x : ℂ)⁻¹ * ∑ y : Lˣ, A (x * y) * f (N y) := by
        apply congrArg (fun z : ℂ => (ν x : ℂ)⁻¹ * z)
        apply Finset.sum_congr rfl
        intro y _
        simp
      _ = ∑ y : Lˣ, ψ (Algebra.trace K L ((x : L) * y)) *
          (ν y : ℂ) * f (N y) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        simp only [A, map_mul, Units.val_mul]
        have hcancel : (ν x : ℂ)⁻¹ * (ν x : ℂ) = 1 :=
          inv_mul_cancel₀ (Units.ne_zero _)
        calc
          _ = ((ν x : ℂ)⁻¹ * (ν x : ℂ)) *
              (ψ (Algebra.trace K L ((x : L) * (y : L))) *
                (ν y : ℂ) * f (N y)) := by ring
          _ = _ := by rw [hcancel, one_mul]
  have hfactor :
      (ν x : ℂ)⁻¹ * ∑ u : Kˣ, ((Fintype.card K : ℂ)⁻¹ * T u) * f u =
        (Fintype.card K : ℂ)⁻¹ *
          ((ν x : ℂ)⁻¹ * ∑ u : Kˣ, T u * f u) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  unfold j
  calc
    _ = (Fintype.card K : ℂ)⁻¹ *
        ((ν x : ℂ)⁻¹ * ∑ u : Kˣ, T u * f u) := by rw [hcore]
    _ = _ := hfactor.symm
