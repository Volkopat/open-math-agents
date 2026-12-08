import OMAStatements.S_mo_172512

open OMA.S_mo_172512

theorem local_aux (K : Type) [Field K] : IsLocalRing (DualNumber (DualNumber K)) := by
  refine { isUnit_or_isUnit_of_add_one := ?_ }
  intro a b h
  have h' : a.fst + b.fst = 1 := by
    simpa using congrArg TrivSqZeroExt.fst h
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h' with ha | hb
  · exact Or.inl (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr ha)
  · exact Or.inr (TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr hb)

theorem OMA.solution : type_of% @OMA.S_mo_172512.main := by
  intro K _
  refine ⟨local_aux K, ?_⟩
  set x : DualNumber (DualNumber K) := TrivSqZeroExt.inl (DualNumber.eps : DualNumber K) with hx
  set y : DualNumber (DualNumber K) := DualNumber.eps with hy
  have hxx : x * x = 0 := by
    rw [hx, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps]; simp
  have hyy : y * y = 0 := by rw [hy]; exact DualNumber.eps_mul_eps
  have hxy : x * y ≠ 0 := by
    intro h
    have := congrArg TrivSqZeroExt.snd h
    simp [hx, hy] at this
    have h2 := congrArg TrivSqZeroExt.snd this
    simp at h2
  let A : Matrix (Fin 2) (Fin 2) (DualNumber (DualNumber K)) := !![0, 0; x, y]
  refine ⟨A, ?_⟩
  have h1 : cokerAnn A = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    have hr' := (Module.mem_annihilator).1 hr (Submodule.Quotient.mk (Pi.single 0 1))
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hr'
    obtain ⟨c, hc⟩ := hr'
    have := congrFun hc 0
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    simpa using this.symm
  rw [h1]
  refine lt_of_le_of_ne bot_le ?_
  intro h2
  have hmem : x * y ∈ bigAnn A := by
    refine (Module.mem_annihilator).2 ?_
    intro q
    obtain ⟨B, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    apply Submodule.subset_span
    refine ⟨0, !![0, y * B 0 0 + x * B 0 1; 0, y * B 1 0 + x * B 1 1], ?_⟩
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · simp [A]
      linear_combination (-(B 0 1)) * hxx
    · simp [A]
      linear_combination (-(B 0 0)) * hyy
    · simp [A]
      linear_combination (-(B 1 1)) * hxx
    · simp [A]
      linear_combination (-(B 1 0)) * hyy
  rw [← h2] at hmem
  exact hxy (by simpa using hmem)
