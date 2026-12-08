import OMAStatements.S_mo_335535

open scoped Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_335535.main := by
  intro v hv q hq hsub
  have hq0 : q ≠ 0 := by
    intro h; rw [h] at hq; simp at hq
  have hstar : star q * q = 1 := by
    rw [Quaternion.star_mul_self]
    have : Quaternion.normSq q = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, hq]; norm_num
    rw [this]; simp
  set S : Set ℍ[ℝ] := {x | (star q * x) * v = v * (star q * x)} with hSdef
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have horb : (Set.range fun t : ℝ => q * NormedSpace.exp (t • v)) ⊆ S := by
    rintro _ ⟨t, rfl⟩
    show (star q * (q * NormedSpace.exp (t • v))) * v = v * (star q * (q * NormedSpace.exp (t • v)))
    rw [← mul_assoc, hstar, one_mul]
    exact (((Commute.refl v).smul_left t).exp_left).eq
  have hcl : closure (Set.range fun t : ℝ => q * NormedSpace.exp (t • v)) ⊆ S :=
    closure_minimal horb hS
  have key : ∀ u : ℍ[ℝ], ‖u‖ = 1 → u * v = v * u := by
    intro u hu
    have hx : q * u ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
      simp [norm_mul, hq, hu]
    have := hcl (hsub hx)
    simp only [hSdef, Set.mem_ofPred_eq] at this
    rwa [← mul_assoc, hstar, one_mul] at this
  have hn : ∀ u : ℍ[ℝ], u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 → ‖u‖ = 1 := by
    intro u hu
    have e : Quaternion.normSq u = u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 :=
      Quaternion.normSq_def' _
    have h := Quaternion.normSq_eq_norm_mul_self u
    rw [e, hu] at h
    nlinarith [norm_nonneg u]
  have hmk : ∀ a b c d : ℝ, ∃ u : ℍ[ℝ], u.re = a ∧ u.imI = b ∧ u.imJ = c ∧ u.imK = d :=
    fun a b c d => ⟨⟨a, b, c, d⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨ui, ui0, ui1, ui2, ui3⟩ := hmk 0 1 0 0
  obtain ⟨uj, uj0, uj1, uj2, uj3⟩ := hmk 0 0 1 0
  obtain ⟨uk, uk0, uk1, uk2, uk3⟩ := hmk 0 0 0 1
  have h1 := key ui (hn _ (by rw [ui0, ui1, ui2, ui3]; norm_num))
  have h2 := key uj (hn _ (by rw [uj0, uj1, uj2, uj3]; norm_num))
  have h3 := key uk (hn _ (by rw [uk0, uk1, uk2, uk3]; norm_num))
  have hv0 : v = 0 := by
    have e1 := congrArg QuaternionAlgebra.imJ h1
    have e2 := congrArg QuaternionAlgebra.imK h1
    have e3 := congrArg QuaternionAlgebra.imI h2
    have e4 := congrArg QuaternionAlgebra.imK h2
    have e5 := congrArg QuaternionAlgebra.imI h3
    have e6 := congrArg QuaternionAlgebra.imJ h3
    simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, ui0, ui1, ui2, ui3,
      uj0, uj1, uj2, uj3, uk0, uk1, uk2, uk3] at e1 e2 e3 e4 e5 e6
    have a1 : v.imK = 0 := by linarith
    have a2 : v.imJ = 0 := by linarith
    have a3 : v.imI = 0 := by linarith
    exact Quaternion.ext v 0 (by simpa using hv) (by simpa using a3) (by simpa using a2) (by simpa using a1)
  subst hv0
  have hr : (Set.range fun t : ℝ => q * NormedSpace.exp (t • (0 : ℍ[ℝ]))) = {q} := by
    ext x; simp
  rw [hr, closure_singleton] at hsub
  have h1 : q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by simpa using hq
  have h2 : -q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by simpa using hq
  have := hsub h2
  simp at this
  apply hq0
  have h' : q + q = 0 := by
    nth_rewrite 1 [← this]; simp
  have : (2 : ℝ) • q = 0 := by rw [two_smul]; exact h'
  simpa using this
