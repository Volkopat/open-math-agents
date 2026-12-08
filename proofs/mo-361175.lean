import OMAStatements.S_mo_361175

open OMA.S_mo_361175
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_361175.main := by
  intro A t
  induction t generalizing A with
  | nil =>
      exact ⟨LinearMap.id, fun f a => rfl⟩
  | cons s t ih =>
      obtain ⟨D, hD⟩ := ih s.2
      let K (f : A →ₗ[ℝ] ℝ) (x : s.1) (b : s.2) (z : chain s.2 t) :
          A →ₗ[ℝ] physical (s :: t) :=
        f.smulRight (x ⊗ₜ[ℝ] D z b)
      let LZ (f : A →ₗ[ℝ] ℝ) (x : s.1) (b : s.2) :
          chain s.2 t →ₗ[ℝ] A →ₗ[ℝ] physical (s :: t) :=
        { toFun := K f x b
          map_add' := by
            intro z₁ z₂
            ext a
            change f a • (x ⊗ₜ[ℝ] D (z₁ + z₂) b) =
              f a • (x ⊗ₜ[ℝ] D z₁ b) + f a • (x ⊗ₜ[ℝ] D z₂ b)
            simp only [map_add, LinearMap.add_apply, TensorProduct.tmul_add, smul_add]
          map_smul' := by
            intro r z
            ext a
            change f a • (x ⊗ₜ[ℝ] D (r • z) b) =
              r • (f a • (x ⊗ₜ[ℝ] D z b))
            simp only [map_smul, LinearMap.smul_apply, TensorProduct.tmul_smul]
            exact smul_comm (f a) r (x ⊗ₜ[ℝ] D z b) }
      let LB (f : A →ₗ[ℝ] ℝ) (x : s.1) :
          s.2 →ₗ[ℝ] chain s.2 t →ₗ[ℝ] A →ₗ[ℝ] physical (s :: t) :=
        { toFun := LZ f x
          map_add' := by
            intro b₁ b₂
            ext z a
            change f a • (x ⊗ₜ[ℝ] D z (b₁ + b₂)) =
              f a • (x ⊗ₜ[ℝ] D z b₁) + f a • (x ⊗ₜ[ℝ] D z b₂)
            simp only [map_add, TensorProduct.tmul_add, smul_add]
          map_smul' := by
            intro r b
            ext z a
            change f a • (x ⊗ₜ[ℝ] D z (r • b)) =
              r • (f a • (x ⊗ₜ[ℝ] D z b))
            simp only [map_smul, TensorProduct.tmul_smul]
            exact smul_comm (f a) r (x ⊗ₜ[ℝ] D z b) }
      let LX (f : A →ₗ[ℝ] ℝ) :
          s.1 →ₗ[ℝ] s.2 →ₗ[ℝ] chain s.2 t →ₗ[ℝ] A →ₗ[ℝ] physical (s :: t) :=
        { toFun := LB f
          map_add' := by
            intro x₁ x₂
            ext b z a
            change f a • ((x₁ + x₂) ⊗ₜ[ℝ] D z b) =
              f a • (x₁ ⊗ₜ[ℝ] D z b) + f a • (x₂ ⊗ₜ[ℝ] D z b)
            simp only [TensorProduct.add_tmul, smul_add]
          map_smul' := by
            intro r x
            ext b z a
            change f a • ((r • x) ⊗ₜ[ℝ] D z b) =
              r • (f a • (x ⊗ₜ[ℝ] D z b))
            simp only [TensorProduct.smul_tmul']
            exact smul_comm (f a) r (x ⊗ₜ[ℝ] D z b) }
      let LF : (A →ₗ[ℝ] ℝ) →ₗ[ℝ]
          ten s.1 s.2 →ₗ[ℝ] chain s.2 t →ₗ[ℝ] A →ₗ[ℝ] physical (s :: t) :=
        { toFun := fun f => TensorProduct.lift (LX f)
          map_add' := by
            intro f₁ f₂
            ext x b z a
            change (f₁ + f₂) a • (x ⊗ₜ[ℝ] D z b) =
              f₁ a • (x ⊗ₜ[ℝ] D z b) + f₂ a • (x ⊗ₜ[ℝ] D z b)
            simp only [LinearMap.add_apply, add_smul]
          map_smul' := by
            intro r f
            ext x b z a
            change (r • f) a • (x ⊗ₜ[ℝ] D z b) =
              r • (f a • (x ⊗ₜ[ℝ] D z b))
            simp only [LinearMap.smul_apply, smul_smul, smul_eq_mul] }
      let C : chain A (s :: t) →ₗ[ℝ] A →ₗ[ℝ] physical (s :: t) :=
        TensorProduct.lift (TensorProduct.lift LF)
      refine ⟨C, D, hD, ?_⟩
      intro f x b z a
      rfl
